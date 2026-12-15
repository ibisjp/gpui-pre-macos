// Modified by ibis inc. for ibisOffice (2026-09-25): a font whose features turn `kern` off is laid out without kerning.
// Modified by ibis inc. for ibisOffice (2026-09-29): implemented `PlatformTextSystem::font_data` (fonts added with `add_fonts` keep their data for it).
// Modified by ibis inc. for ibisOffice (2026-10-11): `layout_line` keeps the sized CTFont of each (font, size), instead of creating one for every line.
// Modified by ibis inc. for ibisOffice (2026-10-01): `set_font_smoothing` turns CoreGraphics' font smoothing (which thickens glyph stems) off for the glyphs rasterized after it.
// Modified by ibis inc. for ibisOffice (2026-10-20): bold or italic asked of a family without that face (Japanese fonts) is drawn emboldened (filled and outlined) or slanted (through the font's matrix), fallback fonts too.
// Modified by ibis inc. for ibisOffice (2026-12-15): implemented `PlatformTextSystem::font_variations` via CoreText `CTFontCopyVariation` (K0192).
// Modified by ibis inc. for ibisOffice (2026-12-16): set `kCTParagraphStyleSpecifierBaseWritingDirection = kCTWritingDirectionLeftToRight` instead of `kCTTypesetterOptionForcedEmbeddingLevel = 0` so UBA shapes RTL runs (Arabic joining/ligatures, Hebrew visual order) while keeping LTR paragraph run order, and preserve each glyph's true UTF-8 string index (K0129).
// Modified by masanork and ibis inc. for ibisOffice (2026-11-18): a configured administrative fallback (追加文字行政事務標準明朝) is assigned to the supplementary private-use characters directly, where CoreText's cascade chose LastResort (#251; masanork's change, taken with the author's agreement to the CLA).
use anyhow::anyhow;
use cocoa::appkit::CGFloat;
use collections::{HashMap, HashSet};
use core_foundation::{
    array::{CFArray, CFArrayRef},
    attributed_string::CFMutableAttributedString,
    base::{CFRange, CFType, TCFType},
    number::CFNumber,
    string::CFString,
};
use core_graphics::{
    base::{CGGlyph, kCGImageAlphaPremultipliedLast},
    color_space::CGColorSpace,
    context::{CGContext, CGTextDrawingMode},
    display::CGPoint,
};
use core_text::{
    font::CTFont,
    font_collection::CTFontCollectionRef,
    font_descriptor::{
        CTFontDescriptor, kCTFontSlantTrait, kCTFontSymbolicTrait, kCTFontWeightTrait,
        kCTFontWidthTrait,
    },
    line::CTLine,
    string_attributes::{kCTFontAttributeName, kCTKernAttributeName, kCTParagraphStyleAttributeName},
};
use font_kit::{
    font::Font as FontKitFont,
    handle::Handle,
    hinting::HintingOptions,
    metrics::Metrics,
    properties::{Style as FontkitStyle, Weight as FontkitWeight},
    source::SystemSource,
    sources::mem::MemSource,
};
use gpui::{
    Bounds, DevicePixels, Font, FontFallbacks, FontFeatures, FontId, FontMetrics, FontRun,
    FontStyle, FontWeight, GlyphId, Hsla, LineLayout, Pixels, PlatformTextSystem,
    RenderGlyphParams, Result, Rgba, SUBPIXEL_VARIANTS_X, ShapedGlyph, ShapedRun, SharedString,
    Size, TextRenderingMode, point, px, size, swap_rgba_pa_to_bgra,
};
use parking_lot::{RwLock, RwLockUpgradableReadGuard};
use pathfinder_geometry::{
    rect::{RectF, RectI},
    transform2d::Transform2F,
    vector::Vector2F,
};
use smallvec::SmallVec;
use std::{borrow::Cow, char, convert::TryFrom, sync::Arc, sync::OnceLock};

use crate::open_type::apply_features_and_fallbacks;

#[allow(non_upper_case_globals)]
const kCGImageAlphaOnly: u32 = 7;

/// macOS text system using CoreText for font shaping.
pub struct MacTextSystem(RwLock<MacTextSystemState>);

#[derive(Clone, PartialEq, Eq, Hash)]
struct FontKey {
    font_family: SharedString,
    font_features: FontFeatures,
    font_fallbacks: Option<FontFallbacks>,
}

/// The data of a font added with `add_fonts` (modified by ibis inc., K0068).
#[derive(Clone)]
enum AddedFontData {
    /// A font given as a slice that lives for the whole run (a mapped file): not copied until `font_data` asks.
    Static(&'static [u8]),
    /// The data in the heap.
    Shared(Arc<Vec<u8>>),
}

struct MacTextSystemState {
    memory_source: MemSource,
    system_source: SystemSource,
    fonts: Vec<FontKitFont>,
    font_selections: HashMap<Font, FontId>,
    font_ids_by_postscript_name: HashMap<String, FontId>,
    font_ids_by_font_key: HashMap<FontKey, SmallVec<[FontId; 4]>>,
    postscript_names_by_font_id: HashMap<FontId, String>,
    /// Fonts loaded with the `kern` feature set to 0, laid out without
    /// kerning (CoreText does not turn kerning off for the feature alone).
    unkerned: HashSet<FontId>,
    // CoreText's cascade can return LastResort for a supplementary PUA even
    // when the configured fallback has a cmap entry. Keep that face available
    // for explicit assignment without selecting it as a primary metrics font.
    administrative_fallbacks: HashMap<FontId, FontKitFont>,
    /// The CTFont of a font at a size, by font and the size's bits: creating
    /// one for every line made CoreText set up the font's tables each time
    /// (half of the time of laying out a line).
    sized_fonts: HashMap<(usize, u32), core_text::font::CTFont>,
    /// Font files read for `font_data`, by path.
    font_files: HashMap<std::path::PathBuf, Arc<Vec<u8>>>,
    /// The font files reduced to the tables asked for (`font_tables`), by path, the font's index in the file and the tags (modified by ibis inc., K0068).
    font_tables: HashMap<(std::path::PathBuf, u32, Vec<[u8; 4]>), Arc<Vec<u8>>>,
    /// The data of fonts added with `add_fonts`, by PostScript name, for
    /// `font_data` (they are loaded through CoreText, which keeps no data).
    /// A font given as `Cow::Borrowed` (a mapped file: the app's downloaded
    /// fonts) is held as that slice, and copied into an `Arc` only when
    /// `font_data` asks for it (the PDF export), so it is not in the heap
    /// otherwise (modified by ibis inc.: this was a copy of every font; K0068).
    added_font_data: HashMap<String, AddedFontData>,
    /// Fonts drawn slanted and/or emboldened because their family has no italic or bold face (Japanese fonts such as
    /// Yu Mincho or MS Mincho): the font they copy, and whether they are emboldened and slanted (modified by ibis inc.).
    synthetic: HashMap<FontId, (FontId, bool, bool)>,
    /// The synthetic copy of a font, by the font and whether it is emboldened and slanted.
    synthetic_ids: HashMap<(FontId, bool, bool), FontId>,
    /// Whether the text a font was chosen for asked for bold and italic: a fallback font CoreText takes for some of
    /// that text (Japanese in an Italic Latin font) is drawn emboldened or slanted when it has no such face.
    wanted_styles: HashMap<FontId, (bool, bool)>,
}

/// How far a synthetic italic slants: x moves by this much of y (about 11°, as Word and Excel slant a font without an italic).
const SYNTHETIC_SLANT: CGFloat = 0.2;
/// The width of the outline a synthetic bold is drawn with, in ems.
const SYNTHETIC_BOLD_STROKE: f32 = 0.035;

unsafe extern "C" {
    fn CTFontCreateCopyWithAttributes(
        font: core_text::font::CTFontRef,
        size: CGFloat,
        matrix: *const core_graphics::geometry::CGAffineTransform,
        attributes: core_text::font_descriptor::CTFontDescriptorRef,
    ) -> core_text::font::CTFontRef;
}

impl MacTextSystem {
    /// Create a new MacTextSystem.
    pub fn new() -> Self {
        Self(RwLock::new(MacTextSystemState {
            memory_source: MemSource::empty(),
            system_source: SystemSource::new(),
            fonts: Vec::new(),
            font_selections: HashMap::default(),
            font_ids_by_postscript_name: HashMap::default(),
            font_ids_by_font_key: HashMap::default(),
            postscript_names_by_font_id: HashMap::default(),
            unkerned: HashSet::default(),
            administrative_fallbacks: HashMap::default(),
            sized_fonts: HashMap::default(),
            font_files: HashMap::default(),
            font_tables: HashMap::default(),
            added_font_data: HashMap::default(),
            synthetic: HashMap::default(),
            synthetic_ids: HashMap::default(),
            wanted_styles: HashMap::default(),
        }))
    }
}

impl Default for MacTextSystem {
    fn default() -> Self {
        Self::new()
    }
}

impl PlatformTextSystem for MacTextSystem {
    fn add_fonts(&self, fonts: Vec<Cow<'static, [u8]>>) -> Result<()> {
        self.0.write().add_fonts(fonts)
    }

    fn all_font_names(&self) -> Vec<String> {
        let mut names = Vec::new();
        let collection = core_text::font_collection::create_for_all_families();
        // NOTE: We intentionally avoid using `collection.get_descriptors()` here because
        // it has a memory leak bug in core-text v21.0.0. The upstream code uses
        // `wrap_under_get_rule` but `CTFontCollectionCreateMatchingFontDescriptors`
        // follows the Create Rule (caller owns the result), so it should use
        // `wrap_under_create_rule`. We call the function directly with correct memory management.
        unsafe extern "C" {
            fn CTFontCollectionCreateMatchingFontDescriptors(
                collection: CTFontCollectionRef,
            ) -> CFArrayRef;
        }
        let descriptors: Option<CFArray<CTFontDescriptor>> = unsafe {
            let array_ref =
                CTFontCollectionCreateMatchingFontDescriptors(collection.as_concrete_TypeRef());
            if array_ref.is_null() {
                None
            } else {
                Some(CFArray::wrap_under_create_rule(array_ref))
            }
        };
        let Some(descriptors) = descriptors else {
            return names;
        };
        for descriptor in descriptors.into_iter() {
            names.extend(lenient_font_attributes::family_name(&descriptor));
        }
        if let Ok(fonts_in_memory) = self.0.read().memory_source.all_families() {
            names.extend(fonts_in_memory);
        }
        names
    }

    fn font_id(&self, font: &Font) -> Result<FontId> {
        let lock = self.0.upgradable_read();
        if let Some(font_id) = lock.font_selections.get(font) {
            Ok(*font_id)
        } else {
            let mut lock = RwLockUpgradableReadGuard::upgrade(lock);
            let font_key = FontKey {
                font_family: font.family.clone(),
                font_features: font.features.clone(),
                font_fallbacks: font.fallbacks.clone(),
            };
            let candidates = if let Some(font_ids) = lock.font_ids_by_font_key.get(&font_key) {
                font_ids.as_slice()
            } else {
                let font_ids =
                    lock.load_family(&font.family, &font.features, font.fallbacks.as_ref())?;
                lock.font_ids_by_font_key.insert(font_key.clone(), font_ids);
                lock.font_ids_by_font_key[&font_key].as_ref()
            };

            let candidate_properties = candidates
                .iter()
                .map(|font_id| lock.fonts[font_id.0].properties())
                .collect::<SmallVec<[_; 4]>>();

            let ix = font_kit::matching::find_best_match(
                &candidate_properties,
                &font_kit::properties::Properties {
                    style: fontkit_style(font.style),
                    weight: fontkit_weight(font.weight),
                    stretch: Default::default(),
                },
            )?;

            let font_id = candidates[ix];
            // A family without an italic or bold face (most Japanese fonts): the face found is drawn slanted or emboldened.
            let found = candidate_properties[ix];
            let want_italic = font.style != FontStyle::Normal;
            let want_bold = font.weight.0 >= 600.0;
            let font_id = lock.ensure_synthetic(
                font_id,
                want_bold && found.weight.0 < 600.0,
                want_italic && found.style == FontkitStyle::Normal,
            );
            if want_bold || want_italic {
                lock.wanted_styles.insert(font_id, (want_bold, want_italic));
            }
            if let Some(fallbacks) = font.fallbacks.as_ref() {
                for family in fallbacks.fallback_list() {
                    if !matches!(family.as_str(), "Add Character_GJMincho" | "追加文字行政事務標準明朝") {
                        continue;
                    }
                    let found = lock.memory_source.select_family_by_name(family)
                        .or_else(|_| lock.system_source.select_family_by_name(family));
                    if let Ok(found) = found
                        && let Some(face) = found.fonts().iter().find_map(|handle| handle.load().ok())
                    {
                        lock.administrative_fallbacks.insert(font_id, face);
                        break;
                    }
                }
            }
            lock.font_selections.insert(font.clone(), font_id);
            Ok(font_id)
        }
    }

    fn font_metrics(&self, font_id: FontId) -> FontMetrics {
        font_kit_metrics_to_metrics(self.0.read().fonts[font_id.0].metrics())
    }

    fn font_data(&self, font_id: FontId) -> Option<(Arc<Vec<u8>>, u32)> {
        let mut state = self.0.write();
        let font = state.fonts.get(font_id.0)?.clone();
        // A font loaded from memory keeps its data; one added with
        // `add_fonts` has it kept by name.
        if let Some(Handle::Memory { bytes, font_index }) = font.handle() {
            return Some((bytes, font_index));
        }
        if let Some(name) = font.postscript_name()
            && let Some(added) = state.added_font_data.get(&name).cloned()
        {
            let data = match added {
                AddedFontData::Shared(data) => data,
                // A mapped font: copied now, once, because the caller wants the whole file (the PDF export).
                AddedFontData::Static(slice) => {
                    let data = Arc::new(slice.to_vec());
                    state.added_font_data.insert(name, AddedFontData::Shared(data.clone()));
                    data
                }
            };
            return Some((data, 0));
        }
        // An installed font: the file CoreText has it from.
        let path = font.native_font().copy_descriptor().font_path()?;
        let data = match state.font_files.get(&path) {
            Some(data) => data.clone(),
            None => {
                let data = Arc::new(std::fs::read(&path).ok()?);
                state.font_files.insert(path, data.clone());
                data
            }
        };
        // In a collection, the font whose PostScript name is this one's.
        let index = if data.starts_with(b"ttcf") && data.len() >= 12 {
            let count = u32::from_be_bytes([data[8], data[9], data[10], data[11]]);
            let name = font.postscript_name();
            // The names read from the collection's own tables: loading each font of it through font-kit copied the whole
            // file (183 MB for Yu Gothic) once per try (modified by ibis inc.).
            (0..count)
                .find(|&i| collection_postscript_name(&data, i) == name)
                .unwrap_or(0)
        } else {
            0
        };
        Some((data, index))
    }

    /// The font file reduced to the tables asked for (modified by ibis inc., K0068): an installed font's file is read for those tables only (a Japanese typeface's
    /// file is 25 MB, and `font_data` keeps what it reads), a font added from memory is cut from its data without a copy of the whole.
    fn font_tables(&self, font_id: FontId, tags: &[[u8; 4]]) -> Option<(Arc<Vec<u8>>, u32)> {
        let mut state = self.0.write();
        let font = state.fonts.get(font_id.0)?.clone();
        let from_slice = |data: &[u8], index: u32| sfnt_of_tables(&|at, len| data.get(at..at.checked_add(len)?).map(<[u8]>::to_vec), index, tags).map(|d| (Arc::new(d), 0));
        if let Some(Handle::Memory { bytes, font_index }) = font.handle() {
            return from_slice(&bytes, font_index);
        }
        if let Some(name) = font.postscript_name()
            && let Some(added) = state.added_font_data.get(&name)
        {
            return match added {
                AddedFontData::Shared(data) => from_slice(data, 0),
                AddedFontData::Static(slice) => from_slice(slice, 0),
            };
        }
        let path = font.native_font().copy_descriptor().font_path()?;
        use std::os::unix::fs::FileExt as _;
        let file = std::fs::File::open(&path).ok()?;
        let read = |at: usize, len: usize| -> Option<Vec<u8>> {
            let mut bytes = vec![0u8; len];
            file.read_exact_at(&mut bytes, at as u64).ok()?;
            Some(bytes)
        };
        let index = face_index_in_file(&read, font.postscript_name())?;
        let key = (path, index, tags.to_vec());
        if let Some(found) = state.font_tables.get(&key) {
            return Some((found.clone(), 0));
        }
        let reduced = Arc::new(sfnt_of_tables(&read, index, tags)?);
        state.font_tables.insert(key, reduced.clone());
        Some((reduced, 0))
    }

    /// The file an installed font comes from and its index in it (modified by ibis inc., K0068): for mapping the file instead of copying it (`font_data`). None for a font
    /// that was added from memory.
    fn font_file(&self, font_id: FontId) -> Option<(std::path::PathBuf, u32)> {
        use std::os::unix::fs::FileExt as _;
        let state = self.0.read();
        let font = state.fonts.get(font_id.0)?.clone();
        if matches!(font.handle(), Some(Handle::Memory { .. })) {
            return None;
        }
        if let Some(name) = font.postscript_name()
            && state.added_font_data.contains_key(&name)
        {
            return None;
        }
        let path = font.native_font().copy_descriptor().font_path()?;
        let file = std::fs::File::open(&path).ok()?;
        let read = |at: usize, len: usize| -> Option<Vec<u8>> {
            let mut bytes = vec![0u8; len];
            file.read_exact_at(&mut bytes, at as u64).ok()?;
            Some(bytes)
        };
        let index = face_index_in_file(&read, font.postscript_name())?;
        Some((path, index))
    }

    fn typographic_bounds(&self, font_id: FontId, glyph_id: GlyphId) -> Result<Bounds<f32>> {
        Ok(bounds_from_rect(
            self.0.read().fonts[font_id.0].typographic_bounds(glyph_id.0)?,
        ))
    }

    fn advance(&self, font_id: FontId, glyph_id: GlyphId) -> Result<Size<f32>> {
        self.0.read().advance(font_id, glyph_id)
    }

    fn glyph_for_char(&self, font_id: FontId, ch: char) -> Option<GlyphId> {
        self.0.read().glyph_for_char(font_id, ch)
    }

    fn synthetic_style(&self, font_id: FontId) -> (bool, bool) {
        self.0.read().synthetic_style(font_id)
    }

    fn font_variations(&self, font_id: FontId) -> Vec<([u8; 4], f32)> {
        let state = self.0.read();
        let Some(font) = state.fonts.get(font_id.0) else {
            return Vec::new();
        };
        ct_font_variations(font.native_font().as_concrete_TypeRef())
    }

    fn glyph_raster_bounds(&self, params: &RenderGlyphParams) -> Result<Bounds<DevicePixels>> {
        self.0.read().raster_bounds(params)
    }

    fn rasterize_glyph(
        &self,
        glyph_id: &RenderGlyphParams,
        raster_bounds: Bounds<DevicePixels>,
    ) -> Result<(Size<DevicePixels>, Vec<u8>)> {
        self.0.read().rasterize_glyph(glyph_id, raster_bounds)
    }

    fn layout_line(&self, text: &str, font_size: Pixels, font_runs: &[FontRun]) -> LineLayout {
        self.0.write().layout_line(text, font_size, font_runs)
    }

    fn recommended_rendering_mode(
        &self,
        _font_id: FontId,
        _font_size: Pixels,
    ) -> TextRenderingMode {
        TextRenderingMode::Grayscale
    }

    fn glyph_dilation_for_color(&self, color: Hsla) -> u8 {
        // When font smoothing is enabled, CoreGraphics thickens glyph strokes by an amount that
        // depends on the foreground color's luminance. We replicate the logic used by CoreGraphics
        // to select between the different levels of dilation.
        if !font_smoothing_allowed_by_user() || !font_smoothing_enabled() {
            return 0;
        }
        let rgba: Rgba = color.into();
        let luminance = 0.2126 * rgba.r + 0.7152 * rgba.g + 0.0722 * rgba.b;
        let level = ((4.0 * luminance) + 0.5).floor() as i32;
        level.clamp(0, 4) as u8
    }
}

/// Whether glyphs are rasterized with CoreGraphics' font smoothing (see
/// [`set_font_smoothing`]).
static FONT_SMOOTHING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

/// Turn CoreGraphics' font smoothing on or off for the glyphs rasterized
/// from now on (glyphs already in the atlas keep how they were drawn, so
/// call it before anything is drawn). Smoothing thickens glyph stems, as
/// macOS draws text on screen; without it glyphs are drawn with plain
/// coverage antialiasing, as a PDF rasterizer draws them, for pictures
/// meant to be compared with one.
///
/// Added in ibisOffice's fork of gpui-pre-macos 0.3.6.
pub fn set_font_smoothing(enabled: bool) {
    FONT_SMOOTHING.store(enabled, std::sync::atomic::Ordering::Relaxed);
}

fn font_smoothing_enabled() -> bool {
    FONT_SMOOTHING.load(std::sync::atomic::Ordering::Relaxed)
}

fn font_smoothing_allowed_by_user() -> bool {
    static ALLOWED: OnceLock<bool> = OnceLock::new();
    *ALLOWED.get_or_init(|| {
        use core_foundation_sys::preferences::{
            CFPreferencesCopyAppValue, kCFPreferencesCurrentApplication,
        };

        let key = CFString::new("AppleFontSmoothing");
        let value_ref = unsafe {
            CFPreferencesCopyAppValue(key.as_concrete_TypeRef(), kCFPreferencesCurrentApplication)
        };
        if value_ref.is_null() {
            return true;
        }
        let value = unsafe { CFType::wrap_under_create_rule(value_ref) };
        let Some(number) = value.downcast_into::<CFNumber>() else {
            return true;
        };
        // Only an explicit value of `0` means that font smoothing is disabled.
        number.to_i64() != Some(0)
    })
}

impl MacTextSystemState {
    fn add_fonts(&mut self, fonts: Vec<Cow<'static, [u8]>>) -> Result<()> {
        // (Modified by ibis inc.: no copy of the font's data is made here. A `Borrowed` font is read by CoreText from the slice
        // itself and kept as the slice; an `Owned` one is kept once, the `Arc` the handle has. K0068.)
        let fonts = fonts
            .into_iter()
            .map(|bytes| match bytes {
                Cow::Borrowed(embedded_font) => {
                    let data_provider = unsafe {
                        core_graphics::data_provider::CGDataProvider::from_slice(embedded_font)
                    };
                    let font = core_graphics::font::CGFont::from_data_provider(data_provider)
                        .map_err(|()| anyhow!("Could not load an embedded font."))?;
                    let font = font_kit::loaders::core_text::Font::from_core_graphics_font(font);
                    if let Some(name) = font.postscript_name() {
                        self.added_font_data.insert(name, AddedFontData::Static(embedded_font));
                    }
                    Ok(Handle::from_native(&font))
                }
                Cow::Owned(bytes) => {
                    let data = Arc::new(bytes);
                    if let Some(name) = FontKitFont::from_bytes(data.clone(), 0).ok().and_then(|f| f.postscript_name()) {
                        self.added_font_data.insert(name, AddedFontData::Shared(data.clone()));
                    }
                    Ok(Handle::from_memory(data, 0))
                }
            })
            .collect::<Result<Vec<_>>>()?;
        self.memory_source.add_fonts(fonts.into_iter())?;
        Ok(())
    }

    fn load_family(
        &mut self,
        name: &str,
        features: &FontFeatures,
        fallbacks: Option<&FontFallbacks>,
    ) -> Result<SmallVec<[FontId; 4]>> {
        let name = gpui::font_name_with_fallbacks(name, ".AppleSystemUIFont");

        let mut font_ids = SmallVec::new();
        let mut postscript_names_seen = HashSet::default();
        // (Modified by ibis inc.: whether the family is one that was added by `add_fonts`; see the 'm' check below.)
        let (family, added) = match self.memory_source.select_family_by_name(name) {
            Ok(family) => (family, true),
            Err(_) => (self.system_source.select_family_by_name(name)?, false),
        };
        for font in family.fonts() {
            let mut font = font.load()?;

            apply_features_and_fallbacks(&mut font, features, fallbacks)?;
            // This block contains a precautionary fix to guard against loading fonts
            // that might cause panics due to `.unwrap()`s up the chain.
            {
                // We use the 'm' character for text measurements in various spots
                // (e.g., the editor). However, at time of writing some of those usages
                // will panic if the font has no 'm' glyph.
                //
                // Therefore, we check up front that the font has the necessary glyph.
                let has_m_glyph = font.glyph_for_char('m').is_some();

                // HACK: The 'Segoe Fluent Icons' font does not have an 'm' glyph,
                // but we need to be able to load it for rendering Windows icons in
                // the Storybook (on macOS).
                let is_segoe_fluent_icons = font.full_name() == "Segoe Fluent Icons";

                // Modified by ibis inc.: a font that was added by `add_fonts` (the setup's downloads) is loaded without an 'm' too.
                // The Digital Agency's Add Character_GJMincho has only the characters of its own (the Plane 16 private use
                // area and the like, no Latin letters), and with this check the family was "not found" and a document set in it
                // was drawn in Helvetica (#158). Text laid out with it still falls back for the characters it lacks.
                if !has_m_glyph && !is_segoe_fluent_icons && !added {
                    // I spent far too long trying to track down why a font missing the 'm'
                    // character wasn't loading. This log statement will hopefully save
                    // someone else from suffering the same fate.
                    log::warn!(
                        "font '{}' has no 'm' character and was not loaded",
                        font.full_name()
                    );
                    continue;
                }
            }

            // We've seen a number of panics in production caused by calling font.properties()
            // which unwraps a downcast to CFNumber. This is an attempt to avoid the panic,
            // and to try and identify the incalcitrant font.
            let traits = font.native_font().all_traits();
            if unsafe {
                !(traits
                    .get(kCTFontSymbolicTrait)
                    .downcast::<CFNumber>()
                    .is_some()
                    && traits
                        .get(kCTFontWidthTrait)
                        .downcast::<CFNumber>()
                        .is_some()
                    && traits
                        .get(kCTFontWeightTrait)
                        .downcast::<CFNumber>()
                        .is_some()
                    && traits
                        .get(kCTFontSlantTrait)
                        .downcast::<CFNumber>()
                        .is_some())
            } {
                log::error!(
                    "Failed to read traits for font {:?} (PostScript name {:?})",
                    font.full_name(),
                    font.postscript_name(),
                );
                continue;
            }

            let Some(postscript_name) = font.postscript_name() else {
                log::warn!(
                    "font {:?} in family {:?} has no PostScript name; skipping",
                    font.full_name(),
                    name,
                );
                continue;
            };
            // Dedup is scoped to this single `load_family` call (issue #55472).
            // The same family can be reloaded later under a different `FontKey`
            // (different features/fallbacks); a global check against
            // `font_ids_by_postscript_name` would skip every already-registered
            // font and leave the second call's `font_ids` empty.
            if !postscript_names_seen.insert(postscript_name.clone()) {
                log::warn!(
                    "skipping duplicate font {:?} with PostScript name {:?} \
                     in family {:?}",
                    font.full_name(),
                    postscript_name,
                    name,
                );
                continue;
            }
            let font_id = FontId(self.fonts.len());
            font_ids.push(font_id);
            if features.tag_value_list().iter().any(|(tag, value)| tag == "kern" && *value == 0) {
                self.unkerned.insert(font_id);
            }
            self.font_ids_by_postscript_name
                .insert(postscript_name.clone(), font_id);
            self.postscript_names_by_font_id
                .insert(font_id, postscript_name);
            self.fonts.push(font);
        }
        Ok(font_ids)
    }

    fn advance(&self, font_id: FontId, glyph_id: GlyphId) -> Result<Size<f32>> {
        Ok(size_from_vector2f(
            self.fonts[font_id.0].advance(glyph_id.0)?,
        ))
    }

    fn glyph_for_char(&self, font_id: FontId, ch: char) -> Option<GlyphId> {
        self.fonts[font_id.0].glyph_for_char(ch).map(GlyphId)
    }

    /// The copy of `base` drawn emboldened (`bold`) and/or slanted (`italic`), made the first time it is asked for;
    /// `base` itself when neither is asked for (modified by ibis inc.).
    fn ensure_synthetic(&mut self, base: FontId, bold: bool, italic: bool) -> FontId {
        let base = self.synthetic.get(&base).map_or(base, |s| s.0);
        if !bold && !italic {
            return base;
        }
        if let Some(id) = self.synthetic_ids.get(&(base, bold, italic)) {
            return *id;
        }
        let id = FontId(self.fonts.len());
        let font = self.fonts[base.0].clone();
        self.fonts.push(font);
        if let Some(name) = self.postscript_names_by_font_id.get(&base).cloned() {
            self.postscript_names_by_font_id.insert(id, name);
        }
        if self.unkerned.contains(&base) {
            self.unkerned.insert(id);
        }
        self.synthetic.insert(id, (base, bold, italic));
        self.synthetic_ids.insert((base, bold, italic), id);
        id
    }

    /// Whether a font is drawn emboldened and slanted.
    fn synthetic_style(&self, font_id: FontId) -> (bool, bool) {
        self.synthetic.get(&font_id).map_or((false, false), |s| (s.1, s.2))
    }

    fn id_for_native_font(&mut self, requested_font: CTFont) -> FontId {
        let postscript_name = requested_font.postscript_name();
        if let Some(font_id) = self.font_ids_by_postscript_name.get(&postscript_name) {
            *font_id
        } else {
            let font_id = FontId(self.fonts.len());
            self.font_ids_by_postscript_name
                .insert(postscript_name.clone(), font_id);
            self.postscript_names_by_font_id
                .insert(font_id, postscript_name);
            self.fonts
                .push(font_kit::font::Font::from_core_graphics_font(
                    requested_font.copy_to_CGFont(),
                ));
            font_id
        }
    }

    fn is_emoji(&self, font_id: FontId) -> bool {
        self.postscript_names_by_font_id
            .get(&font_id)
            .is_some_and(|postscript_name| {
                postscript_name == "AppleColorEmoji" || postscript_name == ".AppleColorEmojiUI"
            })
    }

    fn raster_bounds(&self, params: &RenderGlyphParams) -> Result<Bounds<DevicePixels>> {
        let font = &self.fonts[params.font_id.0];
        let scale = Transform2F::from_scale(params.scale_factor);
        let bounds: Bounds<DevicePixels> = bounds_from_rect_i(font.raster_bounds(
            params.glyph_id.0,
            params.font_size.into(),
            scale,
            HintingOptions::None,
            font_kit::canvas::RasterizationOptions::GrayscaleAa,
        )?);

        // Expand the bounds by 1 pixel on each side to give CG room for anti-aliasing.
        let mut bounds = bounds.dilate(DevicePixels(1));
        // A synthetic italic leans out on both sides (right above the baseline, left below it), a synthetic bold's outline
        // goes out all round (modified by ibis inc.).
        let (bold, italic) = self.synthetic_style(params.font_id);
        let em = f32::from(params.font_size) * params.scale_factor;
        if italic {
            let lean = DevicePixels((em * SYNTHETIC_SLANT as f32).ceil() as i32);
            bounds.origin.x -= lean;
            bounds.size.width += lean + lean;
        }
        if bold {
            bounds = bounds.dilate(DevicePixels((em * SYNTHETIC_BOLD_STROKE / 2.0).ceil() as i32 + 1));
        }
        Ok(bounds)
    }

    fn rasterize_glyph(
        &self,
        params: &RenderGlyphParams,
        glyph_bounds: Bounds<DevicePixels>,
    ) -> Result<(Size<DevicePixels>, Vec<u8>)> {
        if glyph_bounds.size.width.0 == 0 || glyph_bounds.size.height.0 == 0 {
            anyhow::bail!("glyph bounds are empty");
        } else {
            // Add an extra pixel when the subpixel variant isn't zero to make room for anti-aliasing.
            let mut bitmap_size = glyph_bounds.size;
            if params.subpixel_variant.x > 0 {
                bitmap_size.width += DevicePixels(1);
            }
            if params.subpixel_variant.y > 0 {
                bitmap_size.height += DevicePixels(1);
            }
            let bitmap_size = bitmap_size;

            let mut bytes;
            let cx;
            if params.is_emoji {
                bytes = vec![0; bitmap_size.width.0 as usize * 4 * bitmap_size.height.0 as usize];
                cx = CGContext::create_bitmap_context(
                    Some(bytes.as_mut_ptr() as *mut _),
                    bitmap_size.width.0 as usize,
                    bitmap_size.height.0 as usize,
                    8,
                    bitmap_size.width.0 as usize * 4,
                    &CGColorSpace::create_device_rgb(),
                    kCGImageAlphaPremultipliedLast,
                );
            } else {
                bytes = vec![0; bitmap_size.width.0 as usize * bitmap_size.height.0 as usize];
                cx = CGContext::create_bitmap_context(
                    Some(bytes.as_mut_ptr() as *mut _),
                    bitmap_size.width.0 as usize,
                    bitmap_size.height.0 as usize,
                    8,
                    bitmap_size.width.0 as usize,
                    &CGColorSpace::create_device_gray(),
                    kCGImageAlphaOnly,
                );
            }

            // Move the origin to bottom left and account for scaling, this
            // makes drawing text consistent with the font-kit's raster_bounds.
            cx.translate(
                -glyph_bounds.origin.x.0 as CGFloat,
                (glyph_bounds.origin.y.0 + glyph_bounds.size.height.0) as CGFloat,
            );
            cx.scale(
                params.scale_factor as CGFloat,
                params.scale_factor as CGFloat,
            );

            let subpixel_shift = params
                .subpixel_variant
                .map(|v| v as f32 / SUBPIXEL_VARIANTS_X as f32);
            cx.set_text_drawing_mode(CGTextDrawingMode::CGTextFill);
            cx.set_allows_antialiasing(true);
            cx.set_should_antialias(true);
            cx.set_allows_font_subpixel_positioning(true);
            cx.set_should_subpixel_position_fonts(true);
            cx.set_allows_font_subpixel_quantization(false);
            cx.set_should_subpixel_quantize_fonts(false);

            if !font_smoothing_enabled() {
                // A bitmap context smooths fonts unless told not to.
                cx.set_allows_font_smoothing(false);
                cx.set_should_smooth_fonts(false);
                cx.set_gray_fill_color(0.0, 1.0);
            } else if params.dilation > 0 {
                let luminance = params.dilation as f64 * 0.25;
                cx.set_should_smooth_fonts(true);
                cx.set_gray_fill_color(luminance, 1.0);
            } else {
                cx.set_gray_fill_color(0.0, 1.0);
            }
            let (bold, italic) = self.synthetic_style(params.font_id);
            let font_size = f32::from(params.font_size) as CGFloat;
            let mut native = self.fonts[params.font_id.0].native_font().clone_with_font_size(font_size);
            if italic {
                // Slanted by the font's matrix, which CoreText draws the glyph through (modified by ibis inc.).
                let matrix = core_graphics::geometry::CGAffineTransform::new(1.0, 0.0, SYNTHETIC_SLANT, 1.0, 0.0, 0.0);
                native = unsafe {
                    CTFont::wrap_under_create_rule(CTFontCreateCopyWithAttributes(
                        native.as_concrete_TypeRef(),
                        font_size,
                        &matrix,
                        std::ptr::null(),
                    ))
                };
            }
            if bold {
                // Filled and outlined in the same colour: the strokes thicker all round (modified by ibis inc.).
                cx.set_text_drawing_mode(CGTextDrawingMode::CGTextFillStroke);
                cx.set_line_width(font_size * SYNTHETIC_BOLD_STROKE as CGFloat);
                let luminance = if font_smoothing_enabled() && params.dilation > 0 { params.dilation as f64 * 0.25 } else { 0.0 };
                cx.set_rgb_stroke_color(luminance, luminance, luminance, 1.0);
            }
            native
                .draw_glyphs(
                    &[params.glyph_id.0 as CGGlyph],
                    &[CGPoint::new(
                        (subpixel_shift.x / params.scale_factor) as CGFloat,
                        (subpixel_shift.y / params.scale_factor) as CGFloat,
                    )],
                    cx,
                );

            if params.is_emoji {
                // Convert from RGBA with premultiplied alpha to BGRA with straight alpha.
                for pixel in bytes.chunks_exact_mut(4) {
                    swap_rgba_pa_to_bgra(pixel);
                }
            }

            Ok((bitmap_size, bytes))
        }
    }

    fn layout_line(&mut self, text: &str, font_size: Pixels, font_runs: &[FontRun]) -> LineLayout {
        // Construct the attributed string, converting UTF8 ranges to UTF16 ranges.
        let mut string = CFMutableAttributedString::new();
        let mut max_ascent = 0.0f32;
        let mut max_descent = 0.0f32;
        // Each run's UTF-16 range and font, to find what the text a glyph run shows asked for (modified by ibis inc.).
        let mut run_ranges: SmallVec<[(isize, isize, FontId); 4]> = SmallVec::new();

        {
            let mut text = text;
            let mut break_ligature = true;
            for run in font_runs {
                let text_run;
                (text_run, text) = text.split_at(run.len);

                let utf16_start = string.char_len(); // insert at end of string
                // note: replace_str may silently ignore codepoints it dislikes (e.g., BOM at start of string)
                string.replace_str(&CFString::new(text_run), CFRange::init(utf16_start, 0));
                let utf16_end = string.char_len();

                let length = utf16_end - utf16_start;
                run_ranges.push((utf16_start, utf16_end, run.font_id));
                let cf_range = CFRange::init(utf16_start, length);
                let font = &self.fonts[run.font_id.0];

                let font_metrics = font.metrics();
                let font_scale = f32::from(font_size) / font_metrics.units_per_em as f32;
                max_ascent = max_ascent.max(font_metrics.ascent * font_scale);
                max_descent = max_descent.max(-font_metrics.descent * font_scale);

                let font_size = if break_ligature {
                    px(f32::from(font_size).next_up())
                } else {
                    font_size
                };
                if self.sized_fonts.len() > 4096 {
                    self.sized_fonts.clear();
                }
                let sized = self
                    .sized_fonts
                    .entry((run.font_id.0, f32::from(font_size).to_bits()))
                    .or_insert_with(|| font.native_font().clone_with_font_size(font_size.into()))
                    .clone();
                unsafe {
                    string.set_attribute(cf_range, kCTFontAttributeName, &sized);
                    if self.unkerned.contains(&run.font_id) {
                        string.set_attribute(cf_range, kCTKernAttributeName, &CFNumber::from(0.0f64));
                    }
                }
                if let Some(admin) = self.administrative_fallbacks.get(&run.font_id) {
                    let text_run = if utf16_start == 0 && text_run.encode_utf16().count() as isize != length {
                        text_run.trim_start_matches('\u{feff}')
                    } else {
                        text_run
                    };
                    let mut offset = utf16_start;
                    let mut chars = text_run.chars().peekable();
                    let mut fallback = None;
                    while let Some(c) = chars.next() {
                        let width = c.len_utf16() as isize;
                        let has_selector = chars.peek().copied().or_else(|| text.chars().next())
                            .is_some_and(|next| matches!(next as u32, 0xfe00..=0xfe0f | 0xe0100..=0xe01ef));
                        if matches!(c as u32, 0x100000..=0x10fffd)
                            && offset + width <= utf16_end
                            && !has_selector
                            && font.glyph_for_char(c).is_none()
                            && admin.glyph_for_char(c).is_some()
                        {
                            let fallback = fallback.get_or_insert_with(|| admin.native_font().clone_with_font_size(font_size.into()));
                            unsafe {
                                string.set_attribute(CFRange::init(offset, width), kCTFontAttributeName, fallback);
                            }
                        }
                        offset += width;
                    }
                }
                break_ligature = !break_ligature;
            }
        }
        // Retrieve the glyphs from the shaped line, converting UTF16 offsets to UTF8 offsets.
        let line = left_to_right_line(&mut string);
        let glyph_runs = line.glyph_runs();
        let mut runs = <Vec<ShapedRun>>::with_capacity(glyph_runs.len() as usize);
        let mut ix_converter = StringIndexConverter::new(text);
        for run in glyph_runs.into_iter() {
            let attributes = run.attributes().unwrap();
            let font = unsafe {
                attributes
                    .get(kCTFontAttributeName)
                    .downcast::<CTFont>()
                    .unwrap()
            };
            let font_id = self.id_for_native_font(font.clone());
            // Text that asked for bold or italic, shown in a font without that face (its own family's, or a fallback
            // CoreText took): drawn emboldened or slanted (modified by ibis inc.).
            let first_index = run.string_indices().first().copied().unwrap_or(0) as isize;
            let wanted = run_ranges
                .iter()
                .find(|(start, end, _)| (*start..*end).contains(&first_index))
                .and_then(|(_, _, id)| self.wanted_styles.get(id).copied());
            let font_id = match wanted {
                Some((want_bold, want_italic)) => {
                    use core_text::font_descriptor::SymbolicTraitAccessors;
                    let traits = font.symbolic_traits();
                    let weight = unsafe { font.all_traits().get(kCTFontWeightTrait).downcast::<CFNumber>().and_then(|n| n.to_f64()).unwrap_or(0.0) };
                    let has_bold = traits.is_bold() || weight >= 0.3;
                    self.ensure_synthetic(font_id, want_bold && !has_bold, want_italic && !traits.is_italic())
                }
                None => font_id,
            };

            let glyphs = match runs.last_mut() {
                Some(run) if run.font_id == font_id => &mut run.glyphs,
                _ => {
                    runs.push(ShapedRun {
                        font_id,
                        glyphs: Vec::with_capacity(run.glyph_count().try_into().unwrap_or(0)),
                    });
                    &mut runs.last_mut().unwrap().glyphs
                }
            };
            // Preserve each glyph's true UTF-8 string index from CoreText (`run.string_indices()`).
            // For RTL runs CoreText returns glyphs in visual left-to-right order with descending string
            // indices, matching `CosmicTextSystem` and keeping `(glyph.id, position, index)` aligned for
            // PDF glyph-to-text mapping, cluster widths, and wrapping (modified by ibis inc., K0129).
            for ((&glyph_id, position), &glyph_utf16_ix) in run
                .glyphs()
                .iter()
                .zip(run.positions().iter())
                .zip(run.string_indices().iter())
            {
                let glyph_utf16_ix = usize::try_from(glyph_utf16_ix).unwrap();
                if ix_converter.utf16_ix > glyph_utf16_ix {
                    // We cannot reuse current index converter, as it can only seek forward. Restart the search.
                    ix_converter = StringIndexConverter::new(text);
                }
                ix_converter.advance_to_utf16_ix(glyph_utf16_ix);
                glyphs.push(ShapedGlyph {
                    id: GlyphId(glyph_id as u32),
                    // CoreText positions use y-up; GPUI uses y-down (matching DirectWrite `-ascenderOffset` and CosmicText `-y_offset`, modified by ibis inc., K0129).
                    position: point(position.x as f32, -position.y as f32).map(px),
                    index: ix_converter.utf8_ix,
                    is_emoji: self.is_emoji(font_id),
                });
            }
        }
        let typographic_bounds = line.get_typographic_bounds();
        LineLayout {
            runs,
            font_size,
            width: typographic_bounds.width.into(),
            ascent: max_ascent.into(),
            descent: max_descent.into(),
            len: text.len(),
            ligatures: Vec::new(),
            bidi: Vec::new(),
        }
    }
}

#[derive(Debug, Clone)]
struct StringIndexConverter<'a> {
    text: &'a str,
    /// Index in UTF-8 bytes
    utf8_ix: usize,
    /// Index in UTF-16 code units
    utf16_ix: usize,
}

impl<'a> StringIndexConverter<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            text,
            utf8_ix: 0,
            utf16_ix: 0,
        }
    }

    fn advance_to_utf16_ix(&mut self, utf16_target: usize) {
        for (ix, c) in self.text[self.utf8_ix..].char_indices() {
            if self.utf16_ix >= utf16_target {
                self.utf8_ix += ix;
                return;
            }
            self.utf16_ix += c.len_utf16();
        }
        self.utf8_ix = self.text.len();
    }
}

fn font_kit_metrics_to_metrics(metrics: Metrics) -> FontMetrics {
    FontMetrics {
        units_per_em: metrics.units_per_em,
        ascent: metrics.ascent,
        descent: metrics.descent,
        line_gap: metrics.line_gap,
        underline_position: metrics.underline_position,
        underline_thickness: metrics.underline_thickness,
        cap_height: metrics.cap_height,
        x_height: metrics.x_height,
        bounding_box: bounds_from_rect(metrics.bounding_box),
    }
}

fn bounds_from_rect(rect: RectF) -> Bounds<f32> {
    Bounds {
        origin: point(rect.origin_x(), rect.origin_y()),
        size: size(rect.width(), rect.height()),
    }
}

fn bounds_from_rect_i(rect: RectI) -> Bounds<DevicePixels> {
    Bounds {
        origin: point(DevicePixels(rect.origin_x()), DevicePixels(rect.origin_y())),
        size: size(DevicePixels(rect.width()), DevicePixels(rect.height())),
    }
}

// impl From<Vector2I> for Size<DevicePixels> {
//     fn from(value: Vector2I) -> Self {
//         size(value.x().into(), value.y().into())
//     }
// }

// impl From<RectI> for Bounds<i32> {
//     fn from(rect: RectI) -> Self {
//         Bounds {
//             origin: point(rect.origin_x(), rect.origin_y()),
//             size: size(rect.width(), rect.height()),
//         }
//     }
// }

// impl From<Point<u32>> for Vector2I {
//     fn from(size: Point<u32>) -> Self {
//         Vector2I::new(size.x as i32, size.y as i32)
//     }
// }

fn size_from_vector2f(vec: Vector2F) -> Size<f32> {
    size(vec.x(), vec.y())
}

fn fontkit_weight(value: FontWeight) -> FontkitWeight {
    FontkitWeight(value.0)
}

fn fontkit_style(style: FontStyle) -> FontkitStyle {
    match style {
        FontStyle::Normal => FontkitStyle::Normal,
        FontStyle::Italic => FontkitStyle::Italic,
        FontStyle::Oblique => FontkitStyle::Oblique,
    }
}

// Some fonts may have no attributes despite `core_text` requiring them (and panicking).
// This is the same version as `core_text` has without `expect` calls.
mod lenient_font_attributes {
    use core_foundation::{
        base::{CFRetain, CFType, TCFType},
        string::{CFString, CFStringRef},
    };
    use core_text::font_descriptor::{
        CTFontDescriptor, CTFontDescriptorCopyAttribute, kCTFontFamilyNameAttribute,
    };

    pub fn family_name(descriptor: &CTFontDescriptor) -> Option<String> {
        unsafe { get_string_attribute(descriptor, kCTFontFamilyNameAttribute) }
    }

    fn get_string_attribute(
        descriptor: &CTFontDescriptor,
        attribute: CFStringRef,
    ) -> Option<String> {
        unsafe {
            let value = CTFontDescriptorCopyAttribute(descriptor.as_concrete_TypeRef(), attribute);
            if value.is_null() {
                return None;
            }

            let value = CFType::wrap_under_create_rule(value);
            assert!(value.instance_of::<CFString>());
            let s = wrap_under_get_rule(value.as_CFTypeRef() as CFStringRef);
            Some(s.to_string())
        }
    }

    unsafe fn wrap_under_get_rule(reference: CFStringRef) -> CFString {
        unsafe {
            assert!(!reference.is_null(), "Attempted to create a NULL object.");
            let reference = CFRetain(reference as *const ::std::os::raw::c_void) as CFStringRef;
            TCFType::wrap_under_create_rule(reference)
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::MacTextSystem;
    use gpui::{FontRun, GlyphId, PlatformTextSystem, font, px};

    #[test]
    fn test_layout_line_bom_char() {
        let fonts = MacTextSystem::new();
        let font_id = fonts.font_id(&font("Helvetica")).unwrap();
        let line = "\u{feff}";
        let mut style = FontRun {
            font_id,
            len: line.len(),
        };

        let layout = fonts.layout_line(line, px(16.), &[style]);
        assert_eq!(layout.len, line.len());
        assert!(layout.runs.is_empty());

        let line = "a\u{feff}b";
        style.len = line.len();
        let layout = fonts.layout_line(line, px(16.), &[style]);
        assert_eq!(layout.len, line.len());
        assert_eq!(layout.runs.len(), 1);
        assert_eq!(layout.runs[0].glyphs.len(), 2);
        assert_eq!(layout.runs[0].glyphs[0].id, GlyphId(68u32)); // a
        // There's no glyph for \u{feff}
        assert_eq!(layout.runs[0].glyphs[1].id, GlyphId(69u32)); // b

        let line = "\u{feff}ab";
        let font_runs = &[
            FontRun {
                len: "\u{feff}".len(),
                font_id,
            },
            FontRun {
                len: "ab".len(),
                font_id,
            },
        ];
        let layout = fonts.layout_line(line, px(16.), font_runs);
        assert_eq!(layout.len, line.len());
        assert_eq!(layout.runs.len(), 1);
        assert_eq!(layout.runs[0].glyphs.len(), 2);
        // There's no glyph for \u{feff}
        assert_eq!(layout.runs[0].glyphs[0].id, GlyphId(68u32)); // a
        assert_eq!(layout.runs[0].glyphs[1].id, GlyphId(69u32)); // b
    }

    #[test]
    fn test_layout_line_zwnj_insertion() {
        let fonts = MacTextSystem::new();
        let font_id = fonts.font_id(&font("Helvetica")).unwrap();

        let text = "hello world";
        let font_runs = &[
            FontRun { font_id, len: 5 }, // "hello"
            FontRun { font_id, len: 6 }, // " world"
        ];

        let layout = fonts.layout_line(text, px(16.), font_runs);
        assert_eq!(layout.len, text.len());

        for run in &layout.runs {
            for glyph in &run.glyphs {
                assert!(
                    glyph.index < text.len(),
                    "Glyph index {} is out of bounds for text length {}",
                    glyph.index,
                    text.len()
                );
            }
        }

        // Test with different font runs - should not insert ZWNJ
        let font_id2 = fonts.font_id(&font("Times")).unwrap_or(font_id);
        let font_runs_different = &[
            FontRun { font_id, len: 5 }, // "hello"
            // " world"
            FontRun {
                font_id: font_id2,
                len: 6,
            },
        ];

        let layout2 = fonts.layout_line(text, px(16.), font_runs_different);
        assert_eq!(layout2.len, text.len());

        for run in &layout2.runs {
            for glyph in &run.glyphs {
                assert!(
                    glyph.index < text.len(),
                    "Glyph index {} is out of bounds for text length {}",
                    glyph.index,
                    text.len()
                );
            }
        }
    }

    #[test]
    fn test_layout_line_zwnj_edge_cases() {
        let fonts = MacTextSystem::new();
        let font_id = fonts.font_id(&font("Helvetica")).unwrap();

        let text = "hello";
        let font_runs = &[FontRun { font_id, len: 5 }];
        let layout = fonts.layout_line(text, px(16.), font_runs);
        assert_eq!(layout.len, text.len());

        let text = "abc";
        let font_runs = &[
            FontRun { font_id, len: 1 }, // "a"
            FontRun { font_id, len: 1 }, // "b"
            FontRun { font_id, len: 1 }, // "c"
        ];
        let layout = fonts.layout_line(text, px(16.), font_runs);
        assert_eq!(layout.len, text.len());

        for run in &layout.runs {
            for glyph in &run.glyphs {
                assert!(
                    glyph.index < text.len(),
                    "Glyph index {} is out of bounds for text length {}",
                    glyph.index,
                    text.len()
                );
            }
        }

        // Test with empty text
        let text = "";
        let font_runs = &[];
        let layout = fonts.layout_line(text, px(16.), font_runs);
        assert_eq!(layout.len, 0);
        assert!(layout.runs.is_empty());
    }

    #[test]
    fn test_font_variations_variable_and_static_fonts() {
        use gpui::{Font, FontId, FontWeight};

        let fonts = MacTextSystem::new();

        // Static font returns empty variations for both Regular and Bold.
        let helv_reg = fonts.font_id(&font("Helvetica")).unwrap();
        let helv_bold = fonts
            .font_id(&Font {
                weight: FontWeight::BOLD,
                ..font("Helvetica")
            })
            .unwrap();
        assert!(fonts.font_variations(helv_reg).is_empty());
        assert!(fonts.font_variations(helv_bold).is_empty());

        // Out-of-bounds FontId safely returns empty without panicking.
        assert!(fonts.font_variations(FontId(999_999)).is_empty());

        // macOS built-in OpenType variable font: STIX Two Text (wght 400..700).
        if let Ok(stix_reg) = fonts.font_id(&font("STIX Two Text")) {
            let stix_bold = fonts
                .font_id(&Font {
                    weight: FontWeight::BOLD,
                    ..font("STIX Two Text")
                })
                .unwrap();
            assert_ne!(stix_reg, stix_bold);
            let bold_vars = fonts.font_variations(stix_bold);
            let bold_wght = bold_vars
                .iter()
                .find(|(tag, _)| tag == b"wght")
                .map(|(_, v)| *v);
            assert!(
                bold_wght.is_some_and(|w| w >= 700.0),
                "expected STIX Two Text Bold wght >= 700, got {bold_vars:?}"
            );
            let reg_vars = fonts.font_variations(stix_reg);
            let reg_wght = reg_vars
                .iter()
                .find(|(tag, _)| tag == b"wght")
                .map(|(_, v)| *v)
                .unwrap_or(400.0);
            assert!(
                bold_wght.unwrap() > reg_wght,
                "expected Bold wght > Regular wght ({bold_vars:?} vs {reg_vars:?})"
            );
        }

        // macOS system UI variable font (.AppleSystemUIFont / SFNS).
        let sys_reg = fonts.font_id(&font(".SystemUIFont")).unwrap();
        let sys_bold = fonts
            .font_id(&Font {
                weight: FontWeight::BOLD,
                ..font(".SystemUIFont")
            })
            .unwrap();
        assert_ne!(sys_reg, sys_bold);
        let sys_bold_vars = fonts.font_variations(sys_bold);
        let sys_bold_wght = sys_bold_vars
            .iter()
            .find(|(tag, _)| tag == b"wght")
            .map(|(_, v)| *v);
        assert!(
            sys_bold_wght.is_some_and(|w| w >= 700.0),
            "expected .SystemUIFont Bold wght >= 700, got {sys_bold_vars:?}"
        );

        // macOS AAT variable font: Skia.
        if let Ok(skia_bold) = fonts.font_id(&Font {
            weight: FontWeight::BOLD,
            ..font("Skia")
        }) {
            let skia_vars = fonts.font_variations(skia_bold);
            assert!(
                skia_vars.iter().any(|(tag, _)| tag == b"wght"),
                "expected Skia Bold to expose wght axis, got {skia_vars:?}"
            );
        }
    }
}

/// The axis values (`wght`, `wdth`, ...) of `font` when it is an instance of a variable font,
/// read from CoreText's `CTFontCopyVariation` dictionary; empty for a static font or a variable
/// font at its default coordinates (modified by ibis inc., K0192).
fn ct_font_variations(font: core_text::font::CTFontRef) -> Vec<([u8; 4], f32)> {
    use core_foundation::dictionary::{CFDictionary, CFDictionaryRef};
    unsafe extern "C" {
        fn CTFontCopyVariation(font: core_text::font::CTFontRef) -> CFDictionaryRef;
    }
    let dict_ref = unsafe { CTFontCopyVariation(font) };
    if dict_ref.is_null() {
        return Vec::new();
    }
    // `CTFontCopyVariation` follows the Create Rule (caller owns the returned dictionary).
    let dict: CFDictionary<CFType, CFType> =
        unsafe { CFDictionary::wrap_under_create_rule(dict_ref) };
    let (keys, values) = dict.get_keys_and_values();
    let mut out = Vec::with_capacity(keys.len());
    for (key_ptr, val_ptr) in keys.into_iter().zip(values.into_iter()) {
        if key_ptr.is_null() || val_ptr.is_null() {
            continue;
        }
        let key = unsafe { CFType::wrap_under_get_rule(key_ptr) };
        let val = unsafe { CFType::wrap_under_get_rule(val_ptr) };
        let Some(tag_num) = key.downcast::<CFNumber>() else {
            continue;
        };
        let Some(val_num) = val.downcast::<CFNumber>() else {
            continue;
        };
        let Some(tag_i64) = tag_num.to_i64() else {
            continue;
        };
        let Ok(tag_u32) = u32::try_from(tag_i64) else {
            continue;
        };
        let Some(val_f64) = val_num.to_f64() else {
            continue;
        };
        if !val_f64.is_finite() {
            continue;
        }
        out.push((tag_u32.to_be_bytes(), val_f64 as f32));
    }
    out.sort_by_key(|(tag, _)| *tag);
    out
}

/// The index of the font with PostScript name `name` in the font file `read` reads from (0 for a file of one font, and for a name that is not found in a collection)
/// (modified by ibis inc., K0068).
fn face_index_in_file(read: &dyn Fn(usize, usize) -> Option<Vec<u8>>, name: Option<String>) -> Option<u32> {
    let head = read(0, 12)?;
    if !head.starts_with(b"ttcf") {
        return Some(0);
    }
    let count = u32::from_be_bytes([head[8], head[9], head[10], head[11]]);
    Some((0..count).find(|&i| collection_postscript_name_in(read, i) == name).unwrap_or(0))
}

/// The PostScript name (name ID 6) of font `index` of the TrueType collection `data`, read from its `name` table
/// (modified by ibis inc.: added).
fn collection_postscript_name(data: &[u8], index: u32) -> Option<String> {
    collection_postscript_name_in(&|at, len| data.get(at..at.checked_add(len)?).map(<[u8]>::to_vec), index)
}

/// The same, for a collection that is read where it is (a file: `read(offset, length)`), the `name` table only (modified by ibis inc., K0068).
fn collection_postscript_name_in(read: &dyn Fn(usize, usize) -> Option<Vec<u8>>, index: u32) -> Option<String> {
    let u16_of = |b: &[u8], at: usize| b.get(at..at + 2).map(|b| u16::from_be_bytes([b[0], b[1]]) as usize);
    let u32_of = |b: &[u8], at: usize| b.get(at..at + 4).map(|b| u32::from_be_bytes([b[0], b[1], b[2], b[3]]) as usize);
    let font = u32_of(&read(12 + 4 * index as usize, 4)?, 0)?;
    let tables = u16_of(&read(font + 4, 2)?, 0)?;
    let records = read(font + 12, 16 * tables)?;
    let (name_offset, name_length) = (0..tables).find_map(|t| {
        let record = 16 * t;
        (records.get(record..record + 4)? == b"name").then(|| Some((u32_of(&records, record + 8)?, u32_of(&records, record + 12)?)))?
    })?;
    let table = read(name_offset, name_length)?;
    let count = u16_of(&table, 2)?;
    let strings = u16_of(&table, 4)?;
    let mut found = None;
    for n in 0..count {
        let record = 6 + 12 * n;
        if u16_of(&table, record + 6)? != 6 {
            continue;
        }
        let (platform, length, offset) = (u16_of(&table, record)?, u16_of(&table, record + 8)?, u16_of(&table, record + 10)?);
        let bytes = table.get(strings + offset..strings + offset + length)?;
        let text = match platform {
            // Windows: UTF-16 big endian.
            3 => String::from_utf16(&bytes.chunks_exact(2).map(|c| u16::from_be_bytes([c[0], c[1]])).collect::<Vec<_>>()).ok()?,
            // Macintosh: ASCII for the names that matter.
            1 => String::from_utf8_lossy(bytes).into_owned(),
            _ => continue,
        };
        if platform == 3 {
            return Some(text);
        }
        found.get_or_insert(text);
    }
    found
}

/// A font file (the `index`th font when it is a collection) reduced to the tables with the tags asked for, as an sfnt of one font (modified by ibis inc., K0068): its header, a
/// directory of the tables the font has among them, and their bytes. `read(offset, length)` reads from the file where it is. A table of 64 MB or more is left out. This is the same function
/// as `sfnt_of_tables` of the Linux, iOS and Web fork (`gpui-pre-wgpu`, `cosmic_text_system.rs`).
fn sfnt_of_tables(read: &dyn Fn(usize, usize) -> Option<Vec<u8>>, index: u32, tags: &[[u8; 4]]) -> Option<Vec<u8>> {
    let u32_of = |b: &[u8], at: usize| b.get(at..at + 4).map(|b| u32::from_be_bytes([b[0], b[1], b[2], b[3]]));
    let head = read(0, 12)?;
    let face = if head.starts_with(b"ttcf") {
        if index >= u32_of(&head, 8)? {
            return None;
        }
        u32_of(&read(12 + 4 * index as usize, 4)?, 0)? as usize
    } else {
        0
    };
    let header = read(face, 12)?;
    let count = u16::from_be_bytes([header[4], header[5]]) as usize;
    let records = read(face + 12, 16 * count)?;
    let mut found: Vec<([u8; 4], u32, Vec<u8>)> = Vec::new();
    for tag in tags {
        let Some(record) = (0..count).map(|i| &records[16 * i..16 * i + 16]).find(|r| &r[..4] == tag) else { continue };
        let (checksum, offset, length) = (u32_of(record, 4)?, u32_of(record, 8)? as usize, u32_of(record, 12)? as usize);
        if length >= 64 << 20 {
            continue;
        }
        found.push((*tag, checksum, read(offset, length)?));
    }
    // The directory is in the order of the tags (a reader looks a table up by binary search: skrifa, harfrust).
    found.sort_by_key(|(tag, _, _)| *tag);
    let directory_end = 12 + 16 * found.len();
    let mut out = Vec::new();
    out.extend_from_slice(&header[..4]);
    out.extend_from_slice(&(found.len() as u16).to_be_bytes());
    out.extend_from_slice(&[0; 6]);
    let mut body_at = directory_end;
    for (tag, checksum, bytes) in &found {
        out.extend_from_slice(tag);
        out.extend_from_slice(&checksum.to_be_bytes());
        out.extend_from_slice(&(body_at as u32).to_be_bytes());
        out.extend_from_slice(&(bytes.len() as u32).to_be_bytes());
        body_at += bytes.len().div_ceil(4) * 4;
    }
    for (_, _, bytes) in &found {
        out.extend_from_slice(bytes);
        out.resize(out.len().div_ceil(4) * 4, 0);
    }
    Some(out)
}

/// The CTLine of `string` laid out with LTR paragraph base direction whatever its first strong character is (modified by ibis inc., K0129):
/// `CTLine::new_with_attributed_string` without a base direction infers direction from the first strong character (UBA P2/P3), reversing the run
/// order of a line starting with Hebrew/Arabic followed by Latin. Setting `kCTParagraphStyleSpecifierBaseWritingDirection = kCTWritingDirectionLeftToRight`
/// fixes the paragraph base direction to LTR (matching DirectWrite's `DWRITE_READING_DIRECTION_LEFT_TO_RIGHT`) while keeping UBA active so each RTL run
/// still shapes right-to-left (Arabic cursive joining, `لا` ligatures, Hebrew visual order). Using `kCTTypesetterOptionForcedEmbeddingLevel = 0`
/// instead disabled UBA altogether and reversed every Arabic/Hebrew word.
fn left_to_right_line(string: &mut CFMutableAttributedString) -> CTLine {
    const K_CT_PARAGRAPH_STYLE_SPECIFIER_BASE_WRITING_DIRECTION: u32 = 13;
    const K_CT_WRITING_DIRECTION_LEFT_TO_RIGHT: i8 = 0;

    #[repr(C)]
    struct CTParagraphStyleSetting {
        spec: u32,
        value_size: usize,
        value: *const std::ffi::c_void,
    }

    unsafe extern "C" {
        fn CTParagraphStyleCreate(
            settings: *const CTParagraphStyleSetting,
            setting_count: usize,
        ) -> core_foundation::base::CFTypeRef;
    }

    let len = string.char_len();
    if len > 0 {
        thread_local! {
            static LTR_PARAGRAPH_STYLE: Option<CFType> = {
                let direction = K_CT_WRITING_DIRECTION_LEFT_TO_RIGHT;
                let setting = CTParagraphStyleSetting {
                    spec: K_CT_PARAGRAPH_STYLE_SPECIFIER_BASE_WRITING_DIRECTION,
                    value_size: std::mem::size_of::<i8>(),
                    value: (&direction as *const i8).cast(),
                };
                unsafe {
                    let style_ref = CTParagraphStyleCreate(&setting, 1);
                    (!style_ref.is_null()).then(|| CFType::wrap_under_create_rule(style_ref))
                }
            };
        }
        LTR_PARAGRAPH_STYLE.with(|style| {
            if let Some(style) = style {
                unsafe {
                    string.set_attribute(
                        CFRange::init(0, len),
                        kCTParagraphStyleAttributeName,
                        style,
                    );
                }
            }
        });
    }
    CTLine::new_with_attributed_string(string.as_concrete_TypeRef())
}

#[cfg(test)]
mod k0129_rtl_shaping_tests {
    use super::*;
    use gpui::{FontRun, PlatformTextSystem, font, px};

    fn shape(text: &str) -> LineLayout {
        let ts = MacTextSystem::new();
        let fid = ts.font_id(&font("Arial")).unwrap_or_else(|_| ts.font_id(&font("Helvetica")).unwrap());
        ts.layout_line(text, px(12.0), &[FontRun { len: text.len(), font_id: fid }])
    }

    #[test]
    fn arabic_word_shapes_rtl_with_true_indices_and_joined_width() {
        let text = "مرحبا";
        let layout = shape(text);
        let glyphs: Vec<&ShapedGlyph> = layout.runs.iter().flat_map(|r| &r.glyphs).collect();
        assert_eq!(glyphs.len(), 5, "مرحبا shapes into 5 glyphs");
        // Visual left-to-right order: ا (byte 8) on the left, م (byte 0) on the right.
        let indices: Vec<usize> = glyphs.iter().map(|g| g.index).collect();
        assert_eq!(indices, vec![8, 6, 4, 2, 0], "RTL glyphs keep true descending UTF-8 indices");
        for pair in glyphs.windows(2) {
            assert!(pair[0].position.x < pair[1].position.x, "glyph x increases left-to-right");
        }
        // Joined width of Arial 12pt مرحبا is ~22.63 pt (Word 365: 22.61 pt), not unjoined/forced-LTR 21.69 pt.
        let w = f32::from(layout.width);
        assert!((w - 22.63).abs() < 0.5, "joined Arabic width should be ~22.63 pt, got {w}");
    }

    #[test]
    fn arabic_lam_alef_forms_single_ligature_glyph() {
        let text = "لا";
        let layout = shape(text);
        let glyphs: Vec<&ShapedGlyph> = layout.runs.iter().flat_map(|r| &r.glyphs).collect();
        assert_eq!(glyphs.len(), 1, "لا must form a 1-glyph ligature, got {glyphs:?}");
        assert_eq!(glyphs[0].index, 0);
        let w = f32::from(layout.width);
        assert!((w - 6.53).abs() < 0.5, "لا ligature width should be ~6.53 pt, got {w}");
    }

    #[test]
    fn mixed_hebrew_and_latin_keeps_ltr_paragraph_run_order_and_rtl_words() {
        let text = "שלום abc עולם";
        let layout = shape(text);
        let glyphs: Vec<&ShapedGlyph> = layout.runs.iter().flat_map(|r| &r.glyphs).collect();
        let shalom_end = "שלום".len();
        let abc_start = "שלום ".len();
        let abc_end = "שלום abc".len();
        let olam_start = "שלום abc ".len();

        let first_word_xs: Vec<(usize, f32)> = glyphs.iter().filter(|g| g.index < shalom_end).map(|g| (g.index, f32::from(g.position.x))).collect();
        let latin_xs: Vec<(usize, f32)> = glyphs.iter().filter(|g| g.index >= abc_start && g.index < abc_end).map(|g| (g.index, f32::from(g.position.x))).collect();
        let second_word_xs: Vec<(usize, f32)> = glyphs.iter().filter(|g| g.index >= olam_start).map(|g| (g.index, f32::from(g.position.x))).collect();

        assert_eq!(first_word_xs.len(), 4);
        assert_eq!(latin_xs.len(), 3);
        assert_eq!(second_word_xs.len(), 4);
        // LTR paragraph base: שלום (left) < abc (middle) < עולם (right).
        assert!(first_word_xs.last().unwrap().1 < latin_xs.first().unwrap().1, "first Hebrew word stays left of Latin");
        assert!(latin_xs.last().unwrap().1 < second_word_xs.first().unwrap().1, "Latin stays left of second Hebrew word");
        // Inside each Hebrew word: RTL visual order (indices strictly descend as x increases).
        assert!(first_word_xs.windows(2).all(|w| w[0].0 > w[1].0 && w[0].1 < w[1].1), "first Hebrew word is RTL inside: {first_word_xs:?}");
        assert!(second_word_xs.windows(2).all(|w| w[0].0 > w[1].0 && w[0].1 < w[1].1), "second Hebrew word is RTL inside: {second_word_xs:?}");
        // Inside Latin: LTR visual order.
        assert!(latin_xs.windows(2).all(|w| w[0].0 < w[1].0 && w[0].1 < w[1].1), "Latin is LTR inside: {latin_xs:?}");
    }

    #[test]
    fn arabic_harakat_vertical_offsets_follow_gpui_y_down_coordinates() {
        // إِلَّا: kasra (U+0650, below base) must have positive y (down), shadda+fatha (above base) negative y (up).
        let text = "إِلَّا";
        let layout = shape(text);
        let glyphs: Vec<&ShapedGlyph> = layout.runs.iter().flat_map(|r| &r.glyphs).collect();
        let kasra_byte = text.find('\u{0650}').unwrap();
        let shadda_byte = text.find('\u{0651}').unwrap();
        let fatha_byte = text.find('\u{064e}').unwrap();
        let kasra_y = glyphs.iter().find(|g| g.index == kasra_byte).map(|g| f32::from(g.position.y));
        let above_y = glyphs
            .iter()
            .find(|g| g.index == shadda_byte || g.index == fatha_byte)
            .map(|g| f32::from(g.position.y));
        assert!(kasra_y.is_some_and(|y| y > 0.0), "kasra must sit below baseline (+y in GPUI): {kasra_y:?}");
        assert!(above_y.is_some_and(|y| y < 0.0), "shadda/fatha must sit above baseline (-y in GPUI): {above_y:?}");
    }

    #[test]
    fn k0129_o13_arabic_and_hebrew_single_words_and_mixed_lines_match_ltr_base() {
        let glyph_ids = |text: &str| -> Vec<(FontId, GlyphId)> {
            let layout = shape(text);
            layout
                .runs
                .iter()
                .flat_map(|r| r.glyphs.iter().map(move |g| (r.font_id, g.id)))
                .collect()
        };
        let alone = |seen: &str| -> Vec<(FontId, GlyphId)> {
            seen.chars()
                .flat_map(|c| glyph_ids(&c.to_string()))
                .collect()
        };
        // O13 lines 1, 2, 4, 6, 7 from K0129-rtl-glyph-order.md
        for (input, expected_visual) in [
            ("\u{627}\u{62f}\u{631}\u{648}", "\u{648}\u{631}\u{62f}\u{627}"),
            ("\u{5e9}\u{5dc}\u{5d5}\u{5dd}", "\u{5dd}\u{5d5}\u{5dc}\u{5e9}"),
            ("\u{5e9}\u{5dc}\u{5d5}\u{5dd} def", "\u{5dd}\u{5d5}\u{5dc}\u{5e9} def"),
            ("a \u{5d0}\u{5d1} 12", "a 12 \u{5d1}\u{5d0}"),
            ("a(\u{5d0}\u{5d1})b", "a(\u{5d1}\u{5d0})b"),
        ] {
            assert_eq!(
                glyph_ids(input),
                alone(expected_visual),
                "{input:?} should shape visually as {expected_visual:?} left-to-right"
            );
        }
    }
}
