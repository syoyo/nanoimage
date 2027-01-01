add_rules("mode.debug", "mode.release")

set_languages("c11", "c++17")

option("simd")
    set_default(false)
    set_showmenu(true)
    set_description("Enable optional x86 SIMD PNG helpers")

option("custom_png_codec")
    set_default(false)
    set_showmenu(true)
    set_description("Enable optional fpnge/fpng custom PNG codec bridge")

local core_sources = {
    "hosted/nanoimage_alloc.c",
    "hosted/nanoimage_write.c",
    "hosted/nanoimage_simd.c",
    "src/nanoimage_core.c",
    "src/nanoimage_bmp_core.c",
    "src/nanoimage_tga_core.c",
    "src/nanoimage_gif_core.c",
    "src/nanoimage_gif_collect.c",
    "src/nanoimage_png_core.c",
    "src/nanoimage_png_collect.c",
    "src/nanoimage_jpeg_core.c",
    "src/nanoimage_inflate.c",
    "src/nanoimage_deflate.c",
    "src/nanoimage_jpeg_write_core.c",
    "src/nanoimage_load_core.c",
    "hosted/nanoimage_zlib.c",
    "hosted/nanoimage_strerror.c",
    "hosted/nanoimage_png.c",
    "hosted/nanoimage_png_write.c",
    "hosted/nanoimage_jpeg.c",
    "hosted/nanoimage_jpeg_write.c",
    "hosted/nanoimage_bmp.c",
    "hosted/nanoimage_bmp_write.c",
    "hosted/nanoimage_tga.c",
    "hosted/nanoimage_tga_write.c",
    "hosted/nanoimage_gif.c",
    "hosted/nanoimage_gif_write.c"
}

local function add_core_sources()
    add_includedirs("include", "src", "hosted")
    add_files(core_sources)
    if has_config("simd") or has_config("custom_png_codec") then
        add_defines("NANOIMAGE_ENABLE_SIMD")
        add_files("hosted/nanoimage_simd_sse2.c", {cxflags = "-msse2"})
        add_files("hosted/nanoimage_simd_sse41.c", {cxflags = "-msse4.1"})
        add_files("hosted/nanoimage_simd_avx.c", {cxflags = "-mavx"})
        add_files("hosted/nanoimage_simd_avx2.c", {cxflags = "-mavx2"})
    end
    if has_config("custom_png_codec") then
        add_defines("NANOIMAGE_ENABLE_CUSTOM_PNG_CODEC")
        add_files("hosted/nanoimage_fpnge_bridge.cc",
                  {cxxflags = {"-msse4.1", "-mpclmul", "-fno-strict-aliasing"}})
        add_files("hosted/nanoimage_fpng_bridge.cc",
                  {cxxflags = {"-msse4.1", "-mpclmul", "-fno-strict-aliasing"}})
    end
end

target("nanoimage_example")
    set_kind("binary")
    add_files("examples/load_image.c")
    add_core_sources()
    add_links("m", "z")

target("nanoimage_test")
    set_kind("binary")
    add_files("tests/test_nanoimage.c")
    add_core_sources()
    add_links("m", "z")

target("nanoimage_png_benchmark")
    set_kind("binary")
    add_files("benchmarks/png_benchmark.c")
    add_core_sources()
    add_links("m", "z")

target("nanoimage_fuzz")
    set_kind("binary")
    set_toolchains("clang")
    add_files("tests/fuzz/fuzz_nanoimage.c")
    add_core_sources()
    add_links("m", "z")
    add_cxflags("-fsanitize=fuzzer,address", {force = true})
    add_ldflags("-fsanitize=fuzzer,address", {force = true})

target("nanoimage_writer_fuzz")
    set_kind("binary")
    set_toolchains("clang")
    add_files("tests/fuzz/fuzz_nanoimage_writer.c")
    add_core_sources()
    add_links("m", "z")
    add_cxflags("-fsanitize=fuzzer,address", {force = true})
    add_ldflags("-fsanitize=fuzzer,address", {force = true})
