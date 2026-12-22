#ifndef NANOIMAGE_SAFE_H_
#define NANOIMAGE_SAFE_H_
#ifdef __SAFE_C__
#define NI_COUNT(n) __counted_by(n)
#define NI_COUNT_OR_NULL(n) __counted_by_or_null(n)
#define NI_NULLABLE _Nullable
#define NI_VIEW _View
#define NI_UNCHECKED _Unchecked
#else
#define NI_COUNT(n)
#define NI_COUNT_OR_NULL(n)
#define NI_NULLABLE
#define NI_VIEW
#define NI_UNCHECKED
#endif
#endif
