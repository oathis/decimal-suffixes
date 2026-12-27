# Manuscript 1.0.1 · 27 December 2026

The statements, numerical constants, author, licenses and proof programs of version 1.0.0 are unchanged.

- Section 2 cites OEIS A033664 and the generators by H. J. Smith, A. P. Heinz and M. S. Branicky.
- Section 3 credits Liu (1996) and Butler and Siegel (2013) for the row-sum bounds and their propagation. The ratios are restricted to unit states.
- Section 4 gives the exact cumulative count by padding and explains how the example 103 affects the induction in arXiv:1609.05950v1. The issue concerns the use of exact digit lengths in that argument. The stated decimal bound follows independently.
- Section 6 distinguishes the paper proof of the cumulative identity from the inequality used in Lean.
- References 14–16 and the Korean guide were updated. For the changes to the TeX source, see changes.diff.

The 13 Lean modules and C and Python verifier sources match the first release byte for byte. Rebuild.py was run with --replay, followed by the Python check. See rebuild.txt and python-check.txt. The original PowerShell verification log is retained in verification.txt. The two compiler-backed checks still rely on the Lean toolchain and runtime. No independent human review is claimed.

Original release https://github.com/oathis/decimal-suffixes/releases/tag/v1.0.0
Preprint https://doi.org/10.83249/ysz6-nk09
