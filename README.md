# Decimal prime suffixes and convolution powers

**English** · [한국어](README.ko.md)

**Jaesik Kim** · [ORCID 0009-0008-3220-5541](https://orcid.org/0009-0008-3220-5541) · [Releases](https://github.com/oathis/decimal-suffixes/releases)

[Earlier paper and verification files](#earlier-paper) · [RC1 release for both companion papers](https://github.com/oathis/decimal-suffixes/releases/tag/suffixes-convolution-rc1)

## Two companion preprints · RC1 · 28 December 2026

| Paper | Manuscript | DOI | Lean 4 |
| --- | --- | --- | --- |
| A. [Subexponential growth for decimal prime suffixes with zeros allowed](https://www.alphaxiv.org/abs/2612.decimal-prime-suffixes-subexponential-growth) | [PDF](papers/DecimalSuffixes-Entropy-RC1.pdf) · [TeX](papers/DecimalSuffixes-Entropy-RC1.tex) | [10.83249/ky4s-2n45](https://doi.org/10.83249/ky4s-2n45) | [SuffixTheorem](papers/checks/SuffixTheorem.lean) |
| B. [Lower dimension of convolution powers of invariant measures on the circle](https://www.alphaxiv.org/abs/2612.convolution-powers-invariant-measures-circle) | [PDF](papers/ConvolutionPowers-RC1.pdf) · [TeX](papers/ConvolutionPowers-RC1.tex) | [10.83249/9f3m-eq47](https://doi.org/10.83249/9f3m-eq47) | [CircleTheorem](papers/checks/CircleTheorem.lean) |

**Paper A** studies the count $P(n)$ of $n$-digit integers for which every nonempty decimal suffix is prime. For example, 103 qualifies because 03 has value 3. We prove $\log(1+P(n))=o(n)$. Infinitude remains open here. The paper also gives a spectral radius limit for nested finite sieves over sets of primes coprime to 10 with divergent reciprocal sum.

**Paper B** considers an ergodic invariant probability of positive entropy for multiplication by an integer $a \ge 2$ on the circle. The lower Hausdorff dimensions of its convolution powers tend to one. This addresses [Lindenstrauss, Meiri and Peres, Section 10, question 2](https://arxiv.org/pdf/math/9905213#page=30). The two papers share an estimate for sums of independent digit blocks.

**Verify the new papers** using the [proof guide](papers/README.md), [verification script](papers/verify.py) and [recorded checks](papers/checked.txt). Both main results have Lean proofs. Each manuscript explains the scope of formal verification and the contributions of the author and AI systems. These preprints have not undergone independent human peer review.

[Cite the two papers](papers/CITATIONS.bib) · [CC BY 4.0 for the manuscripts](papers/LICENSE-DOCS.md) · [MIT for the code](papers/LICENSE)

## Earlier paper

**Counting decimal left-truncatable primes with zero digits allowed**

The remaining sections document the original finite bound and its verification programs in the repository root. The root [CITATION.cff](CITATION.cff) and DOI [10.83249/ysz6-nk09](https://doi.org/10.83249/ysz6-nk09) refer to this earlier paper. Its [v1.0.1 release](https://github.com/oathis/decimal-suffixes/releases/tag/v1.0.1) remains available.

[Read the paper](DecimalSuffixes-v1.0.1.pdf) · [LaTeX source](DecimalSuffixes-v1.0.1.tex) · [Korean guide](Guide-ko.md) · [Verification log](verification.txt) · [Releases](https://github.com/oathis/decimal-suffixes/releases)

**Manuscript v1.0.1 · 27 December 2026**

For every positive integer $n$, the number of $n$-digit decimal integers whose every nonempty suffix is prime satisfies

$$
P(n) \le 4 \left(\frac{45397}{10000}\right)^{n-1}.
$$

The proof allows zeros and uses two compiled finite checks in Lean 4. Separate C and Python implementations reproduce the numerical checks. [Build instructions](#rebuild-prerequisites) and [trust assumptions](#what-the-lean-proof-trusts) are below.

See [revision notes](CHANGES.md) for the literature attributions and the width-count identity. The [preprint on alphaXiv](https://www.alphaxiv.org/abs/2612.decimal-left-truncatable-primes-zero) and the [original release](https://github.com/oathis/decimal-suffixes/releases/tag/v1.0.0) document the publication history. The proof sources are unchanged. The fresh verification logs are in rebuild.txt and python-check.txt. The PowerShell log in verification.txt is retained from the first release.

## Statements

For positive integers $n$, $P(n)$ counts $10^{n-1}\le x<10^n$ with $x\bmod 10^j$ prime for every $1\le j\le n$. For example, the three values for 103 are 3, 3 and 103. The condition is checked at each width. The original integer has exactly $n$ digits. Lean uses natural numbers and also proves the empty case $P(0)=0$ in the initial computation.

1. **Theorem 1** in `Main.lean` is `LTP.decimal_bound`. It proves $P(n)\le4(45397/10000)^{n-1}$ with exact rationals. `LTP.sharp_at_one` gives $P(1)=4$. The coefficient is optimal for the stated normalization, with $n=1$ included. The exponential base need not be optimal.
2. **Proposition 2** in `Barrier.lean` is `Block.endpoint_barrier`. It proves $\Phi(Q,10^m)\ge6^m+1$ for every positive $m$ and every $Q$ coprime to 10. Here $\Phi(Q,U)$ is the maximum number of integers coprime to $Q$ among the consecutive integers $h+1,\ldots,h+U$, maximizing over $1\le h\le Q$. The proposition limits this specific worst-case endpoint test.
3. **Sieve walks** are bounded by `LTP.sieve_bracket`. For $k\ge20$, $45395F_k(x)\le10000F_{k+1}(x)\le45397F_k(x)$ for each state $0\le x<22309287$. The walks include composites. The left inequality gives no lower bound on prime counts.

The work does not settle infinitude or determine the true growth rate. The comparison with [Gómez-Pérez and Shparlinski](https://arxiv.org/abs/1609.05950v1) refers specifically to Theorem 3.2 in that public version. The comparison with Stephan's graph, the conventions for zero digits and the attribution of the sieve arguments are in Sections 2 and 5. The work makes no priority claim.

## Contributions and review

Jaesik Kim introduced the motivating example, chose to study zeros, set the research and verification goals, coordinated local setup and asked for comparisons with the literature. OpenAI ChatGPT and Codex, including AI agents, carried out the literature searches, developed the arguments and proofs, implemented the Lean, C and Python programs, ran the checks and wrote and revised the manuscript. The computational cross-checks use different algorithms. No external human peer review has been reported.

## Citation

For the result, cite the manuscript listed as the preferred work in [CITATION.cff](CITATION.cff).

> Kim, Jaesik. Counting decimal left-truncatable primes with zero digits allowed. Manuscript, version 1.0.1, 27 December 2026.

For the verification software, cite the package separately.

> Kim, Jaesik. DecimalSuffixes — Lean proofs and verification programs. Version 1.0.1. Accompanying software.

The manuscript date identifies this revision. For the distribution record, see the [GitHub releases](https://github.com/oathis/decimal-suffixes/releases). This is a research manuscript without journal peer review.

## Licenses

- **Manuscript and documentation** — [CC BY 4.0](LICENSE-DOCS.md), including the PDF, TeX, guides, citation metadata and verification reports.
- **Proofs and software** — [MIT](LICENSE), including the Lean files, C and Python code, PowerShell script and build configuration.

The licenses cover the rights the author can grant. Third-party dependencies retain their own terms.

## Rebuild prerequisites

The tested setup was 64-bit Windows, Lean **4.37.1** (commit `6be762c4573d467cf3159beda61a8e74cc269a36`), Mathlib **v4.37.1**, PowerShell 7.7.0, Python 3.11.14 and NumPy 2.3.5. No toolchain or binary is bundled. Use an existing matching Mathlib checkout with its compiled dependencies. The proof imports four Mathlib modules and their dependencies. For a new installation, configure Lean 4.37.1 and Lake. Start in the **parent of the extracted project folder** so Mathlib and the project are siblings. The setup commands can require network access.

```sh
git clone --branch v4.37.1 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib4-4.37.1
cd mathlib4-4.37.1
lake build Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Finset.Card Mathlib.Data.Finset.Range Mathlib.Algebra.BigOperators.Group.Finset.Basic
```

Change to the extracted source directory before using the commands below. The build consumes the local Mathlib files directly. It does not download packages. Allow several GB of free memory and avoid concurrent rebuilds on small systems.

### Windows PowerShell

The default expects `lean-4.37.1-windows` and `mathlib4-4.37.1` beside the extracted project directory. Either run `.\Verify.ps1` from the extracted project folder or provide explicit paths.

```powershell
.\Verify.ps1 -LeanHome 'C:\LeanLab\lean-4.37.1-windows' -MathlibHome 'C:\LeanLab\mathlib4-4.37.1'
```

The script builds in a fresh `.build-*` directory, compiles the two local Lean-generated C modules to accelerate native evaluation, rebuilds the two finite checks, prints theorem signatures and axioms, runs the independent C verifier and replays the 13 project modules via `leanchecker`. It stops on errors. Compare the last line with `verification.txt`. The C verifier also prints its own PASS before replay. The script keeps the fresh build directory, and restores the process environment when it exits.

### Alternate Python build driver

Python 3.10 or later, standard library only. Supply an installed Lean distribution root or use a matching `lean` on PATH. This driver uses a temporary directory. With `--lean-home`, the driver stops if the requested executable is missing. The command below includes `--replay` to match the PowerShell run. See `rebuild.txt` for its output.

```sh
python Rebuild.py --mathlib ../mathlib4-4.37.1 --lean-home ../lean-4.37.1-windows --replay
```

Both drivers were tested on Windows. The Python driver selects platform-specific shared library suffixes. Linux and macOS have not been tested. The build executes locally compiled code. Review the sources before use.

## Independent arithmetic checks

Each build driver runs the C check. Run the Python arithmetic check separately. The two verifiers share the mathematical recurrence but use different evaluation orders. No output from either program is supplied to Lean.

- **C11** uses a rolling window, a sieve of Eratosthenes for small suffixes and base-10000 integer limbs for exact powers. `Verify.ps1` and `Rebuild.py` both run it. A standalone build with a standard C compiler needs no Lean installation.
- **Python** evaluates the original place-value shifts in reverse order without computing the inverse of ten. It also checks the finite products for Proposition 2. The `--small` mode needs only Python and skips the full residue computation. Full mode needs NumPy and includes the small checks. See `python-check.txt`.

```sh
cc -std=c11 -O3 CompactCheck.c -o CompactCheck
./CompactCheck
python check_45397.py --small
python check_45397.py
```

| Quantity | Expected value |
|---|---:|
| Unit states | 9,123,840 |
| Five-place weight | 1,278 |
| Maximum in row 20 | 26,007,401,939,707 |
| Maximum in row 21 | 118,061,919,331,711 |
| Minimum of $10000F_{21}-45395F_{20}$ on units | 473,072,620,360 |
| Minimum of $45397F_{20}-10000F_{21}$ on units | 1,231,065,406,517 |

Both differences are zero on nonunits. C prints minimizing residues. Python independently verifies the minima. Both report $P(5)=417$. Lean checks the required inequalities, $P(0)$ through $P(4)$ and the weight sum. It does not certify the positions of extrema or a separate count of 417.

## What the Lean proof trusts

| Modules | Role |
|---|---|
| `Defs`, `Counting`, `Residue` | Decimal suffixes, the extension count and normalized states |
| `Checker`, `Sound` | Executable recurrence, all-state tests, induction for arbitrary lengths |
| `Reduction`, `Sharp` | Control of suffixes at most 23, five-place weighting and initial counts |
| `Finite` | Native computation of the residue certificate |
| `MathBridge`, `Main` | Mathlib `Nat.Prime`, `Finset.card`, the rational inequality and the sieve bounds |
| `Greedy`, `ProductBound`, `Barrier` | A shift preserving prior exclusions, bounds on prime products and the endpoint theorem |

Proposition 2, the equivalence with Mathlib's prime predicate and the induction lemma `LTP.F_bound_of_check` use only `propext`, `Classical.choice` and `Quot.sound`. Theorem 1 additionally depends on two compiler-backed facts via `native_decide` in `Sharp.lean` and `Finite.lean`. The compiler, generated code, native runtime and execution platform are trusted for these computations. Kernel replay does not remove these dependencies. The project contains no manual axioms, admitted goals or imported tables of computed answers. Exact reports appear in `verification.txt`. The new cumulative identity in Section 4, the asymptotic remarks, the conditional digit argument in Section 2, the analytic comparison in Section 5 and the literature comparisons are outside the Lean statements.

## Manuscript and integrity

The LaTeX source is self-contained apart from standard packages `geometry`, `amsmath`, `amssymb` and `xcolor`. We built the PDF with Tectonic. For a local TeX installation, compile the source twice with XeLaTeX to resolve equation numbers. The root SHA256SUMS covers the root files except itself and the checksum list for the companion papers. Run the checks inside papers separately to verify its contents. They detect changes to the supplied files. A local checksum by itself establishes neither authorship nor priority.
