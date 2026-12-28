# Decimal prime suffixes and convolution powers

**English** · [한국어](README.ko.md) · **Jaesik Kim** · [ORCID 0009-0008-3220-5541](https://orcid.org/0009-0008-3220-5541)

## Research papers

| Preprint | Main result | Files | Lean 4 |
| --- | --- | --- | --- |
| **A** · [Subexponential growth for decimal prime suffixes with zeros allowed](https://www.alphaxiv.org/abs/2612.decimal-prime-suffixes-subexponential-growth) | $\log(1+P(n))=o(n)$ | [PDF](papers/DecimalSuffixes-Entropy-RC2.pdf) · [TeX](papers/DecimalSuffixes-Entropy-RC2.tex) · [DOI](https://doi.org/10.83249/ky4s-2n45) | [SuffixTheorem](papers/checks/SuffixTheorem.lean#L21-L25) |
| **B** · [Lower dimension of convolution powers of invariant measures on the circle](https://www.alphaxiv.org/abs/2612.convolution-powers-invariant-measures-circle) | Lower Hausdorff dimension tends to 1 without assuming weak mixing | [PDF](papers/ConvolutionPowers-RC2.pdf) · [TeX](papers/ConvolutionPowers-RC2.tex) · [DOI](https://doi.org/10.83249/9f3m-eq47) | [CircleTheorem](papers/checks/CircleTheorem.lean#L23-L59) |
| **Earlier paper** · [Counting decimal left-truncatable primes with zero digits allowed](https://www.alphaxiv.org/abs/2612.decimal-left-truncatable-primes-zero) | $P(n)\le 4(4.5397)^{n-1}$ for $n\ge 1$ | [PDF](DecimalSuffixes-v1.0.1.pdf) · [TeX](DecimalSuffixes-v1.0.1.tex) · [DOI](https://doi.org/10.83249/ysz6-nk09) | [Main](Main.lean#L8-L12) |

[RC2 release for A and B](https://github.com/oathis/decimal-suffixes/releases/tag/suffixes-convolution-rc2) · [RC1 archive](https://github.com/oathis/decimal-suffixes/releases/tag/suffixes-convolution-rc1) · [Earlier release v1.0.1](https://github.com/oathis/decimal-suffixes/releases/tag/v1.0.1) · [Verification](#formal-verification) · [Citation](#citation)

## How the papers connect

**From a finite bound to subexponential growth.** How many $n$-digit integers have a prime at every suffix length? Write $P(n)$ for this count, including the full number in the test. For example, 103 qualifies because 3, 03 and 103 have values 3, 3 and 103. The earlier paper gives an explicit bound for every $n\ge 1$. Paper A proves that for every $\varepsilon>0$ there is a constant $C_\varepsilon$ with $P(n)\le C_\varepsilon(1+\varepsilon)^n$. Whether infinitely many such integers exist remains open here.

Paper A also studies finite sieves. Start with any set of primes coprime to 10 whose reciprocals have divergent sum. Exhaust the set by nested nonempty finite subsets. The corresponding sieve graphs have spectral radii strictly greater than 1 at every finite stage, yet the radii form a nonincreasing sequence converging to 1.

**From digit blocks to the circle.** Both papers A and B estimate how much probability can concentrate in a small interval when independent blocks of digits are added. In A, this estimate helps rule out exponential growth. In B, adding independent points modulo 1 gives convolution powers of a measure on the circle.

Let $\mu$ be an ergodic invariant probability measure for $x\mapsto ax\bmod 1$, where $a\ge 2$ is an integer. If $\mu$ has positive Kolmogorov–Sinai entropy, the lower Hausdorff dimension of its convolution powers tends to 1. This gives an affirmative answer to [Question 2 of Lindenstrauss, Meiri and Peres (1999), Section 10, p. 900](https://arxiv.org/pdf/math/9905213#page=30).

## Formal verification

- **A** · [`SuffixTheorem.explicit_main`](papers/checks/SuffixTheorem.lean#L21-L25) states the count limit using Mathlib's prime predicate. [`SuffixTheorem.graphs`](papers/checks/SuffixTheorem.lean#L44-L55) gives the spectral radius result.
- **B** · [`CircleTheorem.explicit_main`](papers/checks/CircleTheorem.lean#L23-L59) states the dimension limit on the quotient circle. Its Lean proof uses the independent digit block argument. The alternative proof via joinings and the extensions in Section 4 are outside this formalization.
- **Earlier paper** · [`LTP.decimal_bound`](Main.lean#L8-L12) uses two compiled finite checks via `native_decide`. The [detailed instructions](#earlier-paper) explain the trust assumptions and the independent C and Python checks.

To reproduce **A and B**, follow the [setup instructions](papers/README.md#reproduce-offline) for Lean and Mathlib 4.37.1. Run `python -I -B verify.py` inside a clean `papers/` directory. The [verifier](papers/verify.py) checks the file list and hashes, rebuilds the proofs and compares the [recorded axiom reports](papers/checked.txt). The selected reports use only `propext`, `Classical.choice` and `Quot.sound` or no axioms.

## Repository layout

- [`papers/`](papers/) contains both RC2 manuscripts, their [proof modules](papers/checks/), [proof guide](papers/README.md) and verification materials.
- The root contains the earlier manuscript, Lean sources, [C](CompactCheck.c) and [Python](check_45397.py) checks, and [Python](Rebuild.py) and [PowerShell](Verify.ps1) build scripts.
- [README.ko.md](README.ko.md) covers all three papers in Korean. [Guide-ko.md](Guide-ko.md) explains the earlier paper only.

The [root checksum list](SHA256SUMS) covers every other file in the root. It also includes the hash of [`papers/SHA256SUMS`](papers/SHA256SUMS). Verify each list from its own directory. Use the list from the same revision as the files. The [metadata update after RC1](https://github.com/oathis/decimal-suffixes/commit/70efc9716d52fe0ec9a3a21666c71477ba25bcec) changed just two files in `papers/`. It added publication metadata to [CITATIONS.bib](papers/CITATIONS.bib) and updated the corresponding checksum.

## Citation

For a mathematical result, cite the individual preprint using its DOI in the table above. [BibTeX for A and B](papers/CITATIONS.bib) covers the two companion preprints of 28 December 2026.

<details>
<summary>BibTeX for the earlier paper (v1.0.1, 27 December 2026)</summary>

```bibtex
@misc{Kim2026DecimalExplicitBound,
  author = {Kim, Jaesik},
  title = {{Counting decimal left-truncatable primes with zero digits allowed}},
  year = {2026},
  publisher = {alphaXiv},
  note = {Preprint, v1.0.1, 27 December 2026},
  doi = {10.83249/ysz6-nk09},
  url = {https://www.alphaxiv.org/abs/2612.decimal-left-truncatable-primes-zero}
}
```

</details>

For the verification software, use [CITATION.cff](CITATION.cff) and specify the release or commit used. The citation instructions in the earlier Korean guide refer to [the v1.0.1 citation file](https://github.com/oathis/decimal-suffixes/blob/v1.0.1/CITATION.cff).

## Authorship and AI contributions

Jaesik Kim posed the question about zero digits, set the research and verification goals and coordinated reviews. OpenAI ChatGPT and Codex, including AI agents, searched the literature, developed the mathematical arguments, wrote the manuscripts and Lean proofs, and implemented and ran the checks. A Google Gemini review supplied by Kim identified the connection to the 1999 question. Each manuscript describes the contributions in detail.

These are preprints. No independent human peer review has been reported. The correspondence between the formal statements and the mathematical questions merits independent review.

## Licenses

Text and documentation are available under CC BY 4.0 ([A and B](papers/LICENSE-DOCS.md) · [earlier paper](LICENSE-DOCS.md)). Proofs and software use the MIT license ([A and B](papers/LICENSE) · [earlier paper](LICENSE)). These licenses cover the rights the author can grant. Third-party dependencies retain their own terms.

## Earlier paper

[Manuscript v1.0.1](DecimalSuffixes-v1.0.1.pdf) · [Korean guide](Guide-ko.md) · [Build log](rebuild.txt) · [Python checks](python-check.txt) · [PowerShell log](verification.txt)

<details>
<summary>Statements, build instructions, numerical checks and trust assumptions for v1.0.1</summary>

**Manuscript v1.0.1 · 27 December 2026**

For every positive integer $n$, the number of $n$-digit decimal integers whose every nonempty suffix is prime satisfies

$$
P(n) \le 4 \left(\frac{45397}{10000}\right)^{n-1}.
$$

The proof allows zeros and uses two compiled finite checks in Lean 4. Separate C and Python implementations reproduce the numerical checks. [Build instructions](#rebuild-prerequisites) and [trust assumptions](#what-the-lean-proof-trusts) are below.

See [revision notes](CHANGES.md) for the literature attributions and the width-count identity. The [preprint on alphaXiv](https://www.alphaxiv.org/abs/2612.decimal-left-truncatable-primes-zero) and the [original release](https://github.com/oathis/decimal-suffixes/releases/tag/v1.0.0) document the publication history. The proof sources are unchanged. The verification logs for this revision are in [rebuild.txt](rebuild.txt) and [python-check.txt](python-check.txt). The PowerShell log in verification.txt is retained from the first release.

### Statements

For positive integers $n$, $P(n)$ counts $10^{n-1}\le x<10^n$ with $x\bmod 10^j$ prime for every $1\le j\le n$. For example, the three values for 103 are 3, 3 and 103. The condition is checked at each width. The original integer has exactly $n$ digits. Lean uses natural numbers and also proves the empty case $P(0)=0$ in the initial computation.

1. **Theorem 1** in `Main.lean` is `LTP.decimal_bound`. It proves $P(n)\le4(45397/10000)^{n-1}$ with exact rationals. `LTP.sharp_at_one` gives $P(1)=4$. The coefficient is optimal for the stated normalization, with $n=1$ included. The exponential base need not be optimal.
2. **Proposition 2** in `Barrier.lean` is `Block.endpoint_barrier`. It proves $\Phi(Q,10^m)\ge6^m+1$ for every positive $m$ and every $Q$ coprime to 10. Here $\Phi(Q,U)$ is the maximum number of integers coprime to $Q$ among the consecutive integers $h+1,\ldots,h+U$, maximizing over $1\le h\le Q$. The proposition limits this specific worst-case endpoint test.
3. **Sieve walks** are bounded by `LTP.sieve_bracket`. For $k\ge20$, $45395F_k(x)\le10000F_{k+1}(x)\le45397F_k(x)$ for each state $0\le x<22309287$. The walks include composites. The left inequality gives no lower bound on prime counts.

The work does not settle infinitude or determine the true growth rate. The comparison with [Gómez-Pérez and Shparlinski](https://arxiv.org/abs/1609.05950v1) refers specifically to Theorem 3.2 in that public version. The comparison with Stephan's graph, the conventions for zero digits and the attribution of the sieve arguments are in Sections 2 and 5.

### Contributions and review

Jaesik Kim introduced the motivating example, chose to study zeros, set the research and verification goals, coordinated local setup and asked for comparisons with the literature. OpenAI ChatGPT and Codex, including AI agents, carried out the literature searches, developed the arguments and proofs, implemented the Lean, C and Python programs, ran the checks and wrote and revised the manuscript. The computational cross-checks use different algorithms. No external human peer review has been reported.

### Rebuild prerequisites

The tested setup was 64-bit Windows, Lean **4.37.1** (commit `6be762c4573d467cf3159beda61a8e74cc269a36`), Mathlib **v4.37.1**, PowerShell 7.7.0, Python 3.11.14 and NumPy 2.3.5. No toolchain or binary is bundled. Use an existing matching Mathlib checkout with its compiled dependencies. The proof imports four Mathlib modules and their dependencies. For a new installation, configure Lean 4.37.1 and Lake. Start in the **parent of the extracted project folder** so Mathlib and the project are siblings. The setup commands can require network access.

```sh
git clone --branch v4.37.1 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib4-4.37.1
cd mathlib4-4.37.1
lake build Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Finset.Card Mathlib.Data.Finset.Range Mathlib.Algebra.BigOperators.Group.Finset.Basic
```

Change to the extracted source directory before using the commands below. The build consumes the local Mathlib files directly. It does not download packages. Allow several GB of free memory and avoid concurrent rebuilds on small systems.

#### Windows PowerShell

The default expects `lean-4.37.1-windows` and `mathlib4-4.37.1` beside the extracted project directory. Either run `.\Verify.ps1` from the extracted project folder or provide explicit paths.

```powershell
.\Verify.ps1 -LeanHome 'C:\LeanLab\lean-4.37.1-windows' -MathlibHome 'C:\LeanLab\mathlib4-4.37.1'
```

The script builds in a fresh `.build-*` directory, compiles the two local Lean-generated C modules to accelerate native evaluation, rebuilds the two finite checks, prints theorem signatures and axioms, runs the independent C verifier and replays the 13 project modules via `leanchecker`. It stops on errors. Compare the last line with `verification.txt`. The C verifier also prints its own PASS before replay. The script keeps the fresh build directory, and restores the process environment when it exits.

#### Alternate Python build driver

Python 3.10 or later, standard library only. Supply an installed Lean distribution root or use a matching `lean` on PATH. This driver uses a temporary directory. With `--lean-home`, the driver stops if the requested executable is missing. The command below includes `--replay` to match the PowerShell run. See `rebuild.txt` for its output.

```sh
python Rebuild.py --mathlib ../mathlib4-4.37.1 --lean-home ../lean-4.37.1-windows --replay
```

Both drivers were tested on Windows. The Python driver selects platform-specific shared library suffixes. Linux and macOS have not been tested. The build executes locally compiled code. Review the sources before use.

### Independent arithmetic checks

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

### What the Lean proof trusts

| Modules | Role |
|---|---|
| `Defs`, `Counting`, `Residue` | Decimal suffixes, the extension count and normalized states |
| `Checker`, `Sound` | Executable recurrence, all-state tests, induction for arbitrary lengths |
| `Reduction`, `Sharp` | Control of suffixes at most 23, five-place weighting and initial counts |
| `Finite` | Native computation of the residue certificate |
| `MathBridge`, `Main` | Mathlib `Nat.Prime`, `Finset.card`, the rational inequality and the sieve bounds |
| `Greedy`, `ProductBound`, `Barrier` | A shift preserving prior exclusions, bounds on prime products and the endpoint theorem |

Proposition 2, the equivalence with Mathlib's prime predicate and the induction lemma `LTP.F_bound_of_check` use only `propext`, `Classical.choice` and `Quot.sound`. Theorem 1 additionally depends on two compiler-backed facts via `native_decide` in `Sharp.lean` and `Finite.lean`. The compiler, generated code, native runtime and execution platform are trusted for these computations. Kernel replay does not remove these dependencies. The project contains no manual axioms, admitted goals or imported tables of computed answers. Exact reports appear in `verification.txt`. The new cumulative identity in Section 4, the asymptotic remarks, the conditional digit argument in Section 2, the analytic comparison in Section 5 and the literature comparisons are outside the Lean statements.

### Manuscript and integrity

The LaTeX source is self-contained apart from standard packages `geometry`, `amsmath`, `amssymb` and `xcolor`. We built the PDF with Tectonic. For a local TeX installation, compile the source twice with XeLaTeX to resolve equation numbers. Local checksums alone establish neither authorship nor priority.

</details>
