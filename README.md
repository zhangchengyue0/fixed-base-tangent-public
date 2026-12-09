# Fixed-base approximation to $2/\pi$

**Chengyue Zhang**

For every fixed integer $b\ge 2$ and every real $\varepsilon>0$, all sufficiently large $n$ satisfy

$$
\left\|b^n\frac{2}{\pi}\right\|>b^{-\varepsilon n},
$$

where $\|x\|$ is distance to the nearest integer. In particular $v_b(2/\pi)=0$ and $|\tan(b^n)|/b^n\to0$.

| Material | Location |
|---|---|
| Manuscript | [English PDF](paper/fixed-base-en.pdf) · [中文 PDF](paper/fixed-base-zh.pdf) |
| Source | [English TeX](paper/fixed-base-en.tex) · [中文 TeX](paper/fixed-base-zh.tex) |
| Lean theorem | [FixedBase/Final.lean](lean-proof/FixedBase/Final.lean) |
| Reproduction and statement mapping | [Lean README](lean-proof/README.md) · [Audit entry](lean-proof/FixedBase/Audit.lean) |
| Prior baseline evidence | [Recorded axiom and replay summary](verification/baseline-axioms.txt) |

## Relation to previous work

The proof uses the separated-weight interpolation and determinant estimates from [OpenAI's proof of the ordinary irrationality exponent of π](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026) and the formalized geometric input in [Chudnovsky, arXiv:2610.28079v1](https://arxiv.org/abs/2610.28079v1). The additional arithmetic step uses the common power of the base in approximating **numerators** of π. [Yu, arXiv:2612.06532](https://arxiv.org/abs/2612.06532) proves a related result for power **denominators** of π. Reciprocation exchanges those restrictions.

Yu's [*Ridout's theorem for π*, Theorem 1.1](https://arxiv.org/html/2612.11441v1) also covers numerator prime factors and unreduced fractions, and implies the main bound here. Apply it with numerator $2b^n$, with denominator the integer nearest $2b^n/\pi$, and with the prime divisors of $b$ on the numerator side. The manuscripts explain the reduction. This repository presents an independent proof and formalization of the fixed-base result.

## Version record

- Original snapshot (GitHub push timestamp): **2026-11-30 07:52:22 UTC**.
- Original Git revision: `a1f576fa9e853db1676d0642f5fabb47f0be56f9`.

## Reproduce the Lean verification

Install Git, Python 3.9+, the pinned Lean 4.34.1 toolchain (including Lake and leanchecker), and ensure that the mathlib cache and pinned arXiv source archive are reachable.

```sh
cd lean-proof
lake exe cache get
python scripts/verify.py --jobs 3 --replay
```

The plain Lake target does not certify the external geometry or the final theorem by itself. Run the verification script to check those and their transitive axioms.

The vendored upstream modules carry their [upstream license](lean-proof/OAI/LICENSE). No license for the other files is asserted here.
