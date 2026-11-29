# Lagarias–Odlyzko sharpness: the low-density attack fails above density 1/c₀

Lean 4 proof of the "almost no" half of the Lagarias–Odlyzko conjecture (J. ACM 32 (1985), §5(2)):
for every density `d > 1/c₀ ≈ 0.6463` there is `δ > 0` such that, for almost all weights
`a ∈ [1, ⌊2^{n/d}⌋]ⁿ`, no 0/1 vector `e` with `∑ eᵢ ≥ (1/2 − δ)n` makes `(e, 0)` a shortest nonzero
vector of the Lagarias–Odlyzko lattice `L(a, ∑ eᵢaᵢ)`.

Paper: A. Ahmed, *The planted vector is almost never shortest above the critical density: the
"almost no" half of the Lagarias–Odlyzko sharpness conjecture*, Cryptology ePrint Archive,
Paper 2026/3090, https://eprint.iacr.org/2026/3090.

- `LagariasOdlyzko/Challenge.lean`: the definitions and the statement (with `sorry`), copied from
  `FormalConjectures/Paper/LagariasOdlyzko.lean` in google-deepmind/formal-conjectures.
- `LagariasOdlyzko/Solution.lean`: the proof. Main steps: `PaperResults.theoremA` (exponentially many
  short relations), `PaperResults.latticeLLT` (discrete local limit theorem), `PaperResults.lemma0`
  (c₀ equals Lagarias–Odlyzko's limit (5.2), printed there without the factor 1/n).
- `comparator.json`: the theorem checked by Comparator.

Lean `v4.35.0-rc4`, Mathlib `f0469b25`. Build with `lake exe cache get && lake build`.
`#print axioms LagariasOdlyzko.almost_no_above_critical_density` gives `propext`, `Classical.choice`,
`Quot.sound`.

Licence: Apache 2.0.
