/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license.
Authors: Attia Ahmed
-/
module

public import Mathlib

/-!
# Sharpness of the Lagarias–Odlyzko low-density attack

Lagarias and Odlyzko (J. ACM 32, 1985) attack a subset-sum instance by finding a shortest vector of
a lattice that contains the planted solution `(e, 0)`. They conjectured (§5(2)) that the attack
fails for almost all instances above the critical density `1/c₀ ≈ 0.6463`.

## Main results

* `theoremA`: for every density `d > 1/c₀`, for almost all weights `a ∈ [1, B]ⁿ`, every 0/1
  vector `e` of weight `≥ (1/2 − δ)n` has exponentially many lattice relations shorter than
  `(e, 0)`.
* `latticeLLT`: the discrete local limit theorem used for the second-moment count.
* `lemma0`: `lim (1/n) log₂ #{x ∈ ℤⁿ : ‖x‖² ≤ ωn} = c(ω)`, so `loC0` is the constant `c₀` of
  Lagarias–Odlyzko (5.2) (printed there without the factor `1/n`).
* `LagariasOdlyzko.lagariasOdlyzko_sharpness_fc`: the statement
  `LagariasOdlyzko.almost_no_above_critical_density` of formal-conjectures, proved from `theoremA`.
* Supporting results: log-sum and Pinsker inequalities, sinc and Dirichlet-kernel bounds,
  the theta-function saddle point, the maximum-fiber tail reduction
  (`tail_of_momentBound`, `fiberTailD_of_tail`), and lattice lemmas for the
  Coster–Joux–LaMacchia–Odlyzko–Schnorr–Stern lattice.

No `sorry`, no `axiom`, no `native_decide`.
-/

@[expose] public section

/-! ## The Challenge definitions (stated first, as in the Challenge) -/

namespace LagariasOdlyzko

/-- The basis of the Lagarias–Odlyzko lattice [LO85, (2.4)]: `b_i = (u_i, -a_i)` for `i ≤ n`
(`u_i` the `i`-th unit vector) and `b_{n+1} = (0, M)`, as vectors in `ℤⁿ × ℤ`. -/
def basis {n : ℕ} (a : Fin n → ℤ) (M : ℤ) : Fin n ⊕ Unit → (Fin n → ℤ) × ℤ
  | .inl i => (Pi.single i 1, -a i)
  | .inr _ => (0, M)

/-- The Lagarias–Odlyzko lattice `L(a, M) ⊆ ℤⁿ × ℤ` spanned by `basis a M` [LO85, (2.4)]. -/
def lattice {n : ℕ} (a : Fin n → ℤ) (M : ℤ) : Submodule ℤ ((Fin n → ℤ) × ℤ) :=
  Submodule.span ℤ (Set.range (basis a M))

/-- The subset-sum target `M(a, e) = ∑ eᵢ aᵢ` of the planted solution `e` [LO85, (3.2)]. -/
def target {n : ℕ} (a e : Fin n → ℤ) : ℤ := ∑ i, e i * a i

/-- The squared Euclidean norm on `ℤⁿ × ℤ`. -/
def sqNorm {n : ℕ} (v : (Fin n → ℤ) × ℤ) : ℤ := (∑ i, v.1 i ^ 2) + v.2 ^ 2

/-- The planted vector `(e, 0) ∈ L(a, M(a, e))` [LO85, (3.4)] is *a* shortest nonzero vector of
the lattice: no nonzero lattice vector is strictly shorter. Ties are allowed, so this is the
weakest reading of "`e` is the nonzero vector of shortest Euclidean norm in `L`" [LO85, Thm 3.3],
and "almost no `a` satisfy it" is the strongest reading of the "almost no" half of [LO85, §5(2)].
In particular it is implied by "`±(e, 0)` are the only shortest nonzero vectors". -/
def PlantedIsShortest {n : ℕ} (a e : Fin n → ℤ) : Prop :=
  ∀ w ∈ lattice a (target a e), w ≠ 0 → sqNorm ((e, 0) : (Fin n → ℤ) × ℤ) ≤ sqNorm w

/-- The Jacobi theta function `θ(s) = ∑_{k ∈ ℤ} e^{-s k²}` (for `s > 0`). -/
noncomputable def theta (s : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-s * (k : ℝ) ^ 2)

/-- The constant `c₀ = inf_{s > 0} (log₂ θ(s) + s · (1/2) / ln 2) = 1.5472433…`.
By the saddle-point (Chernoff) bound and its converse, this infimum is
`lim_{n → ∞} (1/n) log₂ #{x ∈ ℤⁿ : ‖x‖² ≤ n/2}`, which is how [LO85, (5.2)] defines `c₀`
(printed there without the factor `1/n`)
(this equality is proved in Lean as `PaperResults.lemma0` in the repository linked below); LO's
Thm 3.2 evaluates the same expression at `s = x₀ = 0.997994` to get `c₀ ≤ 1.54725`.
The conjectured critical density is `β₀ = 1/c₀ = 0.6463107…`. -/
noncomputable def c₀ : ℝ :=
  ⨅ s : Set.Ioi (0 : ℝ), (Real.logb 2 (theta s) + s * (1 / 2) / Real.log 2)

/-- The sample space of LO's weights `a ∈ [1, B]ⁿ` [LO85, (3.3)]. -/
noncomputable def sampleBox (n B : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) B

end LagariasOdlyzko


open Finset

namespace PaperResults

section LemmaS

open Real

/-- `cos x ≤ 1 - x²/2 + x⁴/24` for `x > 0` (strict). -/
theorem cos_lt_quartic {x : ℝ} (hx : 0 < x) : cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hderiv (t : ℝ) : deriv f t = sin t - (t - t ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv]
    linarith [sin_gt_sub_cube (show 0 < t from ht)]
  have h0 : f 0 < f x := hmono (by simp) hx.le hx
  simp only [f] at h0
  simp at h0
  linarith

theorem cos_le_quartic (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have := cos_lt_quartic (neg_pos.2 h)
    rw [cos_neg] at this
    nlinarith
  · simp
  · exact (cos_lt_quartic h).le

/-- `sin x ≤ x - x³/6 + x⁵/120` for `x ≥ 0`. -/
theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  let f (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have hderiv (t : ℝ) : deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv]
    linarith [cos_lt_quartic (show 0 < t from ht)]
  have h0 : f 0 < f x := hmono (by simp) hx.le hx
  simp only [f] at h0
  simp at h0
  linarith

/-- `exp (-t) < 1 - t + t²/2` for `t > 0`. -/
theorem exp_neg_lt_quadratic {t : ℝ} (ht : 0 < t) : exp (-t) < 1 - t + t ^ 2 / 2 := by
  let f (u : ℝ) : ℝ := 1 - u + u ^ 2 / 2 - exp (-u)
  have hderiv (u : ℝ) : deriv f u = -1 + u + exp (-u) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro u hu
    rw [interior_Ici] at hu
    rw [hderiv]
    have hu' : (0 : ℝ) < u := hu
    linarith [add_one_lt_exp (show -u ≠ 0 by linarith)]
  have h0 : f 0 < f t := hmono (by simp) ht.le ht
  simp only [f] at h0
  simp at h0
  linarith

/-- `1 - t + t²/2 - t³/6 ≤ exp (-t)` for `t ≥ 0`. -/
theorem cubic_le_exp_neg {t : ℝ} (ht : 0 ≤ t) : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ exp (-t) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let f (u : ℝ) : ℝ := exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
  have hderiv (u : ℝ) : deriv f u = 1 - u + u ^ 2 / 2 - exp (-u) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro u hu
    rw [interior_Ici] at hu
    rw [hderiv]
    linarith [exp_neg_lt_quadratic (show (0 : ℝ) < u from hu)]
  have h0 : f 0 < f t := hmono (by simp) ht.le ht
  simp only [f] at h0
  simp at h0
  linarith

/-- `log (1 - s) ≥ -s - s²` for `0 ≤ s ≤ 1/3`. -/
theorem neg_sub_sq_le_log_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 3) :
    -s - s ^ 2 ≤ log (1 - s) := by
  have h := abs_log_sub_add_sum_range_le (x := s) (by rw [abs_of_nonneg hs0]; linarith) 2
  rw [abs_of_nonneg hs0] at h
  simp [Finset.sum_range_succ] at h
  have h1 := (abs_le.mp h).1
  have hden : 0 < 1 - s := by linarith
  have key : s ^ (2 + 1) / (1 - s) ≤ s ^ 2 / 2 := by
    rw [div_le_iff₀ hden]
    have : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith
  norm_num at key h1 ⊢
  nlinarith

/-- The characteristic function of `u - 1/2`, `u` uniform on `(0,1]`:
`χ τ = sin(τ/2)/(τ/2)`, `χ 0 = 1` (note 20, §3). -/
noncomputable def chi (τ : ℝ) : ℝ := sinc (τ / 2)

theorem chi_eq {τ : ℝ} (hτ : τ ≠ 0) : chi τ = sin (τ / 2) / (τ / 2) :=
  sinc_of_ne_zero (by positivity)

theorem chi_neg (τ : ℝ) : chi (-τ) = chi τ := by
  simp [chi, neg_div, sinc_neg]

/-- Note 20, Lemma S (S3): `|χ τ| ≤ 1`, and `|χ τ| ≤ 2/|τ|` for `τ ≠ 0` (the note's
`min(1, 2/|τ|)`; at `τ = 0` Lean's `2/0 = 0`, so the second bound needs `τ ≠ 0`). -/
theorem abs_chi_le (τ : ℝ) : |chi τ| ≤ 1 ∧ (τ ≠ 0 → |chi τ| ≤ 2 / |τ|) := by
  refine ⟨abs_sinc_le_one _, fun hτ => ?_⟩
  rw [chi_eq hτ, abs_div, abs_div]
  have hpos : 0 < |τ| := abs_pos.mpr hτ
  rw [div_le_div_iff₀ (by positivity) hpos]
  have := abs_sin_le_one (τ / 2)
  rw [abs_two]
  have h2 : |τ| / 2 = |τ / 2| := by rw [abs_div, abs_two]
  nlinarith [abs_nonneg (sin (τ / 2))]

/-- Positive-argument form of S1: for `0 < x ≤ π`, `0 ≤ sin x / x ≤ exp (-x²/6)`. -/
theorem sin_div_le_exp {x : ℝ} (hx : 0 < x) (hxπ : x ≤ π) :
    0 ≤ sin x / x ∧ sin x / x ≤ exp (-(x ^ 2 / 6)) := by
  refine ⟨div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.le hxπ) hx.le, ?_⟩
  rcases le_or_gt x 2.68 with hx0 | hx0
  · -- polynomial case
    have h1 : sin x / x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
      rw [div_le_iff₀ hx]
      have := sin_le_quintic hx.le
      nlinarith
    have h2 := cubic_le_exp_neg (t := x ^ 2 / 6) (by positivity)
    have hx2 : x ^ 2 ≤ 7.2 := by nlinarith
    have h3 : 1 - x ^ 2 / 6 + x ^ 4 / 120 ≤
        1 - x ^ 2 / 6 + (x ^ 2 / 6) ^ 2 / 2 - (x ^ 2 / 6) ^ 3 / 6 := by
      have h4 : 0 ≤ x ^ 4 := by positivity
      nlinarith [mul_nonneg h4 (sub_nonneg.2 hx2)]
    linarith
  · -- near π
    have hpi := pi_lt_d4
    have hsin : sin x ≤ π - x := by
      rw [← sin_pi_sub]; exact sin_le (by linarith)
    have h1 : sin x / x ≤ 0.1723 := by
      rw [div_le_iff₀ hx]; nlinarith
    have hexp : exp (-(π ^ 2 / 6)) ≤ exp (-(x ^ 2 / 6)) := by
      apply exp_le_exp.2; nlinarith
    have hsplit : exp (-(π ^ 2 / 6)) = exp (-(π ^ 2 / 12)) ^ 2 := by
      rw [← exp_nat_mul]; ring_nf
    set u := π ^ 2 / 12 with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 0.8225 := by
      have := pi_pos; rw [hu]; nlinarith
    have hc := cubic_le_exp_neg hu0
    have hcub : (0.42 : ℝ) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 := by
      have hA : 0 ≤ 0.8225 - u := by linarith
      have hB : 0 ≤ 1 - (u + 0.8225) / 2 + (u ^ 2 + u * 0.8225 + 0.8225 ^ 2) / 6 := by
        nlinarith
      nlinarith [mul_nonneg hA hB]
    have h42 : (0.42 : ℝ) ≤ exp (-u) := le_trans hcub hc
    have : (0.1723 : ℝ) ≤ exp (-u) ^ 2 := by nlinarith
    have : exp (-(π ^ 2 / 6)) = exp (-u) ^ 2 := by rw [hsplit, hu]
    linarith

/-- Note 20, Lemma S (S1): `0 ≤ χ τ ≤ exp (-τ²/24)` for `|τ| ≤ 2π`. -/
theorem chi_le_exp {τ : ℝ} (hτ : |τ| ≤ 2 * π) : 0 ≤ chi τ ∧ chi τ ≤ exp (-(τ ^ 2 / 24)) := by
  wlog h0 : 0 ≤ τ generalizing τ
  · have := this (τ := -τ) (by rwa [abs_neg]) (by linarith)
    rwa [chi_neg, neg_sq] at this
  rcases h0.eq_or_lt with rfl | hpos
  · simp [chi]
  rw [abs_of_nonneg h0] at hτ
  rw [chi_eq hpos.ne']
  have := sin_div_le_exp (x := τ / 2) (by positivity) (by linarith)
  have e : (τ / 2) ^ 2 / 6 = τ ^ 2 / 24 := by ring
  rw [e] at this
  exact this

/-- Note 20, Lemma S (S2): for `|τ| ≤ 2`, `χ τ > 0` and `|log χ τ + τ²/24| ≤ τ⁴/576`. -/
theorem chi_log_bound {τ : ℝ} (hτ : |τ| ≤ 2) :
    0 < chi τ ∧ |log (chi τ) + τ ^ 2 / 24| ≤ τ ^ 4 / 576 := by
  wlog h0 : 0 ≤ τ generalizing τ
  · have := this (τ := -τ) (by rwa [abs_neg]) (by linarith)
    rwa [chi_neg, neg_sq, show (-τ) ^ 4 = τ ^ 4 by ring] at this
  rcases h0.eq_or_lt with rfl | hpos
  · simp [chi]
  rw [abs_of_nonneg h0] at hτ
  rw [chi_eq hpos.ne']
  set x := τ / 2 with hxdef
  have hx : 0 < x := by positivity
  have hx1 : x ≤ 1 := by linarith
  set s := x ^ 2 / 6 with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 / 6 := by rw [hs]; nlinarith
  have hlow : 1 - s ≤ sin x / x := by
    rw [le_div_iff₀ hx]; have := sin_ge_sub_cube hx.le; rw [hs]; nlinarith
  have hup : sin x / x ≤ 1 - s + x ^ 4 / 120 := by
    rw [div_le_iff₀ hx]; have := sin_le_quintic hx.le; rw [hs]; nlinarith
  have hpos' : 0 < sin x / x := by linarith
  refine ⟨hpos', ?_⟩
  have hτs : τ ^ 2 / 24 = s := by rw [hs, hxdef]; ring
  have hτ4 : τ ^ 4 / 576 = s ^ 2 := by rw [hs, hxdef]; ring
  rw [hτs, hτ4, abs_le]
  constructor
  · have h1 : log (1 - s) ≤ log (sin x / x) := log_le_log (by linarith) hlow
    have h2 := neg_sub_sq_le_log_one_sub hs0 (by linarith)
    linarith
  · have h1 := log_le_sub_one_of_pos hpos'
    have hx4 : x ^ 4 / 120 ≤ s ^ 2 := by rw [hs]; nlinarith [pow_nonneg hx.le 4]
    linarith

end LemmaS

/-! ## Note 20 leaves (merge: paste this section after `end LemmaS`) -/

section BoxLeaves

open Real

/-- Note 20, §3 (definition of χ): `∫_{-1/2}^{1/2} e^{iτv} dv = χ(τ)`, including `τ = 0`. -/
theorem chi_integral (τ : ℝ) :
    ∫ v in (-1/2 : ℝ)..(1/2), Complex.exp (Complex.I * τ * v) = (chi τ : ℂ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [chi]; norm_num
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  have hc : Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hτ'
  rw [integral_exp_mul_complex hc, chi, sinc_of_ne_zero (by positivity)]
  push_cast
  rw [Complex.sin]
  have e1 : Complex.I * τ * (1/2) = τ / 2 * Complex.I := by ring
  have e2 : Complex.I * τ * (-1/2) = -(τ / 2) * Complex.I := by ring
  rw [e1, e2]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Note 20, Lemma G (G1), proof G.1: `γ² = 2π` with `γ = ∫ e^{-x²/2}`. -/
theorem gauss_sq : (∫ x : ℝ, exp (-x ^ 2 / 2)) ^ 2 = 2 * π := by
  have : (fun x : ℝ => exp (-x ^ 2 / 2)) = fun x => exp (-(1/2) * x ^ 2) := by
    funext x; ring_nf
  rw [this, integral_gaussian, sq_sqrt (by positivity)]
  ring

/-- Note 20, Lemma G (G3), proof G.3: `∫ e^{-iξx} e^{-ε²ξ²/2} dξ = (γ/ε) e^{-x²/(2ε²)}`, `γ = √(2π)`. -/
theorem gauss_fourier {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ ξ : ℝ, Complex.exp (-(Complex.I * ξ * x)) * Complex.exp (-(ε ^ 2 / 2) * ξ ^ 2) =
      ((sqrt (2 * π) / ε * exp (-x ^ 2 / (2 * ε ^ 2)) : ℝ) : ℂ) := by
  have hb : 0 < ((ε ^ 2 / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb ((-x : ℝ) : ℂ)
  have e1 : (fun ξ : ℝ => Complex.exp (-(Complex.I * ξ * x)) * Complex.exp (-(ε ^ 2 / 2) * ξ ^ 2))
      = fun ξ : ℝ => Complex.exp (Complex.I * ((-x : ℝ) : ℂ) * ξ) *
          Complex.exp (-((ε ^ 2 / 2 : ℝ) : ℂ) * ξ ^ 2) := by
    funext ξ; push_cast; ring_nf
  rw [e1, h]
  have e2 : (π : ℂ) / ((ε ^ 2 / 2 : ℝ) : ℂ) = ((2 * π / ε ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp
  have e3 : -((-x : ℝ) : ℂ) ^ 2 / (4 * ((ε ^ 2 / 2 : ℝ) : ℂ)) = ((-x ^ 2 / (2 * ε ^ 2) : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [e2, e3, ← Complex.ofReal_exp]
  have e4 : ((2 * π / ε ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((sqrt (2 * π) / ε : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← sqrt_eq_rpow, sqrt_div' _ (by positivity),
      sqrt_sq hε.le]
  rw [e4]; push_cast; ring

/-- Note 20, Lemma G (G5), proof G.5: `∫ |x| e^{-x²/2} dx = 2` (so `E|N₁| = 2/γ`). -/
theorem integral_abs_mul_gauss : ∫ x : ℝ, |x| * exp (-x ^ 2 / 2) = 2 := by
  have h := integral_comp_abs (f := fun x : ℝ => x * exp (-x ^ 2 / 2))
  simp only [sq_abs] at h
  rw [h]
  have h2 := integral_mul_cexp_neg_mul_sq (b := (1/2 : ℂ)) (by norm_num)
  have h3 : ∫ r in Set.Ioi (0:ℝ), (((r * exp (-r ^ 2 / 2) : ℝ)) : ℂ) = 1 := by
    rw [← show (2 * (1/2 : ℂ))⁻¹ = 1 by norm_num, ← h2]
    congr 1; funext r
    push_cast; congr 2; ring
  rw [integral_complex_ofReal] at h3
  have : ∫ r in Set.Ioi (0:ℝ), r * exp (-r ^ 2 / 2) = 1 := by exact_mod_cast h3
  rw [this]; norm_num

/-- Note 20, E.3 (computation of `I₁`, `k = 1`): `∫ |t| e^{-at²} dt = 1/a` for `a > 0`. -/
theorem integral_abs_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, |x| * exp (-a * x ^ 2) = 1 / a := by
  have h := integral_comp_abs (f := fun x : ℝ => x * exp (-a * x ^ 2))
  simp only [sq_abs] at h
  rw [h]
  have h2 := integral_mul_cexp_neg_mul_sq (b := (a : ℂ)) (by simpa using ha)
  have h3 : ∫ r in Set.Ioi (0:ℝ), (((r * exp (-a * r ^ 2) : ℝ)) : ℂ) = ((1 / (2 * a) : ℝ) : ℂ) := by
    rw [show ((1 / (2 * a) : ℝ) : ℂ) = (2 * (a : ℂ))⁻¹ by push_cast; ring, ← h2]
    congr 1; funext r
    push_cast; ring_nf
  rw [integral_complex_ofReal] at h3
  have : ∫ r in Set.Ioi (0:ℝ), r * exp (-a * r ^ 2) = 1 / (2 * a) := by exact_mod_cast h3
  rw [this]; field_simp

/-- Note 20, §3 (Proposition E setting): the unit classes `{-1,0,1}^k ∖ {0}`. -/
def unitClasses (k : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1).erase 0

/-- Note 20, E.1: the eight unit classes for `k = 2`. -/
theorem unitClasses_two : unitClasses 2 =
    {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1], ![1, -1], ![-1, 1]} := by
  decide

/-- Note 20, E.1: the two unit classes for `k = 1`. -/
theorem unitClasses_one : unitClasses 1 = {![1], ![-1]} := by
  decide

/-- Note 20, E.1: membership in `unitClasses` is the hypothesis form used in `boxLLT`. -/
theorem mem_unitClasses {k : ℕ} {c : Fin k → ℤ} :
    c ∈ unitClasses k ↔ c ≠ 0 ∧ ∀ j, |c j| ≤ 1 := by
  simp [unitClasses, Fintype.mem_piFinset, abs_le]

/-- Note 20, E.1: `Σ_{unit c} ⟨c,ξ⟩² = 6|ξ|²` for `k = 2` (i.e. `Σ ccᵀ = 6I`). -/
theorem unit_sum_sq_two (ξ : Fin 2 → ℝ) :
    ∑ c ∈ unitClasses 2, (∑ j, (c j : ℝ) * ξ j) ^ 2 = 6 * ∑ j, ξ j ^ 2 := by
  rw [unitClasses_two]
  simp [Finset.sum_insert, Fin.sum_univ_two]
  ring

/-- Note 20, E.1: `Σ_{unit c} ⟨c,ξ⟩² = 2ξ²` for `k = 1`. -/
theorem unit_sum_sq_one (ξ : Fin 1 → ℝ) :
    ∑ c ∈ unitClasses 1, (∑ j, (c j : ℝ) * ξ j) ^ 2 = 2 * ∑ j, ξ j ^ 2 := by
  rw [unitClasses_one]
  simp [Finset.sum_insert]
  ring

/-- Note 20, E.1: the `k = 2` identity written out over the eight unit classes. -/
theorem unit_sum_sq_two_explicit (x y : ℝ) :
    x ^ 2 + (-x) ^ 2 + y ^ 2 + (-y) ^ 2 + (x + y) ^ 2 + (-x - y) ^ 2 + (x - y) ^ 2 +
      (-x + y) ^ 2 = 6 * (x ^ 2 + y ^ 2) := by ring

/-- Note 20, E.1: `Q(ξ) = Σ_i ⟨w_i,ξ⟩²/24 ≥ (L/24) Σ_{c∈U} ⟨c,ξ⟩²` when each class `c ∈ U` occurs at least `L` times. -/
theorem quadForm_ge_classes {m k : ℕ} (w : Fin m → Fin k → ℤ) (U : Finset (Fin k → ℤ))
    (L : ℝ) (hU : ∀ c ∈ U, L ≤ ((univ.filter fun i => w i = c).card : ℝ)) (ξ : Fin k → ℝ) :
    L / 24 * ∑ c ∈ U, (∑ j, (c j : ℝ) * ξ j) ^ 2 ≤ ∑ i, (∑ j, (w i j : ℝ) * ξ j) ^ 2 / 24 := by
  set f : (Fin k → ℤ) → ℝ := fun c => (∑ j, (c j : ℝ) * ξ j) ^ 2 / 24 with hf
  have hf0 : ∀ c, 0 ≤ f c := fun c => by positivity
  have h1 : ∑ i, (∑ j, (w i j : ℝ) * ξ j) ^ 2 / 24 = ∑ i, f (w i) := rfl
  have h2 : ∑ c ∈ U, ∑ i ∈ univ.filter (fun i => w i = c), f (w i) ≤ ∑ i, f (w i) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact hf0 _
  have h3 : ∀ c ∈ U, ∑ i ∈ univ.filter (fun i => w i = c), f (w i) =
      ((univ.filter fun i => w i = c).card : ℝ) * f c := by
    intro c _
    rw [Finset.sum_congr rfl (g := fun _ => f c) (fun i hi => by
      rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  calc L / 24 * ∑ c ∈ U, (∑ j, (c j : ℝ) * ξ j) ^ 2 = ∑ c ∈ U, L * f c := by
        rw [Finset.mul_sum]; congr 1; funext c; simp only [hf]; ring
    _ ≤ ∑ c ∈ U, ((univ.filter fun i => w i = c).card : ℝ) * f c :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right (hU c hc) (hf0 c)
    _ = ∑ c ∈ U, ∑ i ∈ univ.filter (fun i => w i = c), f (w i) :=
        (Finset.sum_congr rfl h3).symm
    _ ≤ ∑ i, f (w i) := h2

/-- Note 20, E.1 (`k = 2`): `Q(ξ) ≥ (L/4)|ξ|²` (so `a = κn/4` with `L = κn`). -/
theorem quadForm_ge_two {m : ℕ} (w : Fin m → Fin 2 → ℤ) (L : ℝ)
    (hU : ∀ c : Fin 2 → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      L ≤ ((univ.filter fun i => w i = c).card : ℝ)) (ξ : Fin 2 → ℝ) :
    L / 4 * ∑ j, ξ j ^ 2 ≤ ∑ i, (∑ j, (w i j : ℝ) * ξ j) ^ 2 / 24 := by
  have := quadForm_ge_classes w (unitClasses 2) L
    (fun c hc => hU c (mem_unitClasses.mp hc).1 (mem_unitClasses.mp hc).2) ξ
  rw [unit_sum_sq_two] at this
  linarith

/-- Note 20, E.1 (`k = 1`): `Q(ξ) ≥ (L/12)ξ²` (so `a = κn/12` with `L = κn`). -/
theorem quadForm_ge_one {m : ℕ} (w : Fin m → Fin 1 → ℤ) (L : ℝ)
    (hU : ∀ c : Fin 1 → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      L ≤ ((univ.filter fun i => w i = c).card : ℝ)) (ξ : Fin 1 → ℝ) :
    L / 12 * ∑ j, ξ j ^ 2 ≤ ∑ i, (∑ j, (w i j : ℝ) * ξ j) ^ 2 / 24 := by
  have := quadForm_ge_classes w (unitClasses 1) L
    (fun c hc => hU c (mem_unitClasses.mp hc).1 (mem_unitClasses.mp hc).2) ξ
  rw [unit_sum_sq_one] at this
  linarith

/-- Note 20, E.1 (AM–GM, `k = 2`): `det M ≤ (tr M / 2)²` for a symmetric real 2×2 matrix. -/
theorem det_le_trace_sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M 0 1 = M 1 0) :
    M.det ≤ (M.trace / 2) ^ 2 := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, hM]
  nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 0)]

/-- Helper for note 20, E.1: `|z| ≤ K ⟹ z² ≤ K²`. -/
theorem sq_le_of_abs_le_nat {z : ℤ} {K : ℕ} (h : |z| ≤ K) : (z : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
  have : |(z : ℝ)| ≤ K := by exact_mod_cast h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- Note 20, E.3: if `Φ > 0`, `|log Φ + Q| ≤ δ ≤ 1` then `|Φ - e^{-Q}| ≤ 2δ e^{-Q}`. -/
theorem abs_sub_exp_neg_le_of_log {Φ Q δ : ℝ} (hΦ : 0 < Φ) (h : |log Φ + Q| ≤ δ) (hδ : δ ≤ 1) :
    |Φ - exp (-Q)| ≤ 2 * δ * exp (-Q) := by
  have e : Φ - exp (-Q) = exp (-Q) * (exp (log Φ + Q) - 1) := by
    rw [mul_sub, ← exp_add, show -Q + (log Φ + Q) = log Φ by ring, exp_log hΦ]; ring
  rw [e, abs_mul, abs_of_pos (exp_pos _)]
  have := abs_exp_sub_one_le (h.trans hδ)
  nlinarith [exp_pos (-Q)]

/-- Note 20, E.3: `0 ≤ 1 - e^{-x} ≤ x` for `x ≥ 0`. -/
theorem one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - exp (-x) ∧ 1 - exp (-x) ≤ x := by
  constructor
  · have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  · linarith [add_one_le_exp (-x)]

/-- Note 20, E.3: `|e^{-iθ} - 1| ≤ |θ|`. -/
theorem norm_exp_neg_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * θ)) - 1‖ ≤ |θ| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -θ)
  rw [Real.norm_eq_abs, abs_neg] at this
  simpa using this

/-- Note 20, E.4 (general form): if each class `c ∈ U` occurs at least `L` times and `|⟨c,ξ⟩| ≤ 2π` for `c ∈ U`, then `|Π_i χ⟨w_i,ξ⟩| ≤ exp(-(L/24) Σ_{c∈U}⟨c,ξ⟩²)`. -/
theorem abs_prod_chi_le_classes {m k : ℕ} (w : Fin m → Fin k → ℤ) (U : Finset (Fin k → ℤ))
    (L : ℝ) (hU : ∀ c ∈ U, L ≤ ((univ.filter fun i => w i = c).card : ℝ)) (ξ : Fin k → ℝ)
    (hξ : ∀ c ∈ U, |∑ j, (c j : ℝ) * ξ j| ≤ 2 * π) :
    |∏ i, chi (∑ j, (w i j : ℝ) * ξ j)| ≤
      exp (-(L / 24 * ∑ c ∈ U, (∑ j, (c j : ℝ) * ξ j) ^ 2)) := by
  set g : (Fin k → ℤ) → ℝ := fun c => |chi (∑ j, (c j : ℝ) * ξ j)| with hg
  have hg0 : ∀ c, 0 ≤ g c := fun c => abs_nonneg _
  have hg1 : ∀ c, g c ≤ 1 := fun c => (abs_chi_le _).1
  rw [Finset.abs_prod]
  change ∏ i, g (w i) ≤ _
  set s := univ.filter fun i => w i ∈ U with hs
  have step1 : ∏ i, g (w i) ≤ ∏ i ∈ s, g (w i) := by
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => w i ∈ U)]
    apply mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hg0 _)
    exact Finset.prod_le_one₀ (fun i _ => hg0 _) (fun i _ => hg1 _)
  have step2 : ∏ i ∈ s, g (w i) =
      ∏ c ∈ U, g c ^ (univ.filter fun i => w i = c).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := s) (t := U) (g := w)
      (fun i hi => (Finset.mem_filter.mp hi).2)]
    refine Finset.prod_congr rfl fun c hc => ?_
    have hfil : (s.filter fun i => w i = c) = univ.filter fun i => w i = c := by
      ext i; simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    rw [hfil, Finset.prod_congr rfl (g := fun _ => g c) (fun i hi => by
      rw [(Finset.mem_filter.mp hi).2]), Finset.prod_const]
  have step3 : ∀ c ∈ U, g c ^ (univ.filter fun i => w i = c).card ≤
      exp (-(L / 24 * (∑ j, (c j : ℝ) * ξ j) ^ 2)) := by
    intro c hc
    have hχ := chi_le_exp (hξ c hc)
    have hgc : g c ≤ exp (-((∑ j, (c j : ℝ) * ξ j) ^ 2 / 24)) := by
      simp only [hg, abs_of_nonneg hχ.1]; exact hχ.2
    calc g c ^ (univ.filter fun i => w i = c).card
        ≤ exp (-((∑ j, (c j : ℝ) * ξ j) ^ 2 / 24)) ^ (univ.filter fun i => w i = c).card :=
          pow_le_pow_left₀ (hg0 c) hgc _
      _ = exp (-(((univ.filter fun i => w i = c).card : ℝ) *
            ((∑ j, (c j : ℝ) * ξ j) ^ 2 / 24))) := by
          rw [← exp_nat_mul]; ring_nf
      _ ≤ exp (-(L / 24 * (∑ j, (c j : ℝ) * ξ j) ^ 2)) := by
          apply exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right (hU c hc)
            (show 0 ≤ (∑ j, (c j : ℝ) * ξ j) ^ 2 / 24 by positivity)
          linarith
  calc ∏ i, g (w i) ≤ ∏ i ∈ s, g (w i) := step1
    _ = ∏ c ∈ U, g c ^ (univ.filter fun i => w i = c).card := step2
    _ ≤ ∏ c ∈ U, exp (-(L / 24 * (∑ j, (c j : ℝ) * ξ j) ^ 2)) :=
        Finset.prod_le_prod₀ (fun c _ => pow_nonneg (hg0 c) _) step3
    _ = exp (-(L / 24 * ∑ c ∈ U, (∑ j, (c j : ℝ) * ξ j) ^ 2)) := by
        rw [← exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- Note 20, E.4 (`k = 2`): for `|ξ|_∞ ≤ π`, `|Φ(ξ)| ≤ e^{-(L/4)|ξ|²}`. -/
theorem abs_prod_chi_le_two {m : ℕ} (w : Fin m → Fin 2 → ℤ) (L : ℝ)
    (hU : ∀ c : Fin 2 → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      L ≤ ((univ.filter fun i => w i = c).card : ℝ)) (ξ : Fin 2 → ℝ) (hξ : ∀ j, |ξ j| ≤ π) :
    |∏ i, chi (∑ j, (w i j : ℝ) * ξ j)| ≤ exp (-(L / 4 * ∑ j, ξ j ^ 2)) := by
  have h := abs_prod_chi_le_classes w (unitClasses 2) L
    (fun c hc => hU c (mem_unitClasses.mp hc).1 (mem_unitClasses.mp hc).2) ξ (by
      intro c hc
      obtain ⟨-, hc1⟩ := mem_unitClasses.mp hc
      rw [Fin.sum_univ_two]
      have a0 : |(c 0 : ℝ)| ≤ 1 := by exact_mod_cast hc1 0
      have a1 : |(c 1 : ℝ)| ≤ 1 := by exact_mod_cast hc1 1
      calc |(c 0 : ℝ) * ξ 0 + c 1 * ξ 1| ≤ |(c 0 : ℝ)| * |ξ 0| + |(c 1 : ℝ)| * |ξ 1| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ 1 * π + 1 * π := by gcongr <;> [exact hξ 0; exact hξ 1]
        _ = 2 * π := by ring)
  rw [unit_sum_sq_two] at h
  convert h using 3; ring

/-- Note 20, E.4 (`k = 1`): for `|ξ| ≤ π`, `|Φ(ξ)| ≤ e^{-(L/12)ξ²}`. -/
theorem abs_prod_chi_le_one {m : ℕ} (w : Fin m → Fin 1 → ℤ) (L : ℝ)
    (hU : ∀ c : Fin 1 → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      L ≤ ((univ.filter fun i => w i = c).card : ℝ)) (ξ : Fin 1 → ℝ) (hξ : ∀ j, |ξ j| ≤ π) :
    |∏ i, chi (∑ j, (w i j : ℝ) * ξ j)| ≤ exp (-(L / 12 * ∑ j, ξ j ^ 2)) := by
  have h := abs_prod_chi_le_classes w (unitClasses 1) L
    (fun c hc => hU c (mem_unitClasses.mp hc).1 (mem_unitClasses.mp hc).2) ξ (by
      intro c hc
      obtain ⟨-, hc1⟩ := mem_unitClasses.mp hc
      rw [Fin.sum_univ_one]
      have a0 : |(c 0 : ℝ)| ≤ 1 := by exact_mod_cast hc1 0
      rw [abs_mul]
      have := hξ 0
      nlinarith [abs_nonneg (c 0 : ℝ), abs_nonneg (ξ 0), pi_pos])
  rw [unit_sum_sq_one] at h
  convert h using 3; ring

/-- Note 20, E.5: `∫_π^∞ (2/t)^m dt = π(2/π)^m/(m-1)` for `m ≥ 2`. -/
theorem integral_Ioi_pi_two_div_pow {m : ℕ} (hm : 2 ≤ m) :
    ∫ t in Set.Ioi π, (2 / t) ^ m = π * (2 / π) ^ m / (m - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcongr : Set.EqOn (fun t : ℝ => (2 / t) ^ m) (fun t => 2 ^ m * t ^ (-(m : ℝ)))
      (Set.Ioi π) := by
    intro t ht
    have ht0 : 0 < t := lt_trans pi_pos ht
    simp only [div_pow, rpow_neg ht0.le, rpow_natCast]
    rw [div_eq_mul_inv]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) pi_pos]
  have e : π ^ (-(m : ℝ) + 1) = π / π ^ m := by
    rw [rpow_add pi_pos, rpow_neg pi_pos.le, rpow_natCast, rpow_one]; ring
  rw [e, div_pow]
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h2 : -(m : ℝ) + 1 ≠ 0 := by linarith
  have h3 : π ^ m ≠ 0 := pow_ne_zero _ pi_pos.ne'
  field_simp
  ring

/-- Note 20, R.1: `Leb{x : dist(x, {±1/2}) ≤ t} ≤ 4t` for `t ≥ 0`. -/
theorem volume_near_half_le {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.volume {x : ℝ | ∃ y ∈ ({-1/2, 1/2} : Set ℝ), |x - y| ≤ t} ≤
      ENNReal.ofReal (4 * t) := by
  have hset : {x : ℝ | ∃ y ∈ ({-1/2, 1/2} : Set ℝ), |x - y| ≤ t} =
      Set.Icc (-1/2 - t) (-1/2 + t) ∪ Set.Icc (1/2 - t) (1/2 + t) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Set.mem_union, Set.mem_Icc, abs_le]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> constructor <;> linarith [h.1, h.2]
  rw [hset]
  refine (MeasureTheory.measure_union_le _ _).trans ?_
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  linarith

end BoxLeaves

section FiberBound

/-- Subset sum `a·x = Σ_{i ∈ x} a_i`. -/
def subsetSum {n : ℕ} (a : Fin n → ℕ) (x : Finset (Fin n)) : ℕ := ∑ i ∈ x, a i

/-- Fiber size `F(s) = #{x ∈ {0,1}^n : a·x = s}`. -/
def fiber {n : ℕ} (a : Fin n → ℕ) (s : ℕ) : ℕ :=
  (univ.filter fun x : Finset (Fin n) => subsetSum a x = s).card

/-- Maximal fiber `M(a) = max_s F(s)`. -/
def maxFiber {n : ℕ} (a : Fin n → ℕ) : ℕ := univ.sup fun x => fiber a (subsetSum a x)

/-- `k`-th fiber moment `Σ_s F(s)^k` (sum over attained values). -/
def fiberMoment {n : ℕ} (a : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ s ∈ univ.image (subsetSum a), fiber a s ^ k

/-- The sample space `{0, …, 2^b - 1}^n` (uniform measure = counting). -/
def cube (n b : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => range (2 ^ b)

theorem card_cube (n b : ℕ) : (cube n b).card = (2 ^ b) ^ n := by
  simp [cube, Fintype.card_piFinset]

/-- Note 15, Theorem F(a) (moment bound), specialised to `a_i` i.i.d. uniform on
`{0,…,2^b-1}`: `E[Σ_s F(s)^k] ≤ Σ_{r<k} C(k-1,r) 2^{n(r+1) - br + r(k-1-r)}`, written as a
counting inequality. -/
def MomentBound (n b : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∑ a ∈ cube n b, (fiberMoment a k : ℝ)) ≤
      ((2 : ℝ) ^ b) ^ n * ∑ r ∈ range k,
        (Nat.choose (k - 1) r : ℝ) * 2 ^ (n * (r + 1) + r * (k - 1 - r)) / 2 ^ (b * r)

theorem fiber_subsetSum_pos {n : ℕ} (a : Fin n → ℕ) (x : Finset (Fin n)) :
    0 < fiber a (subsetSum a x) :=
  Finset.card_pos.mpr ⟨x, by simp⟩

/-- `M(a) ≥ 1`. -/
theorem one_le_maxFiber {n : ℕ} (a : Fin n → ℕ) : 1 ≤ maxFiber a :=
  le_trans (fiber_subsetSum_pos a ∅) (Finset.le_sup (f := fun x => fiber a (subsetSum a x))
    (mem_univ _))

/-- Markov step: `M(a)^k ≤ Σ_s F(s)^k`. -/
theorem maxFiber_pow_le_fiberMoment {n : ℕ} (a : Fin n → ℕ) (k : ℕ) :
    maxFiber a ^ k ≤ fiberMoment a k := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (univ : Finset (Finset (Fin n)))
    univ_nonempty (fun x => fiber a (subsetSum a x))
  rw [maxFiber, hx, fiberMoment]
  exact Finset.single_le_sum (f := fun s => fiber a s ^ k) (fun _ _ => Nat.zero_le _)
    (mem_image_of_mem _ (mem_univ x))

/-- Exponent bookkeeping for steps 6–7: `δ r + r(k-1-r) ≤ (m-1)²` when `k = 2m-1-δ`. -/
theorem exponent_bound {m δ r k : ℕ} (hm : δ < m) (hk : k = 2 * m - 1 - δ) (hr : r < k) :
    δ * r + r * (k - 1 - r) ≤ (m - 1) ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c, k - 1 - r = c ∧ r + c + δ = 2 * (m - 1) := ⟨k - 1 - r, rfl, by omega⟩
  rw [hc.1]
  set p := m - 1
  have h := hc.2
  zify at h ⊢
  nlinarith [sq_nonneg ((r : ℤ) - c - δ)]

/-- Note 15, Theorem F(b)+(c) from F(a): if `n ≤ b + δ` and `m > δ` then
`#{a : M(a) ≥ 2^m} · 2^{(m-1)(m-δ)} ≤ 2^{bn} · 2^n`, i.e.
`Pr[M(a) ≥ 2^m] ≤ 2^{n - (m-1)(m-δ)}`. (`δ = 0`, `b ≥ n` is F(b).) -/
theorem tail_of_momentBound {n b δ m : ℕ} (hmom : MomentBound n b) (hb : n ≤ b + δ)
    (hm : δ < m) :
    ((cube n b).filter fun a => 2 ^ m ≤ maxFiber a).card * 2 ^ ((m - 1) * (m - δ)) ≤
      (2 ^ b) ^ n * 2 ^ n := by
  set k := 2 * m - 1 - δ with hk
  have hk1 : 1 ≤ k := by omega
  -- (1) Markov
  have hmarkov : ((cube n b).filter fun a => 2 ^ m ≤ maxFiber a).card * 2 ^ (m * k) ≤
      ∑ a ∈ cube n b, fiberMoment a k := by
    calc ((cube n b).filter fun a => 2 ^ m ≤ maxFiber a).card * 2 ^ (m * k)
        = ∑ a ∈ (cube n b).filter (fun a => 2 ^ m ≤ maxFiber a), 2 ^ (m * k) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ (cube n b).filter (fun a => 2 ^ m ≤ maxFiber a), fiberMoment a k := by
          apply sum_le_sum
          intro a ha
          rw [mem_filter] at ha
          calc 2 ^ (m * k) = (2 ^ m) ^ k := by rw [pow_mul]
            _ ≤ maxFiber a ^ k := Nat.pow_le_pow_left ha.2 k
            _ ≤ fiberMoment a k := maxFiber_pow_le_fiberMoment a k
      _ ≤ ∑ a ∈ cube n b, fiberMoment a k :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  -- (2) moment bound, simplified
  have hsum : (∑ a ∈ cube n b, (fiberMoment a k : ℝ)) ≤
      ((2 : ℝ) ^ b) ^ n * (2 ^ (k - 1) * 2 ^ (n + (m - 1) ^ 2)) := by
    refine (hmom k hk1).trans ?_
    gcongr
    calc ∑ r ∈ range k, (Nat.choose (k - 1) r : ℝ) * 2 ^ (n * (r + 1) + r * (k - 1 - r)) /
          2 ^ (b * r)
        ≤ ∑ r ∈ range k, (Nat.choose (k - 1) r : ℝ) * 2 ^ (n + (m - 1) ^ 2) := by
          apply sum_le_sum
          intro r hr
          rw [mem_range] at hr
          rw [mul_div_assoc]
          gcongr
          rw [div_le_iff₀ (by positivity), ← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          have h1 := exponent_bound hm hk hr
          have h2 : n * r ≤ (b + δ) * r := Nat.mul_le_mul_right r hb
          nlinarith
      _ = 2 ^ (k - 1) * 2 ^ (n + (m - 1) ^ 2) := by
          rw [← sum_mul]
          congr 1
          have := Nat.sum_range_choose (k - 1)
          have hk' : k - 1 + 1 = k := by omega
          rw [hk'] at this
          exact_mod_cast this
  have hnat : ∑ a ∈ cube n b, fiberMoment a k ≤ (2 ^ b) ^ n * (2 ^ (k - 1) * 2 ^ (n + (m - 1) ^ 2)) := by
    exact_mod_cast hsum
  -- (3) exponent identity
  have hid : m * k = (m - 1) * (m - δ) + ((m - 1) ^ 2 + (k - 1)) + 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
    have e1 : k = δ + 2 * j + 1 := by omega
    have e2 : δ + j + 1 - 1 = δ + j := by omega
    have e3 : δ + j + 1 - δ = j + 1 := by omega
    have e4 : k - 1 = δ + 2 * j := by omega
    rw [e2, e3, e4, e1]
    ring
  have h := hmarkov.trans hnat
  rw [hid, pow_add, pow_add] at h
  have hX : 0 < 2 ^ ((m - 1) ^ 2 + (k - 1)) := by positivity
  have h' : ((cube n b).filter fun a => 2 ^ m ≤ maxFiber a).card * 2 ^ ((m - 1) * (m - δ)) *
      (2 ^ ((m - 1) ^ 2 + (k - 1)) * 2) ≤ (2 ^ b) ^ n * 2 ^ n * (2 ^ ((m - 1) ^ 2 + (k - 1))) := by
    calc _ = ((cube n b).filter fun a => 2 ^ m ≤ maxFiber a).card *
          (2 ^ ((m - 1) * (m - δ)) * 2 ^ ((m - 1) ^ 2 + (k - 1)) * 2 ^ 1) := by ring
      _ ≤ (2 ^ b) ^ n * (2 ^ (k - 1) * 2 ^ (n + (m - 1) ^ 2)) := h
      _ = (2 ^ b) ^ n * 2 ^ n * (2 ^ ((m - 1) ^ 2 + (k - 1))) := by ring
  exact Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ two_pos)).trans h') hX

/-- Theorem F(d) event bound: `Pr[M(a) ≥ 2^{δ+√(2n)+2}] ≤ 2^{-n-√(2n)}`. -/
def FiberTailD (n b δ : ℕ) : Prop :=
  (((cube n b).filter fun a => (2 : ℝ) ^ ((δ : ℝ) + √(2 * n) + 2) ≤ maxFiber a).card : ℝ) ≤
    (2 : ℝ) ^ (-(n : ℝ) - √(2 * n)) * ((2 : ℝ) ^ b) ^ n

/-- Note 15, step 8: F(c) ⟹ F(d) (taking `m = δ + ⌈√(2n)⌉ + 1`). -/
theorem fiberTailD_of_tail {n b δ : ℕ}
    (htail : ∀ m, δ < m → ((cube n b).filter fun a => 2 ^ m ≤ maxFiber a).card *
      2 ^ ((m - 1) * (m - δ)) ≤ (2 ^ b) ^ n * 2 ^ n) :
    FiberTailD n b δ := by
  set q := ⌈√(2 * (n : ℝ))⌉₊ with hq
  set m := δ + q + 1 with hm
  have hsq0 : 0 ≤ √(2 * (n : ℝ)) := Real.sqrt_nonneg _
  have hq1 : √(2 * (n : ℝ)) ≤ q := Nat.le_ceil _
  have hq2 : (q : ℝ) < √(2 * (n : ℝ)) + 1 := Nat.ceil_lt_add_one hsq0
  have ht := htail m (by omega)
  have e1 : (m - 1) * (m - δ) = (δ + q) * (q + 1) := by
    have h1 : m - 1 = δ + q := by omega
    have h2 : m - δ = q + 1 := by omega
    rw [h1, h2]
  rw [e1] at ht
  -- subset
  have hsub : ((cube n b).filter fun a => (2 : ℝ) ^ ((δ : ℝ) + √(2 * n) + 2) ≤ maxFiber a) ⊆
      ((cube n b).filter fun a => 2 ^ m ≤ maxFiber a) := by
    intro a ha
    rw [mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ ((δ : ℝ) + √(2 * n) + 2) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hm]; push_cast; linarith
    exact_mod_cast this.trans ha.2
  have hcard := card_le_card hsub
  -- real arithmetic
  have hE : 2 * (n : ℝ) + √(2 * n) ≤ ((δ + q) * (q + 1) : ℕ) := by
    push_cast
    have hs : √(2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
    have : (q : ℝ) * (q + 1) ≤ (δ + q) * (q + 1) := by
      have : (0 : ℝ) ≤ δ * (q + 1) := by positivity
      nlinarith
    nlinarith
  have htR : (((cube n b).filter fun a => 2 ^ m ≤ maxFiber a).card : ℝ) *
      2 ^ (((δ + q) * (q + 1) : ℕ) : ℝ) ≤ ((2 : ℝ) ^ b) ^ n * 2 ^ (n : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast ht
  have hpos : (0 : ℝ) < 2 ^ (((δ + q) * (q + 1) : ℕ) : ℝ) := by positivity
  unfold FiberTailD
  calc ((((cube n b).filter fun a => (2 : ℝ) ^ ((δ : ℝ) + √(2 * n) + 2) ≤ maxFiber a).card :
          ℕ) : ℝ)
      ≤ (((cube n b).filter fun a => 2 ^ m ≤ maxFiber a).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ((2 : ℝ) ^ b) ^ n * 2 ^ (n : ℝ) / 2 ^ (((δ + q) * (q + 1) : ℕ) : ℝ) := by
        rw [le_div_iff₀ hpos]; exact htR
    _ = (2 : ℝ) ^ ((n : ℝ) - (((δ + q) * (q + 1) : ℕ) : ℝ)) * ((2 : ℝ) ^ b) ^ n := by
        rw [Real.rpow_sub (by norm_num)]; ring
    _ ≤ (2 : ℝ) ^ (-(n : ℝ) - √(2 * n)) * ((2 : ℝ) ^ b) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith

end FiberBound

section Lattices

/-! ### LO lattice (note 19 §0, LO 1985 (2.4)) -/

/-- LO basis: `b_i = (e_i, -a_i)`, `b_{n+1} = (0, M)`, vectors in `ℤ^n × ℤ`. -/
def loBasis {n : ℕ} (a : Fin n → ℤ) (M : ℤ) : Fin n ⊕ Unit → (Fin n → ℤ) × ℤ
  | .inl i => (Pi.single i 1, -a i)
  | .inr _ => (0, M)

/-- The LO lattice `L(a, M)`. -/
def loLattice {n : ℕ} (a : Fin n → ℤ) (M : ℤ) : Submodule ℤ ((Fin n → ℤ) × ℤ) :=
  Submodule.span ℤ (Set.range (loBasis a M))

/-- `v ∈ L(a,M) ↔ v = (x, -⟨x,a⟩ + λM)` for some `x ∈ ℤ^n`, `λ ∈ ℤ` (LO (3.11)). -/
theorem mem_loLattice_iff {n : ℕ} (a : Fin n → ℤ) (M : ℤ) (v : (Fin n → ℤ) × ℤ) :
    v ∈ loLattice a M ↔ ∃ (x : Fin n → ℤ) (l : ℤ), v = (x, -(∑ i, x i * a i) + l * M) := by
  rw [loLattice, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => c (.inl i), c (.inr ()), ?_⟩
    rw [Fintype.sum_sum_type]
    ext j
    · simp [loBasis, Prod.fst_sum, Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, Pi.single_apply,
        mul_comm]
    · simp [loBasis, Prod.snd_sum, Finset.sum_neg_distrib, mul_comm]
  · rintro ⟨x, l, rfl⟩
    refine ⟨Sum.elim x (fun _ => l), ?_⟩
    rw [Fintype.sum_sum_type]
    ext j
    · simp [loBasis, Prod.fst_sum, Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, Pi.single_apply,
        mul_comm]
    · simp [loBasis, Prod.snd_sum, Finset.sum_neg_distrib, mul_comm]

/-- Note 19 A3: a relation `⟨y,a⟩ = 0` gives `(y, 0) ∈ L(a, M)` for every `M`. -/
theorem relation_mem_loLattice {n : ℕ} (a : Fin n → ℤ) (M : ℤ) (y : Fin n → ℤ)
    (hy : ∑ i, y i * a i = 0) : (y, (0 : ℤ)) ∈ loLattice a M :=
  (mem_loLattice_iff a M _).2 ⟨y, 0, by simp [hy]⟩

/-- LO target `M(a,e) = Σ e_i a_i`. -/
def loTarget {n : ℕ} (a e : Fin n → ℤ) : ℤ := ∑ i, e i * a i

/-- `(e, 0) ∈ L(a, M(a,e))` (LO (3.4)). -/
theorem target_mem_loLattice {n : ℕ} (a e : Fin n → ℤ) :
    (e, (0 : ℤ)) ∈ loLattice a (loTarget a e) :=
  (mem_loLattice_iff a _ _).2 ⟨e, 1, by simp [loTarget]⟩

/-- Squared Euclidean norm on `ℤ^n × ℤ`. -/
def sqNorm {n : ℕ} (v : (Fin n → ℤ) × ℤ) : ℤ := (∑ i, v.1 i ^ 2) + v.2 ^ 2

/-- `Good(a,e)`: every `w ∈ L(a, M(a,e))` with `‖w‖² ≤ ‖e‖²` lies in `ℤ·e` (note 19 §0). -/
def LOGood {n : ℕ} (a e : Fin n → ℤ) : Prop :=
  ∀ w ∈ loLattice a (loTarget a e), sqNorm w ≤ sqNorm (e, (0 : ℤ)) → ∃ k : ℤ, w = k • (e, (0 : ℤ))

/-- Note 19 A3: a nonzero relation is not a multiple of `e` when `M(a,e) ≠ 0`. -/
theorem relation_not_mem_span_target {n : ℕ} (a e y : Fin n → ℤ) (hy : ∑ i, y i * a i = 0)
    (hy0 : y ≠ 0) (hM : loTarget a e ≠ 0) (k : ℤ) : (y, (0 : ℤ)) ≠ k • (e, (0 : ℤ)) := by
  intro h
  have h1 : y = k • e := by simpa using congrArg Prod.fst h
  have hk : k ≠ 0 := by rintro rfl; simp at h1; exact hy0 h1
  apply hM
  have : ∑ i, y i * a i = k * loTarget a e := by
    simp [h1, loTarget, Finset.mul_sum, mul_assoc]
  rw [hy] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hk

/-- Note 19 A3 ⟹ Good fails: one short nonzero relation defeats `Good(a,e)`. -/
theorem not_LOGood_of_relation {n : ℕ} (a e y : Fin n → ℤ) (hy : ∑ i, y i * a i = 0)
    (hy0 : y ≠ 0) (hM : loTarget a e ≠ 0) (hshort : ∑ i, y i ^ 2 ≤ ∑ i, e i ^ 2) :
    ¬ LOGood a e := by
  intro hgood
  obtain ⟨k, hk⟩ := hgood (y, 0) (relation_mem_loLattice a _ y hy) (by simpa [sqNorm] using hshort)
  exact relation_not_mem_span_target a e y hy hy0 hM k hk

/-- `M(a,e) > 0` when all `a_i ≥ 1` and `e ≠ 0` is a 0/1 vector. -/
theorem loTarget_pos {n : ℕ} (a e : Fin n → ℤ) (ha : ∀ i, 1 ≤ a i) (he : ∀ i, e i = 0 ∨ e i = 1)
    (he0 : e ≠ 0) : 0 < loTarget a e := by
  obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
    by_contra h; push Not at h; exact he0 (funext h)
  have hj1 : e j = 1 := (he j).resolve_left hj
  unfold loTarget
  have hnn : ∀ i ∈ univ, 0 ≤ e i * a i := fun i _ => by
    rcases he i with h | h
    · simp [h]
    · simp [h]; linarith [ha i]
  calc (0 : ℤ) < e j * a j := by rw [hj1]; linarith [ha j]
    _ ≤ ∑ i, e i * a i := single_le_sum hnn (mem_univ j)

/-! ### Symmetric types have zero sum (note 19 A2 / note 08 W1′) -/

/-- If `#{i : y_i = k} = #{i : y_i = -k}` for all `k`, then `Σ y_i = 0`. -/
theorem sum_eq_zero_of_symmetric {n : ℕ} (y : Fin n → ℤ)
    (hsym : ∀ k : ℤ, (univ.filter fun i => y i = k).card = (univ.filter fun i => y i = -k).card) :
    ∑ i, y i = 0 := by
  set T : Finset ℤ := (univ.image y) ∪ (univ.image fun i => -y i) with hT
  have hfib : ∑ i, y i = ∑ k ∈ T, k * (univ.filter fun i => y i = k).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := T) (fun i _ => by simp [hT])]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl (fun i hi => (mem_filter.mp hi).2), sum_const, nsmul_eq_mul, mul_comm]
  have hneg : ∑ k ∈ T, k * ((univ.filter fun i => y i = k).card : ℤ) =
      ∑ k ∈ T, (-k) * ((univ.filter fun i => y i = -k).card : ℤ) := by
    apply Finset.sum_nbij' (fun k => -k) (fun k => -k)
    · intro k hk; simp only [hT, mem_union, mem_image, mem_univ, true_and] at hk ⊢
      rcases hk with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inr ⟨i, by omega⟩
      · exact Or.inl ⟨i, by omega⟩
    · intro k hk; simp only [hT, mem_union, mem_image, mem_univ, true_and] at hk ⊢
      rcases hk with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inr ⟨i, by omega⟩
      · exact Or.inl ⟨i, by omega⟩
    · intro k _; simp
    · intro k _; simp
    · intro k _; simp
  have h2 : ∑ k ∈ T, (-k) * ((univ.filter fun i => y i = -k).card : ℤ) =
      -∑ k ∈ T, k * ((univ.filter fun i => y i = k).card : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← hsym k]; ring
  linarith

/-! ### Ball counts and LO's constant (note 19 §1, Lemma 0) -/

/-- `S_n(R) = #{x ∈ ℤ^n : Σ x_i² ≤ R}` for integer radius² `R` (entries satisfy `|x_i| ≤ R`). -/
def ballCount (n R : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Icc (-(R : ℤ)) R).filter fun x => ∑ i, x i ^ 2 ≤ (R : ℤ)).card

/-- Note 19 L1, finite form: `S_n(R) ≤ e^{sR} (Σ_{|k|≤R} e^{-sk²})^n` for `s ≥ 0`. -/
theorem ballCount_le (n R : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (ballCount n R : ℝ) ≤
      Real.exp (s * R) * (∑ k ∈ Icc (-(R : ℤ)) R, Real.exp (-s * (k : ℝ) ^ 2)) ^ n := by
  rw [← Fin.prod_const, prod_univ_sum, mul_sum, ballCount, card_eq_sum_ones, Nat.cast_sum,
    sum_filter]
  apply sum_le_sum
  intro x _
  split_ifs with h
  · rw [Nat.cast_one, ← Real.exp_sum, ← Real.exp_add]
    apply Real.one_le_exp
    have h' : ∑ i, ((x i : ℝ)) ^ 2 ≤ R := by exact_mod_cast h
    rw [← mul_sum]; nlinarith
  · positivity

/-- `θ(s) = Σ_{k∈ℤ} e^{-sk²}`. -/
noncomputable def theta (s : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-s * (k : ℝ) ^ 2)

/-- `f_ω(s) = log₂ θ(s) + sω/ln 2`. -/
noncomputable def fOmega (ω s : ℝ) : ℝ := Real.logb 2 (theta s) + s * ω / Real.log 2

/-- `c(ω) = inf_{s>0} f_ω(s)` (note 19 §1). -/
noncomputable def cOmega (ω : ℝ) : ℝ := ⨅ s : Set.Ioi (0 : ℝ), fOmega ω s

/-- LO's constant `c₀ = c(1/2) = 1.5472433…`; `β₀ = 1/c₀ = 0.6463107…`. -/
noncomputable def loC0 : ℝ := cOmega (1 / 2)

/-- CJLOSS constant `c(1/4) = 1.062880…`; `1/c(1/4) = 0.9408…`. -/
noncomputable def cjC0 : ℝ := cOmega (1 / 4)

/-! ### Lemma 0 (note 19 §3): truncated Gibbs laws, tilted Chebyshev count, saddle point -/

theorem summable_theta {s : ℝ} (hs : 0 < s) :
    Summable fun k : ℤ => Real.exp (-s * (k : ℝ) ^ 2) := by
  have hnat : Summable fun n : ℕ => Real.exp (-s * ((n : ℤ) : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos (-s)).le (Real.exp_lt_one_iff.mpr (by linarith)))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

/-- Truncated theta sum `θ_K(s) = Σ_{|k| ≤ K} e^{-sk²}`. -/
noncomputable def thetaK (s : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Icc (-(K : ℤ)) K, Real.exp (-s * (k : ℝ) ^ 2)

/-- `Σ_{|k| ≤ K} k² e^{-sk²}`. -/
noncomputable def momK (s : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Icc (-(K : ℤ)) K, (k : ℝ) ^ 2 * Real.exp (-s * (k : ℝ) ^ 2)

/-- Mean of `k²` under the truncated Gibbs law `G_{s,K}`. -/
noncomputable def qK (s : ℝ) (K : ℕ) : ℝ := momK s K / thetaK s K

theorem one_le_thetaK (s : ℝ) (K : ℕ) : 1 ≤ thetaK s K := by
  have h0 : (0 : ℤ) ∈ Icc (-(K : ℤ)) K := by simp
  have := single_le_sum (f := fun k : ℤ => Real.exp (-s * (k : ℝ) ^ 2))
    (fun k _ => (Real.exp_pos _).le) h0
  simpa [thetaK] using this

theorem thetaK_pos (s : ℝ) (K : ℕ) : 0 < thetaK s K := lt_of_lt_of_le one_pos (one_le_thetaK s K)

theorem thetaK_le_theta {s : ℝ} (hs : 0 < s) (K : ℕ) : thetaK s K ≤ theta s :=
  (summable_theta hs).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

theorem one_le_theta {s : ℝ} (hs : 0 < s) : 1 ≤ theta s :=
  (one_le_thetaK s 0).trans (thetaK_le_theta hs 0)

theorem momK_nonneg (s : ℝ) (K : ℕ) : 0 ≤ momK s K :=
  sum_nonneg fun _ _ => by positivity

theorem qK_nonneg (s : ℝ) (K : ℕ) : 0 ≤ qK s K := div_nonneg (momK_nonneg s K) (thetaK_pos s K).le

theorem qK_le (s : ℝ) (K : ℕ) : qK s K ≤ (K : ℝ) ^ 2 := by
  rw [qK, div_le_iff₀ (thetaK_pos s K), thetaK, mul_sum, momK]
  apply sum_le_sum
  intro k hk
  rw [mem_Icc] at hk
  have : (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
    have h1 : ((-(K : ℤ) : ℤ) : ℝ) ≤ k := by exact_mod_cast hk.1
    have h2 : (k : ℝ) ≤ (K : ℤ) := by exact_mod_cast hk.2
    push_cast at h1 h2
    nlinarith
  exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

/-- Tail monotonicity: `θ(s) - θ_K(s) ≤ θ(s₀) - θ_K(s₀)` for `0 < s₀ ≤ s`. -/
theorem theta_sub_thetaK_le {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s) (K : ℕ) :
    theta s - thetaK s K ≤ theta s₀ - thetaK s₀ K := by
  have h1 := (summable_theta (hs₀.trans_le hs)).sum_add_tsum_compl (s := Icc (-(K : ℤ)) K)
  have h2 := (summable_theta hs₀).sum_add_tsum_compl (s := Icc (-(K : ℤ)) K)
  rw [theta, theta, thetaK, thetaK, ← h1, ← h2]
  simp only [add_sub_cancel_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((summable_theta (hs₀.trans_le hs)).subtype _)
    ((summable_theta hs₀).subtype _)
  apply Real.exp_le_exp.mpr
  have : 0 ≤ ((k : ℤ) : ℝ) ^ 2 := sq_nonneg _
  nlinarith

theorem tendsto_thetaK {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun K : ℕ => thetaK s K) Filter.atTop (nhds (theta s)) := by
  have h := (summable_theta hs).hasSum
  exact h.comp Finset.tendsto_Icc_neg


/-- Weighted second-moment identity on a product box (Chebyshev input for note 19 L5):
`Σ_x (Π q(x_i)) (Σ g(x_i))² = n (Σ q g²) (Σ q)^{n-1}` when `Σ q g = 0`. -/
theorem sum_piFinset_prod_mul_sq {ι : Type*} [DecidableEq ι] (T : Finset ι) (q g : ι → ℝ)
    (hg : ∑ k ∈ T, q k * g k = 0) (n : ℕ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n => T), (∏ i, q (x i)) * (∑ i, g (x i)) ^ 2 =
      n * (∑ k ∈ T, q k * g k ^ 2) * (∑ k ∈ T, q k) ^ (n - 1) := by
  have key : ∀ i j : Fin n,
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n => T), (∏ l, q (x l)) * (g (x i) * g (x j)) =
        if i = j then (∑ k ∈ T, q k * g k ^ 2) * (∑ k ∈ T, q k) ^ (n - 1) else 0 := by
    intro i j
    let f : Fin n → ι → ℝ := fun l k =>
      q k * (if l = i then g k else 1) * (if l = j then g k else 1)
    have hf : ∀ x : Fin n → ι, (∏ l, q (x l)) * (g (x i) * g (x j)) = ∏ l, f l (x l) := by
      intro x
      simp only [f, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]
      ring
    rw [sum_congr rfl fun x _ => hf x, ← prod_univ_sum]
    split_ifs with hij
    · subst hij
      rw [← mul_prod_erase univ _ (mem_univ i)]
      simp only [f, ↓reduceIte]
      congr 1
      · exact sum_congr rfl fun k _ => by ring
      · rw [prod_congr rfl fun l hl => ?_, prod_const, card_erase_of_mem (mem_univ i), card_univ,
          Fintype.card_fin]
        simp [ne_of_mem_erase hl]
    · apply prod_eq_zero (mem_univ i)
      simp only [f, ↓reduceIte, hij, mul_one]
      exact hg
  calc ∑ x ∈ Fintype.piFinset (fun _ : Fin n => T), (∏ i, q (x i)) * (∑ i, g (x i)) ^ 2
      = ∑ i, ∑ j, ∑ x ∈ Fintype.piFinset (fun _ : Fin n => T),
          (∏ l, q (x l)) * (g (x i) * g (x j)) := by
        have h1 : ∀ x : Fin n → ι, (∏ i, q (x i)) * (∑ i, g (x i)) ^ 2 =
            ∑ i, ∑ j, (∏ l, q (x l)) * (g (x i) * g (x j)) := by
          intro x
          rw [sq, sum_mul_sum, mul_sum]
          exact sum_congr rfl fun i _ => mul_sum _ _ _
        rw [sum_congr rfl fun x _ => h1 x, sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
        simp only [key, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- Note 19 L5 (lower bound), in tilted/Chebyshev form instead of type classes: for `s ≥ 0`,
`η > 0`, `K ≤ R` and `n (Q_K(s) + η) ≤ R`,
`e^{s n (Q_K(s) - η)} θ_K(s)^n (1 - K⁴/(η² n)) ≤ S_n(R)`. -/
theorem ballCount_ge (n R K : ℕ) {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hn : 0 < n)
    (hKR : K ≤ R) (hR : (n : ℝ) * (qK s K + η) ≤ R) :
    Real.exp (s * n * (qK s K - η)) * thetaK s K ^ n * (1 - (K : ℝ) ^ 4 / (η ^ 2 * n)) ≤
      ballCount n R := by
  classical
  set μ := qK s K with hμ
  set Z := thetaK s K with hZ
  have hZpos : 0 < Z := thetaK_pos s K
  set T : Finset ℤ := Icc (-(K : ℤ)) K with hT
  set q : ℤ → ℝ := fun k => Real.exp (-s * (k : ℝ) ^ 2) with hq
  set g : ℤ → ℝ := fun k => (k : ℝ) ^ 2 - μ with hgdef
  set box := Fintype.piFinset fun _ : Fin n => T with hbox
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- Σ q g = 0
  have hg : ∑ k ∈ T, q k * g k = 0 := by
    have hmom : momK s K = μ * Z := by rw [hμ, qK, div_mul_cancel₀ _ hZpos.ne']
    simp only [q, g, mul_sub, sum_sub_distrib]
    rw [← sum_mul]
    have : ∑ k ∈ T, Real.exp (-s * (k : ℝ) ^ 2) * (k : ℝ) ^ 2 = momK s K := by
      rw [momK]; exact sum_congr rfl fun k _ => mul_comm _ _
    have hZT : ∑ i ∈ T, Real.exp (-s * (i : ℝ) ^ 2) = Z := by rw [hZ, thetaK]
    rw [this, hmom, hZT]; ring
  -- variance bound
  have hK2 : ∀ k ∈ T, (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
    intro k hk
    rw [hT, mem_Icc] at hk
    have h1 : ((-(K : ℤ) : ℤ) : ℝ) ≤ k := by exact_mod_cast hk.1
    have h2 : (k : ℝ) ≤ (K : ℤ) := by exact_mod_cast hk.2
    push_cast at h1 h2
    nlinarith
  have hV : ∑ k ∈ T, q k * g k ^ 2 ≤ (K : ℝ) ^ 4 * Z := by
    rw [hZ, thetaK, mul_sum]
    apply sum_le_sum
    intro k hk
    have hμ0 : 0 ≤ μ := qK_nonneg s K
    have hμK : μ ≤ (K : ℝ) ^ 2 := qK_le s K
    have hk2 := hK2 k hk
    have hk0 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
    have : g k ^ 2 ≤ (K : ℝ) ^ 4 := by
      simp only [g]
      have h3 : |(k : ℝ) ^ 2 - μ| ≤ (K : ℝ) ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc ((k : ℝ) ^ 2 - μ) ^ 2 = |(k : ℝ) ^ 2 - μ| ^ 2 := (sq_abs _).symm
        _ ≤ ((K : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ = (K : ℝ) ^ 4 := by ring
    calc q k * g k ^ 2 ≤ q k * (K : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = (K : ℝ) ^ 4 * Real.exp (-s * (k : ℝ) ^ 2) := by ring
  -- the second moment identity
  have hmom2 := sum_piFinset_prod_mul_sq T q g hg n
  have hsumZ : ∑ x ∈ box, ∏ i, q (x i) = Z ^ n := by
    rw [hbox, ← prod_univ_sum, prod_const, card_univ, Fintype.card_fin, hZ, thetaK]
  -- the good set
  set d : (Fin n → ℤ) → ℝ := fun x => ∑ i, g (x i) with hd
  set A := box.filter fun x => d x ^ 2 < (η * n) ^ 2 with hA
  have hdx : ∀ x : Fin n → ℤ, d x = ∑ i, ((x i : ℝ)) ^ 2 - n * μ := by
    intro x; simp [d, g, sum_sub_distrib]
  have hqx : ∀ x : Fin n → ℤ, ∏ i, q (x i) = Real.exp (-s * ∑ i, ((x i : ℝ)) ^ 2) := by
    intro x; rw [mul_sum, Real.exp_sum]
  -- step 1: A ⊆ ball
  have hA_le : (A.card : ℝ) ≤ ballCount n R := by
    rw [ballCount]
    norm_cast
    apply card_le_card
    intro x hx
    rw [hA, mem_filter, hbox, Fintype.mem_piFinset] at hx
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · intro i
      have := hx.1 i
      rw [hT, mem_Icc] at this
      rw [mem_Icc]; constructor <;> omega
    · have h1 : d x < η * n := by
        have := abs_lt_of_sq_lt_sq' hx.2 (by positivity)
        exact this.2
      rw [hdx] at h1
      have h2 : ((∑ i, x i ^ 2 : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast h2
  -- step 2: weights are small on A
  have hA_w : Real.exp (s * n * (μ - η)) * ∑ x ∈ A, ∏ i, q (x i) ≤ A.card := by
    rw [mul_sum, card_eq_sum_ones, Nat.cast_sum]
    apply sum_le_sum
    intro x hx
    rw [hA, mem_filter] at hx
    have h1 : -(η * n) < d x := (abs_lt_of_sq_lt_sq' hx.2 (by positivity)).1
    rw [hdx] at h1
    rw [hqx, ← Real.exp_add, Nat.cast_one]
    apply Real.exp_le_one_iff.mpr
    nlinarith
  -- step 3: Chebyshev
  have hA_mass : Z ^ n * (1 - (K : ℝ) ^ 4 / (η ^ 2 * n)) ≤ ∑ x ∈ A, ∏ i, q (x i) := by
    have hsplit := sum_filter_add_sum_filter_not box (fun x => d x ^ 2 < (η * n) ^ 2)
      (fun x => ∏ i, q (x i))
    have hbad : ∑ x ∈ box.filter (fun x => ¬ d x ^ 2 < (η * n) ^ 2), ∏ i, q (x i) ≤
        n * ((K : ℝ) ^ 4 * Z) * Z ^ (n - 1) / (η * n) ^ 2 := by
      have hηn : 0 < (η * n) ^ 2 := by positivity
      calc ∑ x ∈ box.filter (fun x => ¬ d x ^ 2 < (η * n) ^ 2), ∏ i, q (x i)
          ≤ ∑ x ∈ box.filter (fun x => ¬ d x ^ 2 < (η * n) ^ 2),
              (∏ i, q (x i)) * d x ^ 2 / (η * n) ^ 2 := by
            apply sum_le_sum
            intro x hx
            rw [mem_filter, not_lt] at hx
            rw [le_div_iff₀ hηn]
            exact mul_le_mul_of_nonneg_left hx.2 (prod_nonneg fun i _ => (Real.exp_pos _).le)
        _ ≤ ∑ x ∈ box, (∏ i, q (x i)) * d x ^ 2 / (η * n) ^ 2 := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro x _ _
            have := prod_nonneg fun i (_ : i ∈ univ) => (Real.exp_pos (-s * ((x i : ℤ) : ℝ) ^ 2)).le
            positivity
        _ = n * (∑ k ∈ T, q k * g k ^ 2) * Z ^ (n - 1) / (η * n) ^ 2 := by
            rw [← sum_div, hmom2, hZ, thetaK]
        _ ≤ n * ((K : ℝ) ^ 4 * Z) * Z ^ (n - 1) / (η * n) ^ 2 := by
            gcongr
    have hZn : Z * Z ^ (n - 1) = Z ^ n := by
      rw [← pow_succ']; congr 1; omega
    have : n * ((K : ℝ) ^ 4 * Z) * Z ^ (n - 1) / (η * n) ^ 2 =
        Z ^ n * ((K : ℝ) ^ 4 / (η ^ 2 * n)) := by
      rw [← hZn]; field_simp
    rw [this] at hbad
    rw [hsumZ] at hsplit
    nlinarith
  calc Real.exp (s * n * (qK s K - η)) * thetaK s K ^ n * (1 - (K : ℝ) ^ 4 / (η ^ 2 * n))
      = Real.exp (s * n * (μ - η)) * (Z ^ n * (1 - (K : ℝ) ^ 4 / (η ^ 2 * n))) := by ring
    _ ≤ Real.exp (s * n * (μ - η)) * ∑ x ∈ A, ∏ i, q (x i) :=
        mul_le_mul_of_nonneg_left hA_mass (Real.exp_pos _).le
    _ ≤ A.card := hA_w
    _ ≤ ballCount n R := hA_le

theorem one_le_ballCount (n R : ℕ) : 1 ≤ ballCount n R := by
  rw [ballCount, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  refine ⟨0, ?_⟩
  simp

/-- Note 19 L1 with the full theta function: `S_n(R) ≤ e^{sR} θ(s)^n` for `s > 0`. -/
theorem ballCount_le_theta (n R : ℕ) {s : ℝ} (hs : 0 < s) :
    (ballCount n R : ℝ) ≤ Real.exp (s * R) * theta s ^ n := by
  refine (ballCount_le n R hs.le).trans ?_
  gcongr
  exact thetaK_le_theta hs R

theorem fOmega_nonneg {ω s : ℝ} (hω : 0 < ω) (hs : 0 < s) : 0 ≤ fOmega ω s := by
  have h1 : 0 ≤ Real.logb 2 (theta s) := Real.logb_nonneg (by norm_num) (one_le_theta hs)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 ≤ s * ω / Real.log 2 := by positivity
  rw [fOmega]; linarith

theorem cOmega_le_fOmega {ω s : ℝ} (hω : 0 < ω) (hs : 0 < s) : cOmega ω ≤ fOmega ω s := by
  rw [cOmega]
  exact ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact fOmega_nonneg hω t.2⟩ (⟨s, hs⟩ : Set.Ioi (0 : ℝ))

/-- Note 19 L3: `c` is concave on `(0, ∞)` (an infimum of functions affine in `ω`). -/
theorem concaveOn_cOmega : ConcaveOn ℝ (Set.Ioi 0) cOmega := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hxy : 0 < a * x + b * y := by
    rcases ha.lt_or_eq with ha' | ha'
    · have := mul_pos ha' (Set.mem_Ioi.mp hx); nlinarith [mul_nonneg hb (le_of_lt (Set.mem_Ioi.mp hy))]
    · subst ha'; simp at hab; subst hab; simpa using hy
  rw [cOmega]
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  refine le_ciInf fun s => ?_
  have h1 := cOmega_le_fOmega (Set.mem_Ioi.mp hx) s.2
  have h2 := cOmega_le_fOmega (Set.mem_Ioi.mp hy) s.2
  have haff : fOmega (a * x + b * y) s = a * fOmega x s + b * fOmega y s := by
    simp only [fOmega]
    have hb' : b = 1 - a := by linarith
    subst hb'; field_simp; ring
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Note 19 L3: `c` is continuous on `(0, ∞)`. -/
theorem continuousOn_cOmega : ContinuousOn cOmega (Set.Ioi 0) :=
  concaveOn_cOmega.continuousOn isOpen_Ioi

/-- Note 19 L3: `c` is monotone on `(0, ∞)`. -/
theorem cOmega_mono {ω₁ ω₂ : ℝ} (h1 : 0 < ω₁) (h12 : ω₁ ≤ ω₂) : cOmega ω₁ ≤ cOmega ω₂ := by
  rw [cOmega]
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  refine le_ciInf fun s => (cOmega_le_fOmega h1 s.2).trans ?_
  simp only [fOmega]
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have : (s : ℝ) * ω₁ ≤ s * ω₂ := mul_le_mul_of_nonneg_left h12 (le_of_lt s.2)
  gcongr
theorem log_two_mul_fOmega (ω s : ℝ) :
    Real.log 2 * fOmega ω s = Real.log (theta s) + s * ω := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [fOmega, Real.logb]; field_simp

/-- `Q_K(s₀) ≥ ω` at `s₀ = 1/L²` for all `K ≥ L`, `L = 6m+3`, `m² ≥ 2ω` (note 19 L2: the Gibbs
mean is large for small `s`, here uniformly in the truncation). -/
theorem qK_ge_of_small {ω : ℝ} (m : ℕ) (hm : 2 * ω ≤ (m : ℝ) ^ 2) (K : ℕ) (hK : 6 * m + 3 ≤ K) :
    ω ≤ qK (1 / ((6 * m + 3 : ℕ) : ℝ) ^ 2) K := by
  set L : ℕ := 6 * m + 3 with hL
  set s₀ : ℝ := 1 / (L : ℝ) ^ 2 with hs₀
  have hLpos : (0 : ℝ) < L := by positivity
  -- θ_K(s₀) ≥ (2L+1)/3
  have hθ : (2 * (L : ℝ) + 1) / 3 ≤ thetaK s₀ K := by
    have hsub : Icc (-(L : ℤ)) L ⊆ Icc (-(K : ℤ)) K := by
      intro k hk; rw [mem_Icc] at hk ⊢; constructor <;> omega
    have h1 : ∑ k ∈ Icc (-(L : ℤ)) L, Real.exp (-s₀ * (k : ℝ) ^ 2) ≤ thetaK s₀ K :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    have h2 : ∑ k ∈ Icc (-(L : ℤ)) L, (1 / 3 : ℝ) ≤
        ∑ k ∈ Icc (-(L : ℤ)) L, Real.exp (-s₀ * (k : ℝ) ^ 2) := by
      apply sum_le_sum
      intro k hk
      rw [mem_Icc] at hk
      have hk2 : (k : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
        have a1 : ((-(L : ℤ) : ℤ) : ℝ) ≤ k := by exact_mod_cast hk.1
        have a2 : (k : ℝ) ≤ (L : ℤ) := by exact_mod_cast hk.2
        push_cast at a1 a2; nlinarith
      have h3 : -1 ≤ -s₀ * (k : ℝ) ^ 2 := by
        rw [hs₀, neg_mul, neg_le_neg_iff, one_div, inv_mul_le_iff₀ (by positivity)]; linarith
      have h4 : Real.exp (-1) ≥ 1 / 3 := by
        rw [Real.exp_neg, ge_iff_le, one_div]
        apply inv_anti₀ (Real.exp_pos 1)
        linarith [Real.exp_one_lt_d9]
      linarith [Real.exp_le_exp.mpr h3]
    have hc : ((Icc (-(L : ℤ)) L).card : ℝ) = 2 * L + 1 := by
      rw [Int.card_Icc]
      rw [show ((L : ℤ) + 1 - -(L : ℤ)) = ((2 * L + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
      push_cast; ring
    rw [sum_const, nsmul_eq_mul, hc] at h2
    linarith
  -- momK ≥ m² θ_K - m² (2m+1)
  have hmom : (m : ℝ) ^ 2 * thetaK s₀ K ≤ momK s₀ K + (m : ℝ) ^ 2 * (2 * m + 1) := by
    have hpt : ∀ k ∈ Icc (-(K : ℤ)) K, (m : ℝ) ^ 2 * Real.exp (-s₀ * (k : ℝ) ^ 2) ≤
        (k : ℝ) ^ 2 * Real.exp (-s₀ * (k : ℝ) ^ 2) +
          (m : ℝ) ^ 2 * (if k ∈ Icc (-(m : ℤ)) m then 1 else 0) := by
      intro k _
      split_ifs with h
      · have : Real.exp (-s₀ * (k : ℝ) ^ 2) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have : 0 ≤ s₀ := by positivity
          nlinarith [sq_nonneg (k : ℝ)]
        nlinarith [sq_nonneg (k : ℝ), Real.exp_pos (-s₀ * (k : ℝ) ^ 2), sq_nonneg (m : ℝ)]
      · rw [mem_Icc, not_and_or] at h
        have : (m : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
          rcases h with h | h
          · have : (k : ℝ) ≤ -(m : ℝ) := by
              have : k ≤ -(m : ℤ) := by omega
              exact_mod_cast this
            nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
          · have : (m : ℝ) ≤ (k : ℝ) := by
              have : (m : ℤ) ≤ k := by omega
              exact_mod_cast this
            nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        nlinarith [Real.exp_pos (-s₀ * (k : ℝ) ^ 2)]
    have hs := sum_le_sum hpt
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at hs
    have hind : ∑ k ∈ Icc (-(K : ℤ)) K, (if k ∈ Icc (-(m : ℤ)) m then (1 : ℝ) else 0) ≤
        2 * m + 1 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have h1 : ((Icc (-(K : ℤ)) K).filter fun k => k ∈ Icc (-(m : ℤ)) m).card ≤
          (Icc (-(m : ℤ)) m).card := card_le_card fun k hk => (mem_filter.mp hk).2
      have h2 : ((Icc (-(m : ℤ)) m).card : ℝ) = 2 * m + 1 := by
        rw [Int.card_Icc]
        rw [show ((m : ℤ) + 1 - -(m : ℤ)) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
        push_cast; ring
      calc _ ≤ ((Icc (-(m : ℤ)) m).card : ℝ) := by exact_mod_cast h1
        _ = _ := h2
    rw [thetaK, momK]
    nlinarith [sq_nonneg (m : ℝ)]
  rw [qK, le_div_iff₀ (thetaK_pos _ _)]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hLm : (L : ℝ) = 6 * m + 3 := by rw [hL]; push_cast; ring
  rw [hLm] at hθ
  nlinarith

theorem qK_le_of_large (K : ℕ) {S : ℝ} (hS : 0 < S) :
    qK S K ≤ (2 * K + 1) * (K : ℝ) ^ 2 / S := by
  have h1 : qK S K ≤ momK S K := by
    rw [qK]; exact div_le_self (momK_nonneg S K) (one_le_thetaK S K)
  have h2 : momK S K ≤ ∑ _k ∈ Icc (-(K : ℤ)) K, (K : ℝ) ^ 2 * Real.exp (-S) := by
    apply sum_le_sum
    intro k hk
    rw [mem_Icc] at hk
    have hk2 : (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
      have a1 : ((-(K : ℤ) : ℤ) : ℝ) ≤ k := by exact_mod_cast hk.1
      have a2 : (k : ℝ) ≤ (K : ℤ) := by exact_mod_cast hk.2
      push_cast at a1 a2; nlinarith
    by_cases hk0 : k = 0
    · subst hk0; simp; positivity
    · have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ k ^ 2 := by nlinarith [sq_pos_of_ne_zero hk0]
        exact_mod_cast this
      have he : Real.exp (-S * (k : ℝ) ^ 2) ≤ Real.exp (-S) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul hk2 he (Real.exp_pos _).le (sq_nonneg _)
  have hc : ((Icc (-(K : ℤ)) K).card : ℝ) = 2 * K + 1 := by
    rw [Int.card_Icc]
    rw [show ((K : ℤ) + 1 - -(K : ℤ)) = ((2 * K + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [sum_const, nsmul_eq_mul, hc] at h2
  have h3 : Real.exp (-S) ≤ 1 / S := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ hS
    linarith [Real.add_one_le_exp S]
  calc qK S K ≤ (2 * K + 1) * ((K : ℝ) ^ 2 * Real.exp (-S)) := h1.trans h2
    _ ≤ (2 * K + 1) * ((K : ℝ) ^ 2 * (1 / S)) := by gcongr
    _ = _ := by ring

theorem continuous_qK (K : ℕ) : Continuous fun s => qK s K := by
  unfold qK momK thetaK
  exact Continuous.div (by fun_prop) (by fun_prop) fun s => (thetaK_pos s K).ne'

/-- Note 19 L2/L6 (saddle point, truncated): for `ω > 0` and `ε > 0` there are `s > 0` and `K` with
`Q_K(s) < ω` and `H(G_{s,K}) = log θ_K(s) + s Q_K(s) ≥ ln 2 · c(ω) - ε` (nats). -/
theorem exists_saddle {ω : ℝ} (hω : 0 < ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∃ K : ℕ, qK s K < ω ∧
      Real.log 2 * cOmega ω - ε ≤ Real.log (thetaK s K) + s * qK s K := by
  -- m with m² ≥ 2ω
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * ω ≤ (m : ℝ) ^ 2 := by
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * ω)
    refine ⟨m + 1, ?_⟩
    have : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    push_cast; linarith
  set L : ℕ := 6 * m + 3
  set s₀ : ℝ := 1 / ((L : ℕ) : ℝ) ^ 2 with hs₀
  have hs₀pos : 0 < s₀ := by positivity
  -- K with small tail at s₀
  obtain ⟨K, hKL, hKtail⟩ : ∃ K : ℕ, L ≤ K ∧ theta s₀ - thetaK s₀ K ≤ ε / 3 := by
    have ht := tendsto_thetaK hs₀pos
    have hev := (ht.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))).and
      (Filter.eventually_ge_atTop L)
    obtain ⟨K, hK⟩ := hev.exists
    refine ⟨K, hK.2, ?_⟩
    have := hK.1
    rw [Real.dist_eq] at this
    linarith [abs_lt.mp this]
  have hq0 : ω ≤ qK s₀ K := qK_ge_of_small m hm K hKL
  -- S with Q_K(S) ≤ ω/2
  set S : ℝ := s₀ + 2 * ((2 * K + 1) * (K : ℝ) ^ 2) / ω with hS
  have hKnn : (0 : ℝ) ≤ (2 * K + 1) * (K : ℝ) ^ 2 := by positivity
  have hsS : s₀ ≤ S := by
    have : 0 ≤ 2 * ((2 * K + 1) * (K : ℝ) ^ 2) / ω := by positivity
    linarith
  have hSpos : 0 < S := hs₀pos.trans_le hsS
  have hqS : qK S K ≤ ω / 2 := by
    refine (qK_le_of_large K hSpos).trans ?_
    rw [div_le_iff₀ hSpos]
    have : 2 * ((2 * K + 1) * (K : ℝ) ^ 2) / ω * (ω / 2) = (2 * K + 1) * (K : ℝ) ^ 2 := by
      field_simp
    nlinarith
  -- target level ω'
  set τ : ℝ := min (ω / 2) (ε / (3 * S)) with hτ
  have hτpos : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : τ ≤ ω / 2 := min_le_left _ _
  have hτ2 : τ ≤ ε / (3 * S) := min_le_right _ _
  -- IVT
  obtain ⟨s, hsI, hsq⟩ : ∃ s ∈ Set.Icc s₀ S, qK s K = ω - τ := by
    have := intermediate_value_Icc' hsS (continuous_qK K).continuousOn
    exact this ⟨by linarith, by linarith⟩
  have hspos : 0 < s := hs₀pos.trans_le hsI.1
  refine ⟨s, hspos, K, by rw [hsq]; linarith, ?_⟩
  -- compare with f_ω(s)
  have hc : Real.log 2 * cOmega ω ≤ Real.log (theta s) + s * ω := by
    rw [← log_two_mul_fOmega]
    exact mul_le_mul_of_nonneg_left (cOmega_le_fOmega hω hspos) (Real.log_pos (by norm_num)).le
  have htail : Real.log (theta s) - Real.log (thetaK s K) ≤ ε / 3 := by
    have hθK := thetaK_pos s K
    have h1 : Real.log (theta s) - Real.log (thetaK s K) ≤ theta s / thetaK s K - 1 := by
      rw [← Real.log_div (by linarith [one_le_theta hspos]) hθK.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (by linarith [one_le_theta hspos]) hθK)
    have h2 : theta s / thetaK s K - 1 ≤ theta s - thetaK s K := by
      have hle := thetaK_le_theta hspos K
      rw [div_sub_one hθK.ne', div_le_iff₀ hθK]
      nlinarith [one_le_thetaK s K]
    linarith [theta_sub_thetaK_le hs₀pos hsI.1 K]
  have hsτ : s * τ ≤ ε / 3 := by
    calc s * τ ≤ S * (ε / (3 * S)) :=
          mul_le_mul hsI.2 hτ2 hτpos.le hSpos.le
      _ = ε / 3 := by field_simp
  rw [hsq]
  nlinarith

/-! ### CJLOSS lattice (note 08 §0) -/

/-- CJLOSS basis in `ℤ^n × ℤ`: `b_i = (2 e_i, N a_i)`, `b_0 = (1,…,1, N T)`. -/
def cjBasis {n : ℕ} (a : Fin n → ℤ) (N T : ℤ) : Fin n ⊕ Unit → (Fin n → ℤ) × ℤ
  | .inl i => (Pi.single i 2, N * a i)
  | .inr _ => (fun _ => 1, N * T)

def cjLattice {n : ℕ} (a : Fin n → ℤ) (N T : ℤ) : Submodule ℤ ((Fin n → ℤ) × ℤ) :=
  Submodule.span ℤ (Set.range (cjBasis a N T))

/-- Note 08 Step 1 / W2: a relation gives `(2y, 0) ∈ L`. -/
theorem relation_mem_cjLattice {n : ℕ} (a : Fin n → ℤ) (N T : ℤ) (y : Fin n → ℤ)
    (hy : ∑ i, y i * a i = 0) : ((2 : ℤ) • y, (0 : ℤ)) ∈ cjLattice a N T := by
  rw [cjLattice, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨Sum.elim y (fun _ => 0), ?_⟩
  rw [Fintype.sum_sum_type]
  ext j
  · simp [cjBasis, Prod.fst_sum, Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, Pi.single_apply]
    ring
  · have h2 : ∑ i, y i * (N * a i) = N * ∑ i, y i * a i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have h3 : N * ∑ i, y i * a i = 0 := by rw [hy, mul_zero]
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Sum.elim_inl,
      Sum.elim_inr, cjBasis, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [h2, h3]

/-- `v* = (2x* - 1, 0)`. -/
def cjTarget {n : ℕ} (xs : Fin n → ℤ) : (Fin n → ℤ) × ℤ := (fun i => 2 * xs i - 1, 0)

/-- Note 08 Step 1: `(2y, 0) ≠ ±v*` by parity (needs `n ≥ 1`). -/
theorem cj_relation_ne_target {n : ℕ} (hn : 0 < n) (xs y : Fin n → ℤ) :
    ((2 : ℤ) • y, (0 : ℤ)) ≠ cjTarget xs ∧ ((2 : ℤ) • y, (0 : ℤ)) ≠ -cjTarget xs := by
  have i : Fin n := ⟨0, hn⟩
  constructor
  · intro h
    have := congrFun (congrArg Prod.fst h) i
    simp [cjTarget] at this; omega
  · intro h
    have := congrFun (congrArg Prod.fst h) i
    simp [cjTarget] at this; omega

end Lattices

section CorollaryR1

/-- An abstract refutation system for subset-sum instances `a·x = T` (`x ∈ {0,1}^n`):
a type of refutations and a size function. Res(lin_Q) is one instance (not formalized here). -/
structure RefutationSystem where
  Refutation : ∀ {n : ℕ}, (Fin n → ℕ) → ℚ → Type
  size : ∀ {n : ℕ} {a : Fin n → ℕ} {T : ℚ}, Refutation a T → ℕ

/-- Hypothesis (Part–Tzameret, arXiv 1806.09383v2, Thm 20 with Lemma 21, as used in note 12
Theorem R(i)): every refutation `π` of an unattainable `a·x = T` has
`C·n·|π|³ ≥ 2^n / (M(a)·3^{n/2})`. -/
def PTBound (P : RefutationSystem) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ) (T : ℚ), (∀ x, (subsetSum a x : ℚ) ≠ T) →
    ∀ π : P.Refutation a T,
      (2 : ℝ) ^ n / ((maxFiber a : ℝ) * (3 : ℝ) ^ ((n : ℝ) / 2)) ≤ C * n * (P.size π : ℝ) ^ 3

/-- `c₀ = 1 - ½ log₂ 3 ≈ 0.2075`. -/
noncomputable def c0PT : ℝ := 1 - Real.logb 2 3 / 2

theorem two_rpow_c0PT (n : ℝ) : (2 : ℝ) ^ (c0PT * n) = 2 ^ n / 3 ^ (n / 2) := by
  have h3 : (2 : ℝ) ^ (Real.logb 2 3 * (n / 2)) = 3 ^ (n / 2) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  rw [← h3, ← Real.rpow_sub (by norm_num), c0PT]
  ring_nf

open Classical in
/-- Note 15, Corollary R1, conditional on the PT bound and on Theorem F(d) at `b = n`, `δ = 0`:
with probability `≥ 1 - 2^{-n-√(2n)}` over `a ∈ {0..2^n-1}^n`, for every unattainable `T`,
every refutation has size `≥ (2^{c₀n - √(2n) - 2}/(Cn))^{1/3}`. -/
theorem corollaryR1_of_PT (P : RefutationSystem) (C : ℝ) (hC : 0 < C) (hPT : PTBound P C)
    (n : ℕ) (hn : 1 ≤ n) (hF : FiberTailD n n 0) :
    (((cube n n).filter fun a => ¬ ∀ T : ℚ, (∀ x, (subsetSum a x : ℚ) ≠ T) →
        ∀ π : P.Refutation a T,
          ((2 : ℝ) ^ (c0PT * n - √(2 * n) - 2) / (C * n)) ^ ((1 : ℝ) / 3) ≤ P.size π).card : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ) - √(2 * n)) * ((2 : ℝ) ^ n) ^ n := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hF
  intro a ha
  rw [mem_filter] at ha ⊢
  refine ⟨ha.1, ?_⟩
  by_contra hlt
  push Not at hlt
  apply ha.2
  intro T hT π
  have hM1 : (1 : ℝ) ≤ maxFiber a := by exact_mod_cast one_le_maxFiber a
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have hkey : (2 : ℝ) ^ (c0PT * n - √(2 * n) - 2) ≤ C * n * (P.size π : ℝ) ^ 3 := by
    refine le_trans ?_ (hPT n a T hT π)
    rw [show c0PT * n - √(2 * n) - 2 = c0PT * n - (√(2 * n) + 2) by ring,
      Real.rpow_sub (by norm_num), two_rpow_c0PT, div_div, mul_comm, Real.rpow_natCast]
    apply div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 ^ n)
      (mul_pos (by linarith) h3pos)
    apply mul_le_mul_of_nonneg_right _ h3pos.le
    simpa using hlt.le
  have hX : (2 : ℝ) ^ (c0PT * n - √(2 * n) - 2) / (C * n) ≤ (P.size π : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc ((2 : ℝ) ^ (c0PT * n - √(2 * n) - 2) / (C * n)) ^ ((1 : ℝ) / 3)
      ≤ ((P.size π : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hX (by norm_num)
    _ = P.size π := by
        rw [show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

end CorollaryR1

section Pinsker

/-! Note 19, step A9′(iii): log-sum and Pinsker inequalities (nats). -/

open Real

lemma binary_aux_deriv (x t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun t => x * Real.log x - x * Real.log t + (1 - x) * Real.log (1 - x)
      - (1 - x) * Real.log (1 - t) - 2 * (x - t) ^ 2)
      ((t - x) * (1 / (t * (1 - t)) - 4)) t := by
  have h1 : HasDerivAt (fun t => x * Real.log t) (x * t⁻¹) t :=
    (Real.hasDerivAt_log ht0.ne').const_mul x
  have h2 : HasDerivAt (fun t => (1 - x) * Real.log (1 - t)) ((1 - x) * (-1 / (1 - t))) t := by
    have := ((hasDerivAt_id t).const_sub 1).log (by simp; linarith)
    simpa using this.const_mul (1 - x)
  have h3 : HasDerivAt (fun t => 2 * (x - t) ^ 2) (2 * (2 * (x - t) * (-1))) t := by
    have := (((hasDerivAt_id t).const_sub x).pow 2).const_mul 2
    convert this using 1
    all_goals (try funext s); (try simp only [id, Pi.pow_apply]); (try norm_num)
  have := ((((hasDerivAt_const t (x * Real.log x)).sub h1).add
    (hasDerivAt_const t ((1 - x) * Real.log (1 - x)))).sub h2).sub h3
  convert this using 1
  have : 1 - t ≠ 0 := by linarith
  field_simp
  ring

/-- Binary Pinsker inequality in nats (note 19, step A9′(iii)). -/
theorem binary_pinsker {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y < 1) :
    2 * (x - y) ^ 2 ≤ x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y)) := by
  set g : ℝ → ℝ := fun t => x * Real.log x - x * Real.log t + (1 - x) * Real.log (1 - x)
      - (1 - x) * Real.log (1 - t) - 2 * (x - t) ^ 2 with hg
  have hgx : g x = 0 := by simp [g]
  have hgy : g y = x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y))
      - 2 * (x - y) ^ 2 := by
    have e1 : x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
      rcases hx0.eq_or_lt with h | h
      · subst h; simp
      · rw [Real.log_div h.ne' hy0.ne']; ring
    have e2 : (1 - x) * Real.log ((1 - x) / (1 - y)) =
        (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - y) := by
      rcases hx1.eq_or_lt with h | h
      · subst h; simp
      · rw [Real.log_div (by linarith) (by linarith)]; ring
    simp only [g]; rw [e1, e2]; ring
  have hq : ∀ t : ℝ, 0 < t → t < 1 → 1 / (t * (1 - t)) - 4 ≥ 0 := by
    intro t ht0 ht1
    have hp : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    rw [ge_iff_le, sub_nonneg, le_div_iff₀ hp]
    nlinarith [sq_nonneg (2 * t - 1)]
  suffices 0 ≤ g y by linarith
  rcases le_or_gt x y with hxy | hxy
  · -- monotone on [x, y]
    have hmono : MonotoneOn g (Set.Icc x y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
      · have c1 : ContinuousOn (fun t => x * Real.log t) (Set.Icc x y) := by
          rcases hx0.eq_or_lt with h | h
          · subst h; simp only [zero_mul]; exact continuousOn_const
          · exact continuousOn_const.mul (Real.continuousOn_log.mono
              (fun t ht => by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
                              exact (lt_of_lt_of_le h ht.1).ne'))
        have c2 : ContinuousOn (fun t => (1 - x) * Real.log (1 - t)) (Set.Icc x y) := by
          apply continuousOn_const.mul
          apply ContinuousOn.log (by fun_prop)
          intro t ht; linarith [ht.2]
        have c3 : ContinuousOn (fun t : ℝ => 2 * (x - t) ^ 2) (Set.Icc x y) := by fun_prop
        exact ((((continuousOn_const.sub c1).add continuousOn_const).sub c2).sub c3)
      · rw [interior_Icc]
        intro t ht
        exact (binary_aux_deriv x t (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(binary_aux_deriv x t (by linarith [ht.1]) (by linarith [ht.2])).deriv]
        exact mul_nonneg (by linarith [ht.1]) (hq t (by linarith [ht.1]) (by linarith [ht.2]))
    have := hmono ⟨le_refl x, hxy⟩ ⟨hxy, le_refl y⟩ hxy
    linarith
  · -- antitone on [y, x]
    have hanti : AntitoneOn g (Set.Icc y x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc y x)
      · have c1 : ContinuousOn (fun t => x * Real.log t) (Set.Icc y x) := by
          exact continuousOn_const.mul (Real.continuousOn_log.mono
              (fun t ht => by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
                              exact (lt_of_lt_of_le hy0 ht.1).ne'))
        have c2 : ContinuousOn (fun t => (1 - x) * Real.log (1 - t)) (Set.Icc y x) := by
          rcases hx1.eq_or_lt with h | h
          · subst h; simp only [sub_self, zero_mul]; exact continuousOn_const
          · apply continuousOn_const.mul
            apply ContinuousOn.log (by fun_prop)
            intro t ht; linarith [ht.2]
        have c3 : ContinuousOn (fun t : ℝ => 2 * (x - t) ^ 2) (Set.Icc y x) := by fun_prop
        exact ((((continuousOn_const.sub c1).add continuousOn_const).sub c2).sub c3)
      · rw [interior_Icc]
        intro t ht
        exact (binary_aux_deriv x t (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(binary_aux_deriv x t (by linarith [ht.1]) (by linarith [ht.2])).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2])
          (hq t (by linarith [ht.1]) (by linarith [ht.2]))
    have := hanti ⟨le_refl y, hxy.le⟩ ⟨hxy.le, le_refl x⟩ hxy.le
    linarith

lemma log_sum_pointwise {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    a * Real.log c + a - b * c ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp; positivity
  · have ht : 0 < a / (b * c) := by positivity
    have key := Real.one_sub_inv_le_log_of_pos ht
    have e : Real.log (a / b) = Real.log c + Real.log (a / (b * c)) := by
      rw [← Real.log_mul hc.ne' ht.ne']
      congr 1
      field_simp
    rw [e, inv_div] at *
    have : a * (1 - b * c / a) = a - b * c := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left key h.le]

/-- Log-sum inequality (two-sided form needed for Pinsker). -/
theorem log_sum_inequality {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ s, a i with hA
  set B := ∑ i ∈ s, b i with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg ha
  rcases hA0.eq_or_lt with h0 | hApos
  · have hz : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp h0.symm
    rw [← h0]
    simp only [zero_mul]
    apply le_of_eq
    symm
    apply Finset.sum_eq_zero
    intro i hi
    simp [hz i hi]
  · have hne : s.Nonempty := by
      by_contra hs
      rw [Finset.not_nonempty_iff_eq_empty] at hs
      simp [A, hs] at hApos
    have hBpos : 0 < B := Finset.sum_pos hb hne
    have hc : 0 < A / B := div_pos hApos hBpos
    have hpt : ∀ i ∈ s, a i * Real.log (A / B) + a i - b i * (A / B) ≤
        a i * Real.log (a i / b i) := fun i hi => log_sum_pointwise (ha i hi) (hb i hi) hc
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← hA, ← hB] at hsum
    have : B * (A / B) = A := by field_simp
    linarith

/-- Pinsker's inequality in nats for finitely supported distributions with q > 0. -/
theorem pinsker {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    (∑ i, |p i - q i|) ^ 2 / 2 ≤ ∑ i, p i * Real.log (p i / q i) := by
  classical
  set A := (Finset.univ : Finset ι).filter (fun i => q i < p i) with hAdef
  set N := (Finset.univ : Finset ι).filter (fun i => ¬ q i < p i) with hNdef
  set P := ∑ i ∈ A, p i
  set Q := ∑ i ∈ A, q i
  have hPN : ∑ i ∈ N, p i = 1 - P := by
    rw [← hp1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i < p i)]; ring
  have hQN : ∑ i ∈ N, q i = 1 - Q := by
    rw [← hq1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i < p i)]; ring
  have habs : ∑ i, |p i - q i| = 2 * (P - Q) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i < p i)]
    have e1 : ∑ i ∈ A, |p i - q i| = P - Q := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hAdef, Finset.mem_filter] at hi
      exact abs_of_pos (by linarith [hi.2])
    have e2 : ∑ i ∈ N, |p i - q i| = (1 - Q) - (1 - P) := by
      rw [← hPN, ← hQN, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hNdef, Finset.mem_filter] at hi
      rw [abs_of_nonpos (by linarith [not_lt.mp hi.2])]; ring
    rw [e1, e2]; ring
  have hKL : ∑ i, p i * Real.log (p i / q i) =
      ∑ i ∈ A, p i * Real.log (p i / q i) + ∑ i ∈ N, p i * Real.log (p i / q i) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i < p i) _).symm
  have lsA := log_sum_inequality A p q (fun i _ => hp i) (fun i _ => hq i)
  have lsN := log_sum_inequality N p q (fun i _ => hp i) (fun i _ => hq i)
  rw [hPN, hQN] at lsN
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun i _ => hp i)
  have hP1 : P ≤ 1 := by
    have : 0 ≤ ∑ i ∈ N, p i := Finset.sum_nonneg (fun i _ => hp i)
    linarith
  rw [habs, hKL]
  by_cases hAe : A.Nonempty
  · by_cases hNe : N.Nonempty
    · have hQ0 : 0 < Q := Finset.sum_pos (fun i _ => hq i) hAe
      have hQ1 : Q < 1 := by
        have : 0 < ∑ i ∈ N, q i := Finset.sum_pos (fun i _ => hq i) hNe
        linarith
      have bp := binary_pinsker hP0 hP1 hQ0 hQ1
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hNe
      have hP : P = 1 := by
        have : ∑ i ∈ N, p i = 0 := by rw [hNe]; simp
        linarith
      have hQ : Q = 1 := by
        have : ∑ i ∈ N, q i = 0 := by rw [hNe]; simp
        linarith
      have hN0 : ∑ i ∈ N, p i * Real.log (p i / q i) = 0 := by rw [hNe]; simp
      have hz : P * Real.log (P / Q) = 0 := by rw [hP, hQ]; simp
      rw [hN0, hP, hQ]
      norm_num
      linarith [lsA, hz]
  · rw [Finset.not_nonempty_iff_eq_empty] at hAe
    have hP : P = 0 := by simp [P, hAe]
    have hQ : Q = 0 := by simp [Q, hAe]
    have hA0 : ∑ i ∈ A, p i * Real.log (p i / q i) = 0 := by rw [hAe]; simp
    have hz : (1 - P) * Real.log ((1 - P) / (1 - Q)) = 0 := by rw [hP, hQ]; simp
    rw [hA0, hP, hQ]
    norm_num
    linarith [lsN, hz]

end Pinsker

section BoxLLT

/-- `P(Σ_i w_i (u_i - 1/2) ∈ [-1/2,1/2]^k)` for `u` uniform on `[0,1]^m` (note 20 §3). -/
noncomputable def boxProb {m k : ℕ} (w : Fin m → Fin k → ℤ) : ℝ :=
  (MeasureTheory.volume {u : Fin m → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ j, |∑ i, (w i j : ℝ) * (u i - 1 / 2)| ≤ 1 / 2}).toReal

/-- `Σ = (1/12) Σ_i w_i w_iᵀ`, the covariance of `Σ_i w_i (u_i - 1/2)`. -/
noncomputable def covMat {m k : ℕ} (w : Fin m → Fin k → ℤ) : Matrix (Fin k) (Fin k) ℝ :=
  (1 / 12 : ℝ) • ∑ i, Matrix.vecMulVec (fun j => (w i j : ℝ)) (fun j => (w i j : ℝ))

/-- Gaussian box value `G = (2π)^{-k/2} (det Σ)^{-1/2}`. -/
noncomputable def gaussBox {m k : ℕ} (w : Fin m → Fin k → ℤ) : ℝ :=
  (2 * Real.pi) ^ (-(k : ℝ) / 2) * (covMat w).det ^ (-(1 : ℝ) / 2)

/-! ## Note 20 leaves on `covMat`/`gaussBox` (merge: paste inside section BoxLLT, after the
definition of `gaussBox`) -/

section BoxLeavesCov

open Real

/-- Note 20, E.1: entries of `Σ = covMat w`, `Σ_{jl} = (1/12) Σ_i w_{ij} w_{il}`. -/
theorem covMat_apply {m k : ℕ} (w : Fin m → Fin k → ℤ) (j l : Fin k) :
    covMat w j l = 1 / 12 * ∑ i, (w i j : ℝ) * w i l := by
  simp [covMat, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Note 20, E.1 (bound on `G`, `k = 2`): `G ≥ (2π)^{-1} · 12/(K²n)` given `det Σ > 0`. -/
theorem gaussBox_ge_two {m n K : ℕ} (w : Fin m → Fin 2 → ℤ) (hm : m ≤ n) (hn : 0 < n)
    (hK : 0 < K) (hw : ∀ i j, |w i j| ≤ K) (hdet : 0 < (covMat w).det) :
    (2 * π)⁻¹ * (12 / ((K : ℝ) ^ 2 * n)) ≤ gaussBox w := by
  have htr : (covMat w).trace ≤ (K : ℝ) ^ 2 * n / 6 := by
    rw [Matrix.trace_fin_two, covMat_apply, covMat_apply, ← mul_add, ← Finset.sum_add_distrib]
    have h1 : ∑ i, ((w i 0 : ℝ) * w i 0 + (w i 1 : ℝ) * w i 1) ≤ ∑ _i : Fin m, 2 * (K : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        have := sq_le_of_abs_le_nat (hw i 0); have := sq_le_of_abs_le_nat (hw i 1); nlinarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
    have : (m : ℝ) * (2 * (K : ℝ) ^ 2) ≤ n * (2 * (K : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hmn (by positivity)
    nlinarith
  have hsym : covMat w 0 1 = covMat w 1 0 := by
    rw [covMat_apply, covMat_apply]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdet' := det_le_trace_sq_fin_two _ hsym
  have hA : 0 < (K : ℝ) ^ 2 * n / 12 := by positivity
  have hdetle : (covMat w).det ≤ ((K : ℝ) ^ 2 * n / 12) ^ 2 := by
    have h0 : 0 ≤ (covMat w).trace := by
      rw [Matrix.trace_fin_two, covMat_apply, covMat_apply]
      have a0 : 0 ≤ ∑ i, (w i 0 : ℝ) * w i 0 :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have a1 : 0 ≤ ∑ i, (w i 1 : ℝ) * w i 1 :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      positivity
    calc (covMat w).det ≤ ((covMat w).trace / 2) ^ 2 := hdet'
      _ ≤ ((K : ℝ) ^ 2 * n / 12) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity); linarith
  unfold gaussBox
  have e1 : (2 * π) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * π)⁻¹ := by
    rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one]
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, rpow_neg hdet.le, ← sqrt_eq_rpow]
  have hs : sqrt (covMat w).det ≤ (K : ℝ) ^ 2 * n / 12 := by
    rw [sqrt_le_left hA.le]; exact hdetle
  have hs0 : 0 < sqrt (covMat w).det := sqrt_pos.mpr hdet
  rw [show 12 / ((K : ℝ) ^ 2 * n) = ((K : ℝ) ^ 2 * n / 12)⁻¹ by field_simp]
  exact inv_anti₀ hs0 hs

/-- Note 20, E.1 (bound on `G`, `k = 1`): `G ≥ (2π)^{-1/2} (6/(K²n))^{1/2}` given `det Σ > 0`. -/
theorem gaussBox_ge_one {m n K : ℕ} (w : Fin m → Fin 1 → ℤ) (hm : m ≤ n) (hn : 0 < n)
    (hK : 0 < K) (hw : ∀ i j, |w i j| ≤ K) (hdet : 0 < (covMat w).det) :
    (2 * π) ^ (-(1 : ℝ) / 2) * (6 / ((K : ℝ) ^ 2 * n)) ^ ((1 : ℝ) / 2) ≤ gaussBox w := by
  have hd : (covMat w).det = covMat w 0 0 := Matrix.det_fin_one _
  have hle : (covMat w).det ≤ (K : ℝ) ^ 2 * n / 6 := by
    rw [hd, covMat_apply]
    have h1 : ∑ i, (w i 0 : ℝ) * w i 0 ≤ ∑ _i : Fin m, (K : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => by have := sq_le_of_abs_le_nat (hw i 0); nlinarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
    have : (m : ℝ) * (K : ℝ) ^ 2 ≤ n * (K : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hmn (by positivity)
    nlinarith [sq_nonneg (K : ℝ)]
  unfold gaussBox
  rw [show -((1 : ℕ) : ℝ) / 2 = -(1 : ℝ) / 2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, rpow_neg hdet.le, ← inv_rpow hdet.le]
  apply rpow_le_rpow (by positivity) _ (by norm_num)
  rw [show 6 / ((K : ℝ) ^ 2 * n) = ((K : ℝ) ^ 2 * n / 6)⁻¹ by field_simp]
  exact inv_anti₀ hdet hle

/-- Quadratic form of `covMat`: `ξᵀ Σ ξ = (1/12) Σ_i ⟨w_i, ξ⟩²` (`k = 2`). -/
theorem covMat_quad_two {m : ℕ} (w : Fin m → Fin 2 → ℤ) (x y : ℝ) :
    covMat w 0 0 * x ^ 2 + 2 * covMat w 0 1 * x * y + covMat w 1 1 * y ^ 2 =
      1 / 12 * ∑ i, ((w i 0 : ℝ) * x + (w i 1 : ℝ) * y) ^ 2 := by
  rw [covMat_apply, covMat_apply, covMat_apply]
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  congr 1; funext i; ring

/-- Note 20, E.1: `det Σ > 0` from the unit-class condition (`k = 2`; only the axis classes
`(1,0)` and `(0,1)` are used): `det Σ ≥ (L/12)²`. -/
theorem covMat_det_pos_two {m : ℕ} (w : Fin m → Fin 2 → ℤ) {L : ℝ} (hL : 0 < L)
    (hU : ∀ c : Fin 2 → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      L ≤ ((univ.filter fun i => w i = c).card : ℝ)) :
    0 < (covMat w).det := by
  -- each axis class gives a lower bound for the quadratic form
  have key : ∀ x y : ℝ, L / 12 * (x ^ 2 + y ^ 2) ≤
      1 / 12 * ∑ i, ((w i 0 : ℝ) * x + (w i 1 : ℝ) * y) ^ 2 := by
    intro x y
    have hc : ∀ c : Fin 2 → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
        L * ((c 0 : ℝ) * x + (c 1 : ℝ) * y) ^ 2 ≤
        ∑ i ∈ univ.filter (fun i => w i = c), ((w i 0 : ℝ) * x + (w i 1 : ℝ) * y) ^ 2 := by
      intro c hc0 hc1
      rw [sum_congr rfl (g := fun _ => ((c 0 : ℝ) * x + (c 1 : ℝ) * y) ^ 2)
        (fun i hi => by rw [(mem_filter.mp hi).2]), sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hU c hc0 hc1) (sq_nonneg _)
    have h1 := hc ![1, 0] (by decide) (by decide)
    have h2 := hc ![0, 1] (by decide) (by decide)
    simp at h1 h2
    have hdisj : Disjoint (univ.filter fun i => w i = ![1, 0])
        (univ.filter fun i => w i = ![0, 1]) := by
      rw [disjoint_filter]; intro i _ h h'; rw [h] at h'
      have := congrFun h' 0; simp at this
    have hsub := sum_le_sum_of_subset_of_nonneg (f := fun i =>
        ((w i 0 : ℝ) * x + (w i 1 : ℝ) * y) ^ 2) (subset_univ
        ((univ.filter fun i => w i = ![1, 0]) ∪ (univ.filter fun i => w i = ![0, 1])))
        (fun _ _ _ => sq_nonneg _)
    rw [sum_union hdisj] at hsub
    nlinarith
  set a := covMat w 0 0
  set b := covMat w 0 1
  set c := covMat w 1 1
  have hsym : covMat w 1 0 = b := by
    simp only [b, covMat_apply]; congr 1; exact sum_congr rfl fun i _ => mul_comm _ _
  have q : ∀ x y : ℝ, L / 12 * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 :=
    fun x y => (covMat_quad_two w x y).symm ▸ key x y
  have ha : L / 12 ≤ a := by have := q 1 0; simpa using this
  have h2 := q b (-a)
  rw [Matrix.det_fin_two, hsym]
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hpos : 0 < L / 12 * (b ^ 2 + (-a) ^ 2) := by
    have h0 : 0 < L / 12 * a ^ 2 := mul_pos (by positivity) (pow_pos (lt_of_lt_of_le (by positivity) ha) 2)
    nlinarith [sq_nonneg b, mul_nonneg (le_of_lt (by positivity : (0:ℝ) < L / 12)) (sq_nonneg b)]
  have hr : a * b ^ 2 + 2 * b * b * -a + c * (-a) ^ 2 = a * (a * c - b * b) := by ring
  have : 0 < a * (a * c - b * b) := by linarith
  exact pos_of_mul_pos_right this hapos.le

/-- Note 20, E.1 (`k = 1`): `det Σ > 0` from the unit-class condition. -/
theorem covMat_det_pos_one {m : ℕ} (w : Fin m → Fin 1 → ℤ) {L : ℝ} (hL : 0 < L)
    (hU : ∀ c : Fin 1 → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      L ≤ ((univ.filter fun i => w i = c).card : ℝ)) :
    0 < (covMat w).det := by
  rw [Matrix.det_fin_one, covMat_apply]
  have h := hU ![1] (by decide) (by decide)
  have hsub : ∑ i ∈ univ.filter (fun i => w i = ![1]), (w i 0 : ℝ) * w i 0 ≤
      ∑ i, (w i 0 : ℝ) * w i 0 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mul_self_nonneg _)
  rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun i hi => by
    rw [(mem_filter.mp hi).2]; simp), sum_const, nsmul_eq_mul, mul_one] at hsub
  have : 0 < ∑ i, (w i 0 : ℝ) * w i 0 := by linarith
  positivity

end BoxLeavesCov

end BoxLLT

/-! ## Top-level statements -/

section TheoremF

end TheoremF

section TheoremA

/-- The box `[1, B]^n` of LO's sample space `Λ(B, e)`. -/
def loBox (n B : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Icc (1 : ℤ) B

section LatticeFourier

open Real
/-- Dirichlet sum `Σ_{a=1}^B e^{iφa}`. -/
noncomputable def dirSum (B : ℕ) (φ : ℝ) : ℂ :=
  ∑ a ∈ Icc (1 : ℤ) B, Complex.exp ((φ : ℂ) * (a : ℂ) * Complex.I)
/-- Centred real Dirichlet kernel `Σ_{a=1}^B cos(φ(a - (B+1)/2))`. -/
noncomputable def dirK (B : ℕ) (φ : ℝ) : ℝ :=
  ∑ a ∈ Icc (1 : ℤ) B, Real.cos (φ * ((a : ℝ) - ((B : ℝ) + 1) / 2))
/-- The torus `[-π, π]^k`. -/
def torusBox (k : ℕ) : Set (Fin k → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-π) π

lemma integral_Icc_exp_int (m : ℤ) :
    ∫ x in Set.Icc (-π) π, Complex.exp (((m : ℝ) * x : ℝ) * Complex.I) =
      if m = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  split_ifs with hm
  · subst hm; simp; ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have : (fun x : ℝ => Complex.exp (((m : ℝ) * x : ℝ) * Complex.I)) =
        fun x : ℝ => Complex.exp ((m : ℂ) * Complex.I * x) := by
      funext x; push_cast; ring_nf
    rw [this, integral_exp_mul_complex hc]
    have h2 : Complex.exp ((m : ℂ) * Complex.I * (π : ℝ)) =
        Complex.exp ((m : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by push_cast; ring⟩
    rw [h2, sub_self, zero_div]

/-- Orthogonality on the torus: `∫_{[-π,π]^k} e^{i⟨m,θ⟩} dθ = (2π)^k [m = 0]`. -/
theorem integral_torus_exp (k : ℕ) (m : Fin k → ℤ) :
    ∫ θ in torusBox k, Complex.exp ((∑ j, (m j : ℝ) * θ j : ℝ) * Complex.I) =
      if m = 0 then ((2 * π) ^ k : ℝ) else 0 := by
  have hf : (fun θ : Fin k → ℝ => Complex.exp ((∑ j, (m j : ℝ) * θ j : ℝ) * Complex.I)) =
      fun θ => ∏ j, (fun j (x : ℝ) => Complex.exp (((m j : ℝ) * x : ℝ) * Complex.I)) j (θ j) := by
    funext θ
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
  rw [hf, torusBox, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun j (x : ℝ) => Complex.exp (((m j : ℝ) * x : ℝ) * Complex.I))]
  simp only [integral_Icc_exp_int]
  push_cast
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra h; push Not at h; exact hm (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])


/-- Exact count of common zeros of `k` linear forms on `[1,B]^n` as a torus integral. -/
theorem card_relations_eq_integral (n B k : ℕ) (w : Fin n → Fin k → ℤ) :
    ((((loBox n B).filter fun a => ∀ j, ∑ i, w i j * a i = 0).card : ℕ) : ℂ) =
      (((2 * π) ^ k : ℝ) : ℂ)⁻¹ * ∫ θ in torusBox k, ∏ i, dirSum B (∑ j, (w i j : ℝ) * θ j) := by
  have hpos : (((2 * π) ^ k : ℝ) : ℂ) ≠ 0 := by
    have : (2 * π) ^ k ≠ 0 := pow_ne_zero _ (mul_pos two_pos pi_pos).ne'
    exact_mod_cast this
  have hexp : ∀ θ : Fin k → ℝ, ∏ i, dirSum B (∑ j, (w i j : ℝ) * θ j) =
      ∑ a ∈ loBox n B, Complex.exp
        ((∑ j, (((fun j => ∑ i, w i j * a i) j : ℤ) : ℝ) * θ j : ℝ) * Complex.I) := by
    intro θ
    simp only [dirSum, loBox]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.exp_sum]; congr 1
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [integral_torus_exp]
    simp_rw [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfil : (loBox n B).filter (fun a => (fun j => ∑ i, w i j * a i) = 0) =
        (loBox n B).filter fun a => ∀ j, ∑ i, w i j * a i = 0 := by
      ext a; simp [funext_iff]
    rw [hfil]; field_simp
  · intro a _
    exact ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
      (Continuous.continuousOn (by fun_prop))

/-- `Σ_{a=1}^B e^{iφa} = e^{iφ(B+1)/2} · dirK B φ`. -/
theorem dirSum_eq (B : ℕ) (φ : ℝ) :
    dirSum B φ = Complex.exp ((φ * (((B : ℝ) + 1) / 2) : ℝ) * Complex.I) * (dirK B φ : ℂ) := by
  have hs : ∑ a ∈ Icc (1:ℤ) B, Real.sin (φ * ((a:ℝ) - ((B : ℝ) + 1) / 2)) = 0 := by
    have h : ∑ a ∈ Icc (1:ℤ) B, Real.sin (φ * ((a:ℝ) - ((B : ℝ) + 1) / 2)) =
        - ∑ a ∈ Icc (1:ℤ) B, Real.sin (φ * ((a:ℝ) - ((B : ℝ) + 1) / 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun a => (B:ℤ) + 1 - a) (fun a => (B:ℤ) + 1 - a) ?_ ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
      · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
      · intro a _; ring
      · intro a _; ring
      · intro a _; rw [← Real.sin_neg]; congr 1; push_cast; ring
    linarith
  have key : dirSum B φ = Complex.exp ((φ * (((B : ℝ) + 1) / 2) : ℝ) * Complex.I) *
      (((∑ a ∈ Icc (1:ℤ) B, Real.cos (φ * ((a:ℝ) - ((B : ℝ) + 1) / 2)) : ℝ) : ℂ) +
       ((∑ a ∈ Icc (1:ℤ) B, Real.sin (φ * ((a:ℝ) - ((B : ℝ) + 1) / 2)) : ℝ) : ℂ) * Complex.I) := by
    simp only [dirSum]; push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.cos_add_sin_I, ← Complex.exp_add]; congr 1; ring
  rw [key, hs]; simp [dirK]

/-- Real form when every column sums to zero (the phases cancel). -/
theorem card_relations_eq_integral_real (n B k : ℕ) (w : Fin n → Fin k → ℤ)
    (hw : ∀ j, ∑ i, w i j = 0) :
    ((((loBox n B).filter fun a => ∀ j, ∑ i, w i j * a i = 0).card : ℕ) : ℝ) =
      ((2 * π) ^ k)⁻¹ * ∫ θ in torusBox k, ∏ i, dirK B (∑ j, (w i j : ℝ) * θ j) := by
  have h := card_relations_eq_integral n B k w
  have hint : ∀ θ : Fin k → ℝ, ∏ i, dirSum B (∑ j, (w i j : ℝ) * θ j) =
      ((∏ i, dirK B (∑ j, (w i j : ℝ) * θ j) : ℝ) : ℂ) := by
    intro θ
    simp_rw [dirSum_eq]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hr : ∑ i, (∑ j, (w i j : ℝ) * θ j) * (((B : ℝ) + 1) / 2) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have : ∀ j, (∑ i, (w i j : ℝ)) = 0 := fun j => by exact_mod_cast hw j
      simp [this]
    have hc : ∑ i, (((∑ j, (w i j : ℝ) * θ j) * (((B : ℝ) + 1) / 2) : ℝ) : ℂ) * Complex.I = 0 := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hr]; simp
    rw [hc, Complex.exp_zero, one_mul]; push_cast; rfl
  simp_rw [hint, integral_complex_ofReal] at h
  exact_mod_cast h

end LatticeFourier

section DirichletKernel

open Real

lemma sum_Icc_one_int (B : ℕ) (f : ℤ → ℝ) :
    ∑ a ∈ Icc (1 : ℤ) B, f a = ∑ j ∈ range B, f ((j : ℤ) + 1) := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    have : Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) = insert ((n : ℤ) + 1) (Icc (1 : ℤ) n) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [this, sum_insert (by simp), add_comm]

lemma tele (c φ : ℝ) (n : ℕ) :
    (∑ j ∈ range n, Real.cos (φ * ((j : ℝ) + 1 - c))) * sin (φ / 2)
      = (sin (φ * (n + 1 / 2 - c)) - sin (φ * (1 / 2 - c))) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih]
    have h1 : φ * (((n + 1 : ℕ) : ℝ) + 1 / 2 - c) = φ * ((n : ℝ) + 1 - c) + φ / 2 := by
      push_cast; ring
    have h2 : φ * ((n : ℝ) + 1 / 2 - c) = φ * ((n : ℝ) + 1 - c) - φ / 2 := by ring
    rw [h1, h2, sin_add, sin_sub]
    ring

theorem dirK_zero (B : ℕ) : dirK B 0 = B := by
  simp [dirK]

theorem abs_dirK_le (B : ℕ) (φ : ℝ) : |dirK B φ| ≤ B := by
  unfold dirK
  calc |∑ a ∈ Icc (1 : ℤ) B, Real.cos (φ * ((a : ℝ) - ((B : ℝ) + 1) / 2))|
      ≤ ∑ a ∈ Icc (1 : ℤ) B, |Real.cos (φ * ((a : ℝ) - ((B : ℝ) + 1) / 2))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc (1 : ℤ) B, (1 : ℝ) := sum_le_sum fun _ _ => abs_cos_le_one _
    _ = B := by simp

/-- Closed form: `dirK B φ · sin(φ/2) = sin(Bφ/2)`. -/
theorem dirK_mul_sin (B : ℕ) (φ : ℝ) : dirK B φ * sin (φ / 2) = sin (B * φ / 2) := by
  unfold dirK
  rw [sum_Icc_one_int]
  have : ∀ j : ℕ, Real.cos (φ * ((((j : ℤ) + 1 : ℤ) : ℝ) - ((B : ℝ) + 1) / 2))
      = Real.cos (φ * ((j : ℝ) + 1 - ((B : ℝ) + 1) / 2)) := by
    intro j; push_cast; ring_nf
  simp_rw [this]
  rw [tele]
  have h1 : φ * ((B : ℝ) + 1 / 2 - ((B : ℝ) + 1) / 2) = B * φ / 2 := by ring
  have h2 : φ * (1 / 2 - ((B : ℝ) + 1) / 2) = -(B * φ / 2) := by ring
  rw [h1, h2, sin_neg]; ring

lemma dirK_add_two_pi (B : ℕ) (φ : ℝ) :
    dirK B (φ + 2 * π) = (-1) ^ (B + 1) * dirK B φ := by
  unfold dirK
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have : (φ + 2 * π) * ((a : ℝ) - ((B : ℝ) + 1) / 2)
      = (φ * ((a : ℝ) - ((B : ℝ) + 1) / 2) - ((B + 1 : ℕ) : ℝ) * π) + (a : ℝ) * (2 * π) := by
    push_cast; ring
  rw [this, cos_add_int_mul_two_pi, cos_sub_nat_mul_pi]

/-- Periodicity up to sign. -/
theorem abs_dirK_add_two_pi (B : ℕ) (φ : ℝ) : |dirK B (φ + 2 * π)| = |dirK B φ| := by
  rw [dirK_add_two_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem dirK_neg (B : ℕ) (φ : ℝ) : dirK B (-φ) = dirK B φ := by
  unfold dirK
  refine sum_congr rfl fun a _ => ?_
  rw [neg_mul, cos_neg]

/-- Analogue of note 20 S3: `|D_B(φ)| ≤ π/|φ|` on `0 < |φ| ≤ π`. -/
theorem abs_dirK_le_pi_div (B : ℕ) {φ : ℝ} (h0 : φ ≠ 0) (hπ : |φ| ≤ π) :
    |dirK B φ| ≤ π / |φ| := by
  have hφ : 0 < |φ| := abs_pos.mpr h0
  have hs : |φ| / π ≤ |sin (φ / 2)| := by
    have := mul_le_sin (x := |φ| / 2) (by positivity) (by linarith)
    have e : |sin (φ / 2)| = sin (|φ| / 2) := by
      rcases le_or_gt 0 φ with h | h
      · rw [abs_of_nonneg h]
        exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [le_abs_self φ]))
      · rw [abs_of_neg h, ← abs_neg, ← sin_neg, show -(φ / 2) = -φ / 2 by ring]
        exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [neg_le_abs φ]))
    rw [e]; calc |φ| / π = 2 / π * (|φ| / 2) := by ring
      _ ≤ _ := this
  have key : |dirK B φ| * |sin (φ / 2)| ≤ 1 := by
    rw [← abs_mul, dirK_mul_sin]; exact abs_sin_le_one _
  rw [le_div_iff₀ hφ]
  have hpi := pi_pos
  have h1 : |dirK B φ| * (|φ| / π) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) key
  have : |dirK B φ| * |φ| = (|dirK B φ| * (|φ| / π)) * π := by field_simp
  rw [this]; nlinarith

/-- Relation to `χ`: `D_B(φ)/B = χ(Bφ) · (φ/2)/sin(φ/2)` for `0 < |φ| < 2π`, `B ≥ 1`. -/
theorem dirK_eq_chi (B : ℕ) (hB : 1 ≤ B) {φ : ℝ} (h0 : φ ≠ 0) (h2π : |φ| < 2 * π) :
    dirK B φ / B = chi (B * φ) * ((φ / 2) / sin (φ / 2)) := by
  have hs : sin (φ / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne h0 with h | h
    · have := sin_pos_of_pos_of_lt_pi (x := -φ / 2) (by linarith)
        (by rw [abs_of_neg h] at h2π; linarith)
      rw [neg_div, sin_neg] at this; linarith
    · exact (sin_pos_of_pos_of_lt_pi (x := φ / 2) (by linarith)
        (by rw [abs_of_pos h] at h2π; linarith)).ne'
  have hBr : (B : ℝ) ≠ 0 := by positivity
  have hBφ : (B : ℝ) * φ / 2 ≠ 0 := by positivity
  have hd : dirK B φ = sin (B * φ / 2) / sin (φ / 2) := by
    rw [eq_div_iff hs, dirK_mul_sin]
  unfold chi
  rw [show (B : ℝ) * φ / 2 = (B : ℝ) * φ / 2 from rfl, sinc_of_ne_zero hBφ, hd]
  field_simp

/-- `1 ≤ x / sin x ≤ exp(x²/3)` for `0 < |x| ≤ 1`. -/
theorem div_sin_bounds {x : ℝ} (h0 : x ≠ 0) (h1 : |x| ≤ 1) :
    1 ≤ x / sin x ∧ x / sin x ≤ exp (x ^ 2 / 3) := by
  wlog hx : 0 < x generalizing x
  · have hx' : 0 < -x := by
      rcases lt_or_gt_of_ne h0 with h | h
      · linarith
      · exact absurd h hx
    have := this (x := -x) (neg_ne_zero.mpr h0) (by rwa [abs_neg]) hx'
    rwa [sin_neg, neg_div_neg_eq, neg_sq] at this
  have hx1 : x ≤ 1 := by rw [abs_of_pos hx] at h1; exact h1
  have hlow := sin_ge_sub_cube hx.le
  have hup := sin_le hx.le
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 < x - x ^ 3 / 6 := by
    have : x ^ 3 = x * x ^ 2 := by ring
    nlinarith
  have hsin : 0 < sin x := lt_of_lt_of_le hpos hlow
  constructor
  · rw [le_div_iff₀ hsin]; linarith
  · rw [div_le_iff₀ hsin]
    have he := add_one_le_exp (x ^ 2 / 3)
    have hexp : 0 < exp (x ^ 2 / 3) := exp_pos _
    -- x ≤ (x - x^3/6)(1 + x^2/3) ≤ sin x * exp(x^2/3)
    have step : x ≤ (x - x ^ 3 / 6) * (x ^ 2 / 3 + 1) := by
      have e : (x - x ^ 3 / 6) * (x ^ 2 / 3 + 1) - x = x ^ 3 * (3 - x ^ 2) / 18 := by ring
      nlinarith [mul_nonneg (pow_pos hx 3).le (by linarith : (0 : ℝ) ≤ 3 - x ^ 2)]
    calc x ≤ (x - x ^ 3 / 6) * (x ^ 2 / 3 + 1) := step
      _ ≤ exp (x ^ 2 / 3) * sin x := by
        rw [mul_comm (exp _)]; exact mul_le_mul hlow he (by positivity) hsin.le


end DirichletKernel

/-! ## Blueprint for `latticeLLT`

Notation. `w : Fin n → Fin k → ℤ`, `t_i(u) = ⟨w_i, u⟩ = Σ_j w_ij u_j`.
* `phiB B w u = Π_i D_B(t_i(u)/B)/B`: the torus integrand after `θ = u/B`, normalised by `B^n`.
  By `dirK_eq_chi`, `D_B(t/B)/B = χ(t)·ρ(t/(2B))` with `ρ(x) = x/sin x`.
* `quadQ w u = Σ_i t_i(u)²/24 = uᵀ Σ u / 2` (`Σ = covMat w`).
* `cubeR k r = [-r, r]^k`. The rescaled torus is `cubeR k (π B)`.

Chain (leaves A, B, C1, C2, C3, D, F, all proved below; session 4, 2026-11-24):
`#{…} = (2π)^{-k} ∫_torus Π D_B` (copied, `card_relations_eq_integral_real`)
`     = (2π)^{-k} B^{n-k} J`, `J = ∫_{cubeR k (πB)} phiB` (LEAF A)
`B^{n-k} G = (2π)^{-k} B^{n-k} M`, `M = ∫_{ℝ^k} e^{-Q}` (LEAF D).
`J - M = (I₁ - G₁) + I₂ + I₃ - G₂` with regions `[-r,r]^k`, `[-2π,2π]^k ∖ [-r,r]^k`,
`[-πB,πB]^k ∖ [-2π,2π]^k`, `ℝ^k ∖ [-r,r]^k` (proved split), bounded by LEAVES B, C1, C2, C3;
`r = n^{-1/3}`, `δ ≤ (K⁴/36 + K²/3) r` (proved, uses `B ≥ n`), the exponentially small terms are
`≤ r · 24π/(K²n) ≤ r M` (LEAF F and `gaussMass_ge`, proved here).
The seven leaves were proved in separate scratch files and merged here. -/

section LatticeLLTProof

open Real MeasureTheory

/-- Rescaled integrand `Φ_B(u) = Π_i D_B(⟨w_i,u⟩/B)/B`. -/
noncomputable def phiB {n k : ℕ} (B : ℕ) (w : Fin n → Fin k → ℤ) (u : Fin k → ℝ) : ℝ :=
  ∏ i, dirK B ((∑ j, (w i j : ℝ) * u j) / B) / B

/-- `Q(u) = Σ_i ⟨w_i,u⟩²/24 = uᵀ Σ u / 2`. -/
noncomputable def quadQ {n k : ℕ} (w : Fin n → Fin k → ℤ) (u : Fin k → ℝ) : ℝ :=
  ∑ i, (∑ j, (w i j : ℝ) * u j) ^ 2 / 24

/-- The cube `[-r, r]^k`. -/
def cubeR (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-r) r

lemma measurableSet_cubeR (k : ℕ) (r : ℝ) : MeasurableSet (cubeR k r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma isCompact_cubeR (k : ℕ) (r : ℝ) : IsCompact (cubeR k r) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma cubeR_mono {k : ℕ} {r s : ℝ} (h : r ≤ s) : cubeR k r ⊆ cubeR k s :=
  Set.pi_mono fun _ _ => Set.Icc_subset_Icc (by linarith) h

lemma continuous_dirK (B : ℕ) : Continuous (dirK B) := by
  unfold dirK
  exact continuous_finsetSum _ fun a _ => by fun_prop

lemma continuous_phiB {n k : ℕ} (B : ℕ) (w : Fin n → Fin k → ℤ) : Continuous (phiB B w) := by
  unfold phiB
  exact continuous_finsetProd _ fun i _ =>
    ((continuous_dirK B).comp (by fun_prop)).div_const _

lemma integrableOn_phiB {n k : ℕ} (B : ℕ) (w : Fin n → Fin k → ℤ) (r : ℝ) :
    IntegrableOn (phiB B w) (cubeR k r) :=
  (continuous_phiB B w).continuousOn.integrableOn_compact (isCompact_cubeR k r)

/-! ### Leaves -/

/-- **LEAF A** (change of variables `θ = u/B`). `∫_{[-π,π]^k} Π_i D_B(⟨w_i,θ⟩) dθ
= B^n · B^{-k} · ∫_{[-πB,πB]^k} Φ_B(u) du`. Route: `MeasureTheory.Measure.integral_comp_smul`
(or `integral_comp_mul_left` coordinatewise via `volume_pi`) on `Fin k → ℝ`, set integral as
integral of an indicator; `B • torusBox k = cubeR k (π B)`; `Π_i D_B = B^n Π_i (D_B/B)`.
Estimated 60–120 lines; medium (measure-theory plumbing only). -/
theorem integral_torus_eq_scaled (n k B : ℕ) (hB : 1 ≤ B) (w : Fin n → Fin k → ℤ) :
    ∫ θ in torusBox k, ∏ i, dirK B (∑ j, (w i j : ℝ) * θ j) =
      (B : ℝ) ^ n / (B : ℝ) ^ k * ∫ u in cubeR k (π * B), phiB B w u := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  set g : (Fin k → ℝ) → ℝ :=
    (cubeR k (π * B)).indicator fun u => ∏ i, dirK B ((∑ j, (w i j : ℝ) * u j) / B) with hg
  have hcomp : ∀ θ : Fin k → ℝ, g ((B : ℝ) • θ) =
      (torusBox k).indicator (fun θ => ∏ i, dirK B (∑ j, (w i j : ℝ) * θ j)) θ := by
    intro θ
    have hmem : (B : ℝ) • θ ∈ cubeR k (π * B) ↔ θ ∈ torusBox k := by
      simp only [cubeR, torusBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
        Pi.smul_apply, smul_eq_mul]
      refine forall_congr' fun j => ?_
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · by_contra h; push Not at h; nlinarith
        · by_contra h; push Not at h; nlinarith
      · rintro ⟨h1, h2⟩
        constructor <;> nlinarith
    by_cases h : θ ∈ torusBox k
    · rw [hg, Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_eq_iff hBne, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    · rw [hg, Set.indicator_of_notMem (fun h' => h (hmem.1 h')), Set.indicator_of_notMem h]
  have hcv := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (Fin k → ℝ)))
    g (B : ℝ)
  simp only [hcomp, Module.finrank_fin_fun] at hcv
  have hT : MeasurableSet (torusBox k) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hC : MeasurableSet (cubeR k (π * B)) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [← integral_indicator hT, hcv, hg, integral_indicator hC]
  have hphi : ∀ u, ∏ i, dirK B ((∑ j, (w i j : ℝ) * u j) / B) = (B : ℝ) ^ n * phiB B w u := by
    intro u
    simp only [phiB, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    field_simp
  simp only [hphi, integral_const_mul, smul_eq_mul]
  rw [abs_of_pos (by positivity)]
  field_simp

/-- Helper for LEAF B: one factor `D_B(t/B)/B = χ(t)ρ(t/2B)` is positive and
`|log(D_B(t/B)/B) + t²/24| ≤ t⁴/576 + t²/(12B²)` for `|t| ≤ 1`. -/
lemma log_dirK_factor_bound (B : ℕ) (hB : 1 ≤ B) {t : ℝ} (ht : |t| ≤ 1) :
    0 < dirK B (t / B) / B ∧
      |log (dirK B (t / B) / B) + t ^ 2 / 24| ≤ t ^ 4 / 576 + t ^ 2 / (12 * (B : ℝ) ^ 2) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [dirK_zero, hBpos.ne']
  have hφ0 : t / B ≠ 0 := div_ne_zero ht0 hBpos.ne'
  have hφ : |t / B| ≤ 1 := by
    rw [abs_div, abs_of_pos hBpos, div_le_one hBpos]; linarith
  have h2π : |t / B| < 2 * π := by linarith [pi_gt_three]
  rw [dirK_eq_chi B hB hφ0 h2π]
  have hBt : (B : ℝ) * (t / B) = t := by field_simp
  rw [hBt]
  set x := t / B / 2 with hx
  have hx0 : x ≠ 0 := by rw [hx]; exact div_ne_zero hφ0 two_ne_zero
  have hx1 : |x| ≤ 1 := by rw [hx, abs_div, abs_two]; linarith
  obtain ⟨hc, hlog⟩ := chi_log_bound (τ := t) (by linarith)
  obtain ⟨hρ1, hρ2⟩ := div_sin_bounds hx0 hx1
  have hρpos : 0 < x / sin x := by linarith
  refine ⟨mul_pos hc hρpos, ?_⟩
  rw [Real.log_mul hc.ne' hρpos.ne']
  have hl0 : 0 ≤ log (x / sin x) := Real.log_nonneg hρ1
  have hl1 : log (x / sin x) ≤ x ^ 2 / 3 := by
    have := Real.log_le_log hρpos hρ2
    rwa [Real.log_exp] at this
  have hxe : x ^ 2 / 3 = t ^ 2 / (12 * (B : ℝ) ^ 2) := by rw [hx]; field_simp; ring
  rw [abs_le] at hlog ⊢
  constructor <;> linarith [hlog.1, hlog.2]

/-- Helper for LEAF B: on `[-r,r]^k` with `k ≤ 2`, `|⟨v,u⟩| ≤ 2Kr`. -/
lemma abs_inner_le_of_mem_cubeR {k : ℕ} (hk : k ≤ 2) (K : ℕ) (v : Fin k → ℤ)
    (hv : ∀ j, |v j| ≤ K) {r : ℝ} (hr : 0 ≤ r) {u : Fin k → ℝ} (hu : u ∈ cubeR k r) :
    |∑ j, (v j : ℝ) * u j| ≤ 2 * K * r := by
  calc |∑ j, (v j : ℝ) * u j| ≤ ∑ j, |(v j : ℝ) * u j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, (K : ℝ) * r := by
        apply sum_le_sum; intro j _
        rw [abs_mul]
        have h1 : |(v j : ℝ)| ≤ K := by exact_mod_cast hv j
        have h2 : |u j| ≤ r := abs_le.mpr (hu j (Set.mem_univ _))
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = k * (K * r) := by simp
    _ ≤ 2 * K * r := by
        have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
        nlinarith [(by positivity : (0 : ℝ) ≤ K * r)]

/-- **LEAF B** (main region, note 20 E.3 with the Dirichlet correction). On `[-r,r]^k`,
`|t_i| ≤ 2Kr ≤ 1`; `chi_log_bound` gives `|log χ(t_i) + t_i²/24| ≤ (2Kr)⁴/576`; `div_sin_bounds`
with `x = t_i/(2B)` gives `0 ≤ log ρ ≤ t_i²/(12B²) ≤ (2Kr)²/(12B²)`; `dirK_eq_chi` (and
`dirK_zero` when `t_i = 0`) gives `Φ_B = Π χ(t_i)ρ(t_i/2B) > 0` and `|log Φ_B + Q| ≤ δ`; then
`abs_sub_exp_neg_le_of_log` pointwise and `norm_integral_le_of_norm_le` / `integral_mono`.
Estimated 120–200 lines; medium. -/
theorem main_region_bound {n k : ℕ} (hk : k ≤ 2) (K B : ℕ) (hB : 1 ≤ B)
    (w : Fin n → Fin k → ℤ) (hw : ∀ i j, |w i j| ≤ K) {r : ℝ} (hr : 0 < r)
    (hKr : 2 * (K : ℝ) * r ≤ 1)
    (hδ : (n : ℝ) * ((2 * (K : ℝ) * r) ^ 4 / 576 + (2 * (K : ℝ) * r) ^ 2 / (12 * (B : ℝ) ^ 2))
      ≤ 1) :
    |(∫ u in cubeR k r, phiB B w u) - ∫ u in cubeR k r, exp (-quadQ w u)| ≤
      2 * ((n : ℝ) * ((2 * (K : ℝ) * r) ^ 4 / 576 + (2 * (K : ℝ) * r) ^ 2 / (12 * (B : ℝ) ^ 2)))
        * ∫ u in cubeR k r, exp (-quadQ w u) := by
  have hpt : ∀ u ∈ cubeR k r, |phiB B w u - exp (-quadQ w u)| ≤
      2 * ((n : ℝ) * ((2 * (K : ℝ) * r) ^ 4 / 576 + (2 * (K : ℝ) * r) ^ 2 / (12 * (B : ℝ) ^ 2)))
        * exp (-quadQ w u) := by
    intro u hu
    have hfac : ∀ i, 0 < dirK B ((∑ j, (w i j : ℝ) * u j) / B) / B ∧
        |log (dirK B ((∑ j, (w i j : ℝ) * u j) / B) / B) + (∑ j, (w i j : ℝ) * u j) ^ 2 / 24|
          ≤ (2 * (K : ℝ) * r) ^ 4 / 576 + (2 * (K : ℝ) * r) ^ 2 / (12 * (B : ℝ) ^ 2) := by
      intro i
      have ht := abs_inner_le_of_mem_cubeR hk K (w i) (hw i) hr.le hu
      obtain ⟨h1, h2⟩ := log_dirK_factor_bound B hB (ht.trans hKr)
      refine ⟨h1, h2.trans ?_⟩
      set t := ∑ j, (w i j : ℝ) * u j
      have h4 : t ^ 4 ≤ (2 * (K : ℝ) * r) ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg t) ht 4
        rwa [Even.pow_abs (by norm_num)] at this
      have h2' : t ^ 2 ≤ (2 * (K : ℝ) * r) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg t) ht 2
        rwa [sq_abs] at this
      have hBpos : (0 : ℝ) < 12 * (B : ℝ) ^ 2 := by
        have : (0 : ℝ) < B := by exact_mod_cast hB
        positivity
      exact add_le_add ((div_le_div_iff_of_pos_right (by norm_num)).mpr h4)
        ((div_le_div_iff_of_pos_right hBpos).mpr h2')
    apply abs_sub_exp_neg_le_of_log
    · unfold phiB; exact prod_pos fun i _ => (hfac i).1
    · unfold phiB quadQ
      rw [Real.log_prod (fun i _ => (hfac i).1.ne'), ← sum_add_distrib]
      calc _ ≤ ∑ i, |log (dirK B ((∑ j, (w i j : ℝ) * u j) / B) / B) +
              (∑ j, (w i j : ℝ) * u j) ^ 2 / 24| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ((2 * (K : ℝ) * r) ^ 4 / 576 +
              (2 * (K : ℝ) * r) ^ 2 / (12 * (B : ℝ) ^ 2)) := sum_le_sum fun i _ => (hfac i).2
        _ = _ := by simp; ring
    · exact hδ
  have hint1 := integrableOn_phiB B w r
  have hcont : Continuous fun u : Fin k → ℝ => exp (-quadQ w u) := by
    unfold quadQ; fun_prop
  have hint2 : IntegrableOn (fun u => exp (-quadQ w u)) (cubeR k r) :=
    hcont.continuousOn.integrableOn_compact (isCompact_cubeR k r)
  rw [← integral_sub hint1 hint2, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_mono_on (hint1.sub hint2).abs (hint2.const_mul _) (measurableSet_cubeR k r) hpt

/-- A point outside `[-r,r]^k` has a coordinate with `r < |u j|`. -/
lemma exists_lt_abs_of_notMem_cubeR {k : ℕ} {r : ℝ} {u : Fin k → ℝ} (hu : u ∉ cubeR k r) :
    ∃ j, r < |u j| := by
  by_contra h
  simp only [not_exists, not_lt] at h
  exact hu (Set.mem_univ_pi.mpr fun j => abs_le.mp (h j))

/-- `|D_B(φ)/B| ≤ 1`. -/
lemma abs_dirK_div_le_one (B : ℕ) (hB : 1 ≤ B) (φ : ℝ) : |dirK B φ / B| ≤ 1 := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  rw [abs_div, abs_of_pos hBpos, div_le_one hBpos]
  exact abs_dirK_le B φ

/-- Axis factor bound: for `B ≥ 4` and `|x| ≤ 2π`, `|D_B(x/B)/B| ≤ exp(-x²/48)`. -/
lemma abs_dirK_div_le_exp (B : ℕ) (hB : 4 ≤ B) {x : ℝ} (hx : |x| ≤ 2 * π) :
    |dirK B (x / B) / B| ≤ exp (-(x ^ 2 / 48)) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB4 : (4 : ℝ) ≤ B := by exact_mod_cast hB
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [dirK_zero, hBpos.ne']
  have hφ0 : x / B ≠ 0 := div_ne_zero hx0 hBpos.ne'
  have hφ : |x / B| < 2 * π := by
    rw [abs_div, abs_of_pos hBpos, div_lt_iff₀ hBpos]
    nlinarith [pi_pos]
  have e : (B : ℝ) * (x / B) = x := by field_simp
  rw [dirK_eq_chi B (by omega) hφ0 hφ, e]
  obtain ⟨hc0, hc1⟩ := chi_le_exp hx
  have hy0 : x / B / 2 ≠ 0 := div_ne_zero hφ0 two_ne_zero
  have hy1 : |x / B / 2| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos hBpos, abs_two, div_div, div_le_one (by positivity)]
    nlinarith [pi_lt_d2]
  obtain ⟨hr0, hr1⟩ := div_sin_bounds hy0 hy1
  have hxy : x = 2 * B * (x / B / 2) := by field_simp
  have hprod_nonneg : 0 ≤ chi x * (x / B / 2 / sin (x / B / 2)) := mul_nonneg hc0 (by linarith)
  rw [abs_of_nonneg hprod_nonneg]
  have hy2 : (x / B / 2) ^ 2 / 3 ≤ x ^ 2 / 192 := by
    generalize x / B / 2 = y at hxy
    rw [hxy]
    have h16 : (0 : ℝ) ≤ (B : ℝ) ^ 2 - 16 := by nlinarith
    nlinarith [mul_nonneg h16 (sq_nonneg y)]
  calc chi x * (x / B / 2 / sin (x / B / 2)) ≤ exp (-(x ^ 2 / 24)) * exp ((x / B / 2) ^ 2 / 3) :=
        mul_le_mul hc1 hr1 (by linarith) (exp_pos _).le
    _ = exp (-(x ^ 2 / 24) + (x / B / 2) ^ 2 / 3) := (exp_add _ _).symm
    _ ≤ exp (-(x ^ 2 / 48)) := by
        apply exp_le_exp.mpr
        nlinarith [hy2, sq_nonneg x]

/-- Keeping only the axis class `e_j`: `|Φ_B(u)| ≤ exp(-L u_j²/48)` when `|u_j| ≤ 2π`. -/
lemma abs_phiB_le_of_axis {n k : ℕ} (B : ℕ) (hB : 4 ≤ B) (w : Fin n → Fin k → ℤ) {L : ℝ}
    (j : Fin k) (hcnt : L ≤ ((univ.filter fun i => w i = Pi.single j 1).card : ℝ))
    (u : Fin k → ℝ) (hu : |u j| ≤ 2 * π) :
    |phiB B w u| ≤ exp (-(L * u j ^ 2 / 48)) := by
  unfold phiB
  rw [Finset.abs_prod]
  set f : Fin n → ℝ := fun i => |dirK B ((∑ l, (w i l : ℝ) * u l) / B) / B| with hf
  change ∏ i, f i ≤ _
  set s := univ.filter fun i => w i = Pi.single j 1 with hs
  have hf0 : ∀ i, 0 ≤ f i := fun i => abs_nonneg _
  have hf1 : ∀ i, f i ≤ 1 := fun i => abs_dirK_div_le_one B (by omega) _
  have step1 : ∏ i, f i ≤ ∏ i ∈ s, f i := by
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => w i = Pi.single j 1)]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hf0 _)
      (Finset.prod_le_one₀ (fun i _ => hf0 _) (fun i _ => hf1 _))
  have hsum : ∀ i ∈ s, (∑ l, (w i l : ℝ) * u l) = u j := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
    simp [Pi.single_apply]
  have step2 : ∏ i ∈ s, f i = |dirK B (u j / B) / B| ^ s.card := by
    rw [Finset.prod_congr rfl (g := fun _ => |dirK B (u j / B) / B|) (fun i hi => by
      simp only [hf, hsum i hi]), Finset.prod_const]
  have hE := abs_dirK_div_le_exp B hB hu
  calc ∏ i, f i ≤ ∏ i ∈ s, f i := step1
    _ = |dirK B (u j / B) / B| ^ s.card := step2
    _ ≤ exp (-(u j ^ 2 / 48)) ^ s.card := pow_le_pow_left₀ (abs_nonneg _) hE _
    _ = exp (-((s.card : ℝ) * (u j ^ 2 / 48))) := by rw [← exp_nat_mul]; ring_nf
    _ ≤ exp (-(L * u j ^ 2 / 48)) := by
        apply exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hcnt (show 0 ≤ u j ^ 2 / 48 by positivity)
        linarith

/-- `Q(u) ≥ (L/12)|u|²` for `k ∈ {1,2}`. -/
lemma quadQ_ge_of_classes {n k : ℕ} (hk : k = 1 ∨ k = 2) (w : Fin n → Fin k → ℤ) {L : ℝ}
    (hL : 0 < L)
    (hU : ∀ c : Fin k → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      L ≤ ((univ.filter fun i => w i = c).card : ℝ)) (u : Fin k → ℝ) :
    L / 12 * ∑ j, u j ^ 2 ≤ quadQ w u := by
  rcases hk with rfl | rfl
  · exact quadForm_ge_one w L hU u
  · have := quadForm_ge_two w L hU u
    have h0 : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    unfold quadQ
    nlinarith

/-- **LEAF C1** (middle region, note 20 E.4 with only the axis classes). For `|u|_∞ ≤ 2π` and
`B ≥ 4`: for the axis class `e_j`, `D_B(u_j/B)/B = χ(u_j)ρ(u_j/2B) ∈ [0, e^{-u_j²/24}e^{u_j²/192}]
⊆ [0, e^{-u_j²/48}]` (`dirK_eq_chi`, `chi_le_exp`, `div_sin_bounds`); all other factors have
`|·| ≤ 1` (`abs_dirK_le`). So `|Φ_B(u)| ≤ exp(-(L/48)Σ_j u_j²) ≤ exp(-L r²/48)` off `[-r,r]^k`, and
`vol([-2π,2π]^k) = (4π)^k`. Estimated 150–220 lines; medium-hard (the class/fiber product
bookkeeping can follow `abs_prod_chi_le_classes`). -/
theorem middle_region_bound {n k : ℕ} (_hk : k = 1 ∨ k = 2) (B : ℕ) (hB : 4 ≤ B)
    (w : Fin n → Fin k → ℤ) {L : ℝ} (hL : 0 < L)
    (hU : ∀ c : Fin k → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      L ≤ ((univ.filter fun i => w i = c).card : ℝ))
    {r : ℝ} (hr : 0 < r) (_hr2 : r ≤ 2 * π) :
    |∫ u in cubeR k (2 * π) \ cubeR k r, phiB B w u| ≤ (4 * π) ^ k * exp (-(L * r ^ 2 / 48)) := by
  have hpt : ∀ u ∈ cubeR k (2 * π) \ cubeR k r, ‖phiB B w u‖ ≤ exp (-(L * r ^ 2 / 48)) := by
    rintro u ⟨hu2, hur⟩
    obtain ⟨j, hj⟩ := exists_lt_abs_of_notMem_cubeR hur
    have huj : |u j| ≤ 2 * π := abs_le.mpr ((Set.mem_univ_pi.mp hu2) j)
    have hc : (Pi.single j 1 : Fin k → ℤ) ≠ 0 := by
      intro h
      have := congr_fun h j
      simp at this
    have hc1 : ∀ l, |(Pi.single j 1 : Fin k → ℤ) l| ≤ 1 := by
      intro l
      by_cases h : l = j
      · subst h; simp
      · simp [h]
    have h1 := abs_phiB_le_of_axis B hB w j (hU _ hc hc1) u huj
    rw [Real.norm_eq_abs]
    refine h1.trans (exp_le_exp.mpr ?_)
    have h2 : r ^ 2 ≤ u j ^ 2 := by rw [← sq_abs (u j)]; exact pow_le_pow_left₀ hr.le hj.le 2
    have := mul_le_mul_of_nonneg_left h2 hL.le
    linarith
  have hfin := (isCompact_cubeR k (2 * π)).measure_lt_top (μ := volume)
  have hlt : volume (cubeR k (2 * π) \ cubeR k r) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt hfin
  have h := norm_setIntegral_le_of_norm_le_const hlt hpt
  rw [Real.norm_eq_abs] at h
  have hvol : volume (cubeR k (2 * π)) = ENNReal.ofReal (4 * π) ^ k := by
    rw [cubeR, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.volume_Icc]
    congr 2; ring
  have hreal : volume.real (cubeR k (2 * π) \ cubeR k r) ≤ (4 * π) ^ k := by
    calc volume.real (cubeR k (2 * π) \ cubeR k r) ≤ volume.real (cubeR k (2 * π)) :=
          measureReal_mono Set.sdiff_subset hfin.ne
      _ = (4 * π) ^ k := by
          rw [measureReal_def, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  calc _ ≤ _ := h
    _ ≤ exp (-(L * r ^ 2 / 48)) * (4 * π) ^ k := mul_le_mul_of_nonneg_left hreal (exp_pos _).le
    _ = _ := mul_comm _ _

/-! ### Helpers for LEAF C2 -/

/-- `g(t) = min(1, π / max(|t|, π))`: equals `1` for `|t| ≤ π` and `π/|t|` for `|t| ≥ π`. -/
noncomputable def farG (t : ℝ) : ℝ := min 1 (π / max |t| π)

lemma continuous_farG : Continuous farG := by
  unfold farG
  refine continuous_const.min (continuous_const.div (continuous_abs.max continuous_const) ?_)
  intro t; exact (lt_of_lt_of_le pi_pos (le_max_right _ _)).ne'

lemma farG_nonneg (t : ℝ) : 0 ≤ farG t :=
  le_min zero_le_one (div_nonneg pi_pos.le (le_trans pi_pos.le (le_max_right _ _)))

lemma farG_le_one (t : ℝ) : farG t ≤ 1 := min_le_left _ _

lemma farG_neg (t : ℝ) : farG (-t) = farG t := by simp [farG, abs_neg]

lemma farG_of_ge {t : ℝ} (ht : π ≤ t) : farG t = π / t := by
  have hpi := pi_pos
  unfold farG
  rw [abs_of_nonneg (by linarith), max_eq_left ht]
  exact min_eq_right ((div_le_one (by linarith)).mpr ht)

lemma abs_dirK_scaled_div_le_one (B : ℕ) (hB : 1 ≤ B) (t : ℝ) : |dirK B (t / B) / B| ≤ 1 := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  rw [abs_div, abs_of_pos hB0, div_le_one hB0]
  exact abs_dirK_le _ _

lemma abs_dirK_div_le_farG (B : ℕ) (hB : 1 ≤ B) {t : ℝ} (ht : |t| ≤ π * B) :
    |dirK B (t / B) / B| ≤ farG t := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hpi := pi_pos
  unfold farG
  apply le_min (abs_dirK_scaled_div_le_one B hB t)
  rw [abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
  rcases le_or_gt |t| π with h | h
  · rw [max_eq_right h, div_self hpi.ne', one_mul]; exact abs_dirK_le _ _
  · rw [max_eq_left h.le]
    have ht0 : t ≠ 0 := by rintro rfl; simp at h; linarith
    have h1 := abs_dirK_le_pi_div B (φ := t / B) (div_ne_zero ht0 hB0.ne')
      (by rw [abs_div, abs_of_pos hB0, div_le_iff₀ hB0]; exact ht)
    rw [abs_div, abs_of_pos hB0] at h1
    have htp : 0 < |t| := lt_trans hpi h
    calc |dirK B (t / B)| ≤ π / (|t| / B) := h1
      _ = π / |t| * B := by field_simp

/-- Pointwise bound keeping only the axis classes `e_j`: on `[-πB, πB]^k`,
`|Φ_B(u)| ≤ Π_j g(u_j)^{m₀}`. -/
lemma abs_phiB_le_prod_farG {n k : ℕ} (B : ℕ) (hB : 1 ≤ B) (w : Fin n → Fin k → ℤ) {m₀ : ℕ}
    (hU : ∀ c : Fin k → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      (m₀ : ℝ) ≤ ((univ.filter fun i => w i = c).card : ℝ))
    (u : Fin k → ℝ) (hu : ∀ j, |u j| ≤ π * B) :
    |phiB B w u| ≤ ∏ j, farG (u j) ^ m₀ := by
  unfold phiB
  rw [Finset.abs_prod]
  set f : Fin n → ℝ := fun i => |dirK B ((∑ j, (w i j : ℝ) * u j) / B) / B| with hf
  change ∏ i, f i ≤ _
  have hf0 : ∀ i, 0 ≤ f i := fun i => abs_nonneg _
  have hf1 : ∀ i, f i ≤ 1 := fun i => abs_dirK_scaled_div_le_one B hB _
  set e : Fin k → (Fin k → ℤ) := fun j => Pi.single j 1 with he
  have hsum : ∀ j, ∑ l, ((e j l : ℤ) : ℝ) * u l = u j := by
    intro j; simp [he, Pi.single_apply]
  have hfe : ∀ j i, w i = e j → f i ≤ farG (u j) := by
    intro j i hi
    simp only [hf, hi, hsum]
    exact abs_dirK_div_le_farG B hB (hu j)
  set U := univ.image e with hUdef
  set s := univ.filter fun i => w i ∈ U with hs
  set H : (Fin k → ℤ) → ℝ := fun c => ∏ i ∈ univ.filter (fun i => w i = c), f i with hH
  have step1 : ∏ i, f i ≤ ∏ i ∈ s, f i := by
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => w i ∈ U)]
    apply mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hf0 _)
    exact Finset.prod_le_one₀ (fun i _ => hf0 _) (fun i _ => hf1 _)
  have step2 : ∏ i ∈ s, f i = ∏ c ∈ U, H c := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := s) (t := U) (g := w)
      (fun i hi => (Finset.mem_filter.mp hi).2)]
    refine Finset.prod_congr rfl fun c hc => ?_
    have hfil : (s.filter fun i => w i = c) = univ.filter fun i => w i = c := by
      ext i; simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    rw [hfil]
  have step3 : ∏ c ∈ U, H c = ∏ j, H (e j) := by
    rw [hUdef, Finset.prod_image]
    intro x _ y _ hxy
    by_contra hne
    have := congrFun hxy x
    simp [he, Ne.symm hne] at this
  have step4 : ∀ j, H (e j) ≤ farG (u j) ^ m₀ := by
    intro j
    have hc0 : e j ≠ 0 := by
      intro h0; have := congrFun h0 j; simp [he] at this
    have hc1 : ∀ l, |e j l| ≤ 1 := by
      intro l; simp only [he, Pi.single_apply]; split_ifs <;> simp
    have hcard := hU (e j) hc0 hc1
    have hcard' : m₀ ≤ (univ.filter fun i => w i = e j).card := by exact_mod_cast hcard
    calc H (e j) ≤ ∏ i ∈ univ.filter (fun i => w i = e j), farG (u j) :=
          Finset.prod_le_prod₀ (fun i _ => hf0 i)
            (fun i hi => hfe j i (Finset.mem_filter.mp hi).2)
      _ = farG (u j) ^ (univ.filter fun i => w i = e j).card := Finset.prod_const _
      _ ≤ farG (u j) ^ m₀ := pow_le_pow_of_le_one (farG_nonneg _) (farG_le_one _) hcard'
  calc ∏ i, f i ≤ ∏ i ∈ s, f i := step1
    _ = ∏ j, H (e j) := by rw [step2, step3]
    _ ≤ ∏ j, farG (u j) ^ m₀ :=
        Finset.prod_le_prod₀ (fun j _ => Finset.prod_nonneg fun i _ => hf0 i) (fun j _ => step4 j)

/-- One-sided far integral: `∫_{2π}^{b} g^{m₀} ≤ 2π·2^{-m₀}`. -/
lemma integral_farG_pow_far {m₀ : ℕ} (hm : 2 ≤ m₀) {b : ℝ} (hb : 2 * π ≤ b) :
    ∫ t in (2 * π)..b, farG t ^ m₀ ≤ 2 * π * (1 / 2) ^ m₀ := by
  have hpi := pi_pos
  obtain ⟨d, rfl⟩ : ∃ d, m₀ = d + 2 := ⟨m₀ - 2, by omega⟩
  have hpt : ∀ t ∈ Set.Icc (2 * π) b,
      farG t ^ (d + 2) ≤ (1 / 2) ^ d * π ^ 2 * t ^ (-2 : ℤ) := by
    rintro t ⟨ht1, -⟩
    have ht0 : 0 < t := by linarith
    rw [farG_of_ge (by linarith)]
    have hx0 : 0 ≤ π / t := by positivity
    have hx1 : π / t ≤ 1 / 2 := by rw [div_le_iff₀ ht0]; linarith
    have e1 : (π / t) ^ 2 = π ^ 2 * t ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, div_pow, div_eq_mul_inv]
    rw [pow_add, e1]
    have := pow_le_pow_left₀ hx0 hx1 d
    have hpos : 0 ≤ π ^ 2 * t ^ (-2 : ℤ) := by positivity
    calc (π / t) ^ d * (π ^ 2 * t ^ (-2 : ℤ)) ≤ (1 / 2) ^ d * (π ^ 2 * t ^ (-2 : ℤ)) :=
          mul_le_mul_of_nonneg_right this hpos
      _ = _ := by ring
  have h0 : (0 : ℝ) ∉ Set.uIcc (2 * π) b := by
    rw [Set.uIcc_of_le hb]; intro h; linarith [h.1]
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-2 : ℤ)) (Set.uIcc (2 * π) b) := by
    apply ContinuousOn.zpow₀ continuousOn_id
    intro t ht; left; rintro rfl; exact h0 ht
  calc ∫ t in (2 * π)..b, farG t ^ (d + 2)
      ≤ ∫ t in (2 * π)..b, (1 / 2) ^ d * π ^ 2 * t ^ (-2 : ℤ) := by
        apply intervalIntegral.integral_mono_on hb
        · exact (continuous_farG.pow _).intervalIntegrable _ _
        · exact (hcont.intervalIntegrable).const_mul _
        · exact hpt
    _ = (1 / 2) ^ d * π ^ 2 * ((2 * π)⁻¹ - b⁻¹) := by
        rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
        norm_num
        ring
    _ ≤ (1 / 2) ^ d * π ^ 2 * (2 * π)⁻¹ := by
        have : 0 ≤ b⁻¹ := inv_nonneg.mpr (by linarith)
        have : 0 ≤ (1 / 2 : ℝ) ^ d * π ^ 2 := by positivity
        nlinarith
    _ = 2 * π * (1 / 2) ^ (d + 2) := by
        field_simp
        ring

lemma integral_farG_pow_far_neg {m₀ : ℕ} (hm : 2 ≤ m₀) {b : ℝ} (hb : 2 * π ≤ b) :
    ∫ t in (-b)..(-(2 * π)), farG t ^ m₀ ≤ 2 * π * (1 / 2) ^ m₀ := by
  rw [← intervalIntegral.integral_comp_neg]
  simp only [farG_neg]
  exact integral_farG_pow_far hm hb

lemma integral_farG_pow_total {m₀ : ℕ} (hm : 2 ≤ m₀) {b : ℝ} (hb : 2 * π ≤ b) :
    ∫ t in (-b)..b, farG t ^ m₀ ≤ 5 * π := by
  have hpi := pi_pos
  have hc : ∀ x y : ℝ, IntervalIntegrable (fun t => farG t ^ m₀) volume x y :=
    fun x y => (continuous_farG.pow _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc _ (-(2 * π))) (hc _ b),
    ← intervalIntegral.integral_add_adjacent_intervals (hc _ (2 * π)) (hc _ b)]
  have h1 := integral_farG_pow_far_neg hm hb
  have h2 := integral_farG_pow_far hm hb
  have h3 : ∫ t in (-(2 * π))..(2 * π), farG t ^ m₀ ≤ 4 * π := by
    calc ∫ t in (-(2 * π))..(2 * π), farG t ^ m₀ ≤ ∫ t in (-(2 * π))..(2 * π), (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by linarith) (hc _ _)
            intervalIntegrable_const
          intro t _; exact pow_le_one₀ (farG_nonneg t) (farG_le_one t)
      _ = 4 * π := by simp; ring
  have hq : (1 / 2 : ℝ) ^ m₀ ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ m₀ ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = 1 / 4 := by norm_num
  nlinarith

/-- Set-integral form over `Icc`. -/
lemma setIntegral_Icc_farG_pow (m₀ : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    ∫ t in Set.Icc x y, farG t ^ m₀ = ∫ t in x..y, farG t ^ m₀ := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hxy]


/-- **LEAF C2** (far region, note 20 E.5 with `abs_dirK_le_pi_div`). For `|t| ≤ πB`,
`|D_B(t/B)/B| ≤ π/|t|` (`abs_dirK_le_pi_div`) and `≤ 1` (`abs_dirK_le`). Keep only the axis
classes: `|Φ_B(u)| ≤ Π_j g(u_j)^{m₀}` with `g(t) = min(1, π/|t|)`; `∫_{|t|>2π} (π/|t|)^{m₀} =
4π·2^{-m₀}/(m₀-1)` (variant of `integral_Ioi_pi_two_div_pow`), `∫_{|t|≤πB} g^{m₀} ≤ 4π + that`.
Union bound over the coordinate with `|u_j| > 2π`; total `≤ 40π²2^{-m₀} ≤ 64π²2^{-m₀}`.
Estimated 150–250 lines; hard (two-dimensional Tonelli on `Fin 2 → ℝ`). -/
theorem far_region_bound {n k : ℕ} (hk : k = 1 ∨ k = 2) (B : ℕ) (hB : 2 ≤ B)
    (w : Fin n → Fin k → ℤ) {m₀ : ℕ} (hm : 2 ≤ m₀)
    (hU : ∀ c : Fin k → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      (m₀ : ℝ) ≤ ((univ.filter fun i => w i = c).card : ℝ)) :
    |∫ u in cubeR k (π * B) \ cubeR k (2 * π), phiB B w u| ≤ 64 * π ^ 2 * (1 / 2) ^ m₀ := by
  have hB1 : 1 ≤ B := by omega
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hpi := pi_pos
  set b := π * (B : ℝ) with hb
  have h2b : 2 * π ≤ b := by rw [hb]; nlinarith
  set S := cubeR k b \ cubeR k (2 * π) with hSdef
  set F : (Fin k → ℝ) → ℝ := fun u => ∏ j, farG (u j) ^ m₀ with hF
  have hFc : Continuous F :=
    continuous_finsetProd _ fun j _ => (continuous_farG.comp (continuous_apply j)).pow _
  have hF0 : ∀ u, 0 ≤ F u := fun u => Finset.prod_nonneg fun j _ => pow_nonneg (farG_nonneg _) _
  have hSm : MeasurableSet S := (measurableSet_cubeR _ _).diff (measurableSet_cubeR _ _)
  have hSsub : S ⊆ cubeR k b := Set.sdiff_subset
  -- the covering boxes
  set sA : Fin k × Bool → Fin k → Set ℝ := fun a => Function.update (fun _ => Set.Icc (-b) b) a.1
    (if a.2 then Set.Icc (2 * π) b else Set.Icc (-b) (-(2 * π))) with hsA
  set A : Fin k × Bool → Set (Fin k → ℝ) := fun a => Set.pi Set.univ (sA a) with hA
  have hsAicc : ∀ a l, ∃ p q : ℝ, sA a l = Set.Icc p q := by
    intro a l
    simp only [hsA, Function.update_apply]
    split_ifs <;> exact ⟨_, _, rfl⟩
  have hAm : ∀ a, MeasurableSet (A a) := fun a => MeasurableSet.univ_pi fun l => by
    obtain ⟨p, q, h⟩ := hsAicc a l; rw [h]; exact measurableSet_Icc
  have hAc : ∀ a, IsCompact (A a) := fun a => isCompact_univ_pi fun l => by
    obtain ⟨p, q, h⟩ := hsAicc a l; rw [h]; exact isCompact_Icc
  have hcover : ∀ u ∈ S, ∃ a, u ∈ A a := by
    rintro u ⟨hu1, hu2⟩
    simp only [cubeR, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, not_forall] at hu1 hu2
    obtain ⟨j, hj⟩ := hu2
    have key : ∀ σ : Bool,
        (u j ∈ if σ then Set.Icc (2 * π) b else Set.Icc (-b) (-(2 * π))) → u ∈ A (j, σ) := by
      intro σ hσ
      simp only [hA, hsA, Set.mem_pi, Set.mem_univ, true_implies]
      intro l
      by_cases hl : l = j
      · subst hl; rw [Function.update_self]; exact hσ
      · rw [Function.update_of_ne hl]; exact hu1 l
    rcases le_or_gt 0 (u j) with h | h
    · refine ⟨_, key true ?_⟩
      simp only [ite_true, Set.mem_Icc]
      refine ⟨?_, (hu1 j).2⟩
      by_contra hc; exact hj ⟨by linarith, by linarith⟩
    · refine ⟨_, key false ?_⟩
      simp only [Bool.false_eq_true, ite_false, Set.mem_Icc]
      refine ⟨(hu1 j).1, ?_⟩
      by_contra hc; exact hj ⟨by linarith, by linarith⟩
  -- one-dimensional bounds
  set E : ℝ := 2 * π * (1 / 2) ^ m₀ with hE
  have h1d : ∀ a l, ∫ t in sA a l, farG t ^ m₀ ≤ if l = a.1 then E else 5 * π := by
    rintro ⟨j, σ⟩ l
    by_cases hl : l = j
    · subst hl
      simp only [hsA, Function.update_self, ite_true]
      cases σ
      · simp only [Bool.false_eq_true, ite_false]
        rw [setIntegral_Icc_farG_pow _ (by linarith)]
        exact integral_farG_pow_far_neg hm h2b
      · simp only [ite_true]
        rw [setIntegral_Icc_farG_pow _ h2b]
        exact integral_farG_pow_far hm h2b
    · simp only [hsA, Function.update_of_ne hl, ite_eq_right hl]
      rw [setIntegral_Icc_farG_pow _ (by linarith)]
      exact integral_farG_pow_total hm h2b
  have hprod : ∀ a, ∫ u in A a, F u = ∏ l, ∫ t in sA a l, farG t ^ m₀ := by
    intro a
    simp only [hA, hF]
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
    exact MeasureTheory.integral_fintype_prod_eq_prod (fun _ t => farG t ^ m₀)
  have hbox : ∀ a, ∫ u in A a, F u ≤ E * (5 * π) ^ (k - 1) := by
    intro a
    rw [hprod]
    have hnn : ∀ l, 0 ≤ ∫ t in sA a l, farG t ^ m₀ :=
      fun l => integral_nonneg fun t => pow_nonneg (farG_nonneg t) _
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ a.1)]
    have h1 := h1d a a.1
    rw [ite_eq_left rfl] at h1
    have h2 : ∏ l ∈ univ.erase a.1, ∫ t in sA a l, farG t ^ m₀ ≤ (5 * π) ^ (k - 1) := by
      calc ∏ l ∈ univ.erase a.1, ∫ t in sA a l, farG t ^ m₀
          ≤ ∏ l ∈ univ.erase a.1, (5 * π) :=
            Finset.prod_le_prod₀ (fun l _ => hnn l) (fun l hl => by
              have := h1d a l
              rwa [ite_eq_right (Finset.ne_of_mem_erase hl)] at this)
        _ = (5 * π) ^ (k - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
    have hE0 : 0 ≤ E := by positivity
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun l _ => hnn l) hE0
  -- assemble
  have hFint : ∀ T, IsCompact T → IntegrableOn F T :=
    fun T hT => hFc.continuousOn.integrableOn_compact hT
  have hFS : IntegrableOn F S := (hFint _ (isCompact_cubeR k b)).mono_set hSsub
  calc |∫ u in S, phiB B w u| ≤ ∫ u in S, |phiB B w u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in S, F u := by
        refine setIntegral_mono_on ((integrableOn_phiB B w b).mono_set hSsub).abs hFS hSm ?_
        intro u hu
        refine abs_phiB_le_prod_farG B hB1 w hU u fun j => ?_
        have := (hSsub hu) j (Set.mem_univ _)
        rw [abs_le]; exact ⟨this.1, this.2⟩
    _ = ∫ u, S.indicator F u := (integral_indicator hSm).symm
    _ ≤ ∫ u, ∑ a, (A a).indicator F u := by
        apply integral_mono (hFS.integrable_indicator hSm)
          (integrable_finsetSum _ fun a _ => (hFint _ (hAc a)).integrable_indicator (hAm a))
        intro u
        by_cases hu : u ∈ S
        · obtain ⟨a, ha⟩ := hcover u hu
          rw [Set.indicator_of_mem hu]
          calc F u = (A a).indicator F u := (Set.indicator_of_mem ha F).symm
            _ ≤ ∑ a, (A a).indicator F u :=
                Finset.single_le_sum (f := fun a => (A a).indicator F u)
                  (fun a _ => Set.indicator_nonneg (fun u _ => hF0 u) u) (Finset.mem_univ a)
        · rw [Set.indicator_of_notMem hu]
          exact Finset.sum_nonneg fun a _ => Set.indicator_nonneg (fun u _ => hF0 u) u
    _ = ∑ a, ∫ u in A a, F u := by
        rw [integral_finsetSum _ fun a _ => (hFint _ (hAc a)).integrable_indicator (hAm a)]
        exact Finset.sum_congr rfl fun a _ => integral_indicator (hAm a)
    _ ≤ ∑ _a : Fin k × Bool, E * (5 * π) ^ (k - 1) := Finset.sum_le_sum fun a _ => hbox a
    _ = (k * 2 : ℕ) * (E * (5 * π) ^ (k - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
    _ ≤ 64 * π ^ 2 * (1 / 2) ^ m₀ := by
        have hq : 0 ≤ (1 / 2 : ℝ) ^ m₀ := by positivity
        have h3 := pi_gt_three
        rw [hE]
        rcases hk with rfl | rfl
        · norm_num
          nlinarith [mul_nonneg hq hpi.le]
        · norm_num
          nlinarith [mul_nonneg hq hpi.le, mul_nonneg (mul_nonneg hq hpi.le) hpi.le]

/-- **LEAF C3** (Gaussian tail, note 20 E.5 last line). `Q(u) ≥ (L/12)|u|²` (`quadForm_ge_one`,
`quadForm_ge_two`); off `[-r,r]^k`, `|u|² > r²`, so `e^{-Q} ≤ e^{-Lr²/24} e^{-(L/24)|u|²}`, and
`∫_{ℝ^k} e^{-(L/24)|u|²} = (24π/L)^{k/2} ≤ 1 + 24π/L` (`integral_gaussian`, product over
`Fin k` via `integral_fintype_prod_eq_prod`). Estimated 80–150 lines; medium. -/
theorem gauss_tail_bound {n k : ℕ} (hk : k = 1 ∨ k = 2) (w : Fin n → Fin k → ℤ) {L : ℝ}
    (hL : 0 < L)
    (hU : ∀ c : Fin k → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
      L ≤ ((univ.filter fun i => w i = c).card : ℝ))
    {r : ℝ} (hr : 0 < r) :
    ∫ u in (cubeR k r)ᶜ, exp (-quadQ w u) ≤ exp (-(L * r ^ 2 / 24)) * (1 + 24 * π / L) := by
  have ha : 0 < L / 24 := by positivity
  obtain ⟨g, hg⟩ : ∃ g : (Fin k → ℝ) → ℝ,
      g = fun u => exp (-(L * r ^ 2 / 24)) * ∏ j, exp (-(L / 24) * u j ^ 2) := ⟨_, rfl⟩
  have hgint : Integrable g := by
    have := Integrable.fintype_prod (f := fun (_ : Fin k) (x : ℝ) => exp (-(L / 24) * x ^ 2))
      (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq ha)
    rw [hg]
    exact this.const_mul _
  have hg0 : ∀ u, 0 ≤ g u := fun u => by rw [hg]; positivity
  have hpt : ∀ u ∈ (cubeR k r)ᶜ, exp (-quadQ w u) ≤ g u := by
    intro u hu
    obtain ⟨j, hj⟩ := exists_lt_abs_of_notMem_cubeR hu
    have hS : r ^ 2 ≤ ∑ l, u l ^ 2 := by
      have h1 : r ^ 2 ≤ u j ^ 2 := by rw [← sq_abs (u j)]; exact pow_le_pow_left₀ hr.le hj.le 2
      exact h1.trans (Finset.single_le_sum (fun l _ => sq_nonneg (u l)) (Finset.mem_univ j))
    have hQ := quadQ_ge_of_classes hk w hL hU u
    have hg' : g u = exp (-(L * r ^ 2 / 24) + -(L / 24) * ∑ l, u l ^ 2) := by
      rw [hg, exp_add, Finset.mul_sum, exp_sum]
    rw [hg']
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hS hL.le]
  have hprod := integral_fintype_prod_volume_eq_pow (ι := Fin k)
    (fun x : ℝ => exp (-(L / 24) * x ^ 2))
  simp only [integral_gaussian, Fintype.card_fin] at hprod
  have e : π / (L / 24) = 24 * π / L := by field_simp
  rw [e] at hprod
  have hbound : √(24 * π / L) ^ k ≤ 1 + 24 * π / L := by
    have hx : 0 ≤ 24 * π / L := by positivity
    have hs := sq_sqrt hx
    have hs0 := sqrt_nonneg (24 * π / L)
    rcases hk with rfl | rfl
    · rw [pow_one]; nlinarith
    · rw [hs]; linarith
  calc ∫ u in (cubeR k r)ᶜ, exp (-quadQ w u) ≤ ∫ u in (cubeR k r)ᶜ, g u := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => (exp_pos _).le)
          hgint.integrableOn ?_
        exact (ae_restrict_iff' (measurableSet_cubeR k r).compl).mpr
          (Filter.Eventually.of_forall hpt)
    _ ≤ ∫ u, g u := setIntegral_le_integral hgint (Filter.Eventually.of_forall hg0)
    _ = exp (-(L * r ^ 2 / 24)) * √(24 * π / L) ^ k := by
        rw [hg, integral_const_mul, hprod]
    _ ≤ exp (-(L * r ^ 2 / 24)) * (1 + 24 * π / L) :=
        mul_le_mul_of_nonneg_left hbound (exp_pos _).le

/-- Inner Gaussian integral after completing the square (from `G4.lean`). -/
lemma gauss2_inner {a b c : ℝ} (hc : 0 < c) (x : ℝ) :
    ∫ y : ℝ, exp (-(a * x ^ 2 + 2 * b * x * y + c * y ^ 2)) =
      exp (-((a * c - b ^ 2) / c) * x ^ 2) * sqrt (π / c) := by
  have h1 : ∀ y : ℝ, exp (-(a * x ^ 2 + 2 * b * x * y + c * y ^ 2)) =
      exp (-((a * c - b ^ 2) / c) * x ^ 2) * exp (-c * (y + b * x / c) ^ 2) := by
    intro y
    rw [← exp_add]; congr 1; field_simp; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_add_right_eq_self (fun y => exp (-c * y ^ 2)),
    integral_gaussian]

/-- G4 (k = 2, iterated form), copied from `engine/scratch/pnp-thmA/G4.lean`. -/
theorem gauss2_iter {a b c : ℝ} (hc : 0 < c) (hd : 0 < a * c - b ^ 2) :
    ∫ x : ℝ, ∫ y : ℝ, exp (-(a * x ^ 2 + 2 * b * x * y + c * y ^ 2)) =
      π / sqrt (a * c - b ^ 2) := by
  have hinner : ∀ x : ℝ, ∫ y : ℝ, exp (-(a * x ^ 2 + 2 * b * x * y + c * y ^ 2)) =
      exp (-((a * c - b ^ 2) / c) * x ^ 2) * sqrt (π / c) := gauss2_inner hc
  simp_rw [hinner]
  rw [integral_mul_const, integral_gaussian]
  have hq : 0 < (a * c - b ^ 2) / c := div_pos hd hc
  rw [← sqrt_mul (div_nonneg pi_pos.le hq.le)]
  rw [show π / ((a * c - b ^ 2) / c) * (π / c) = π ^ 2 / (a * c - b ^ 2) by
    field_simp]
  rw [sqrt_div (sq_nonneg _), sqrt_sq pi_pos.le]

/-- The 2-D Gaussian `exp(-(a x² + 2bxy + c y²))` is integrable on `ℝ × ℝ`. -/
lemma gauss2_integrable {a b c : ℝ} (hc : 0 < c) (hd : 0 < a * c - b ^ 2) :
    Integrable (fun p : ℝ × ℝ => exp (-(a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2))) := by
  have h1 : ∀ x y : ℝ, exp (-(a * x ^ 2 + 2 * b * x * y + c * y ^ 2)) =
      exp (-((a * c - b ^ 2) / c) * x ^ 2) * exp (-c * (y + b * x / c) ^ 2) := by
    intro x y
    rw [← exp_add]; congr 1; field_simp; ring
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => exp (-(a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2)))
      ((volume : Measure ℝ).prod volume) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ =>
      exp (-(a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2))).aestronglyMeasurable
  have : Integrable (fun p : ℝ × ℝ => exp (-(a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2)))
      ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hmeas).2 ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · simp_rw [h1 x]
      exact ((integrable_exp_neg_mul_sq hc).comp_add_right (b * x / c)).const_mul _
    · simp_rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), gauss2_inner hc]
      exact (integrable_exp_neg_mul_sq (div_pos hd hc)).mul_const _
  exact this

lemma quadQ_two {n : ℕ} (w : Fin n → Fin 2 → ℤ) (u : Fin 2 → ℝ) :
    quadQ w u = covMat w 0 0 / 2 * u 0 ^ 2 + 2 * (covMat w 0 1 / 2) * u 0 * u 1 +
      covMat w 1 1 / 2 * u 1 ^ 2 := by
  have h := covMat_quad_two w (u 0) (u 1)
  unfold quadQ
  simp only [Fin.sum_univ_two]
  rw [← Finset.sum_div]
  linear_combination (-1 / 2 : ℝ) * h

lemma quadQ_one {n : ℕ} (w : Fin n → Fin 1 → ℤ) (u : Fin 1 → ℝ) :
    quadQ w u = covMat w 0 0 / 2 * u 0 ^ 2 := by
  rw [covMat_apply]
  unfold quadQ
  simp only [Fin.sum_univ_one, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma integral_exp_neg_quadQ_one {n : ℕ} (w : Fin n → Fin 1 → ℤ)
    (hdet : 0 < (covMat w).det) :
    Integrable (fun u : Fin 1 → ℝ => exp (-quadQ w u)) ∧
      ∫ u, exp (-quadQ w u) = (2 * π) ^ 1 * gaussBox w := by
  have hA : (covMat w).det = covMat w 0 0 := Matrix.det_fin_one _
  set A := covMat w 0 0 with hAdef
  have hA0 : 0 < A := hA ▸ hdet
  have hA2 : 0 < A / 2 := by positivity
  have hfun : (fun u : Fin 1 → ℝ => exp (-quadQ w u)) =
      (fun x : ℝ => exp (-(A / 2) * x ^ 2)) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
    funext u
    simp only [Function.comp_apply, MeasurableEquiv.funUnique_apply, quadQ_one, hAdef]
    rw [neg_mul]
    rfl
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      (integrable_exp_neg_mul_sq hA2)
  · rw [hfun]
    refine (hmp.integral_comp' (fun x : ℝ => exp (-(A / 2) * x ^ 2))).trans ?_
    rw [integral_gaussian]
    unfold gaussBox
    rw [hA, show (-((1 : ℕ) : ℝ) / 2) = -(1 / 2) by norm_num,
      show (-(1 : ℝ) / 2) = -(1 / 2) by ring, rpow_neg hA0.le, rpow_neg (by positivity),
      ← sqrt_eq_rpow, ← sqrt_eq_rpow, show π / (A / 2) = 2 * π / A by field_simp,
      sqrt_div' _ hA0.le]
    have hs : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
    have hss : sqrt (2 * π) ^ 2 = 2 * π := sq_sqrt (by positivity)
    have hsA : 0 < sqrt A := sqrt_pos.mpr hA0
    field_simp
    rw [hss]

lemma integral_exp_neg_quadQ_two {n : ℕ} (w : Fin n → Fin 2 → ℤ)
    (hdet : 0 < (covMat w).det) :
    Integrable (fun u : Fin 2 → ℝ => exp (-quadQ w u)) ∧
      ∫ u, exp (-quadQ w u) = (2 * π) ^ 2 * gaussBox w := by
  have hsym : covMat w 1 0 = covMat w 0 1 := by
    rw [covMat_apply, covMat_apply]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hD : (covMat w).det = covMat w 0 0 * covMat w 1 1 - covMat w 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hsym]; ring
  have h00 : 0 ≤ covMat w 0 0 := by
    rw [covMat_apply]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have h11 : 0 < covMat w 1 1 := by
    have : 0 < covMat w 0 0 * covMat w 1 1 := by nlinarith [sq_nonneg (covMat w 0 1)]
    exact pos_of_mul_pos_right this h00
  set a := covMat w 0 0 / 2
  set b := covMat w 0 1 / 2
  set c := covMat w 1 1 / 2
  have hc : 0 < c := by positivity
  have hd' : a * c - b ^ 2 = (covMat w).det / 4 := by rw [hD]; ring
  have hd : 0 < a * c - b ^ 2 := by rw [hd']; positivity
  set g : ℝ × ℝ → ℝ := fun p => exp (-(a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2)) with hg
  have hfun : (fun u : Fin 2 → ℝ => exp (-quadQ w u)) = g ∘ MeasurableEquiv.finTwoArrow := by
    funext u
    simp only [Function.comp_apply, hg, quadQ_two]
    rfl
  have hmp := volume_preserving_finTwoArrow ℝ
  have hgi : Integrable g := gauss2_integrable hc hd
  refine ⟨?_, ?_⟩
  · rw [hfun, hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    exact hgi
  · rw [hfun]
    rw [show (∫ u, (g ∘ MeasurableEquiv.finTwoArrow) u) =
        ∫ u, g (MeasurableEquiv.finTwoArrow u) from rfl, hmp.integral_comp',
      Measure.volume_eq_prod, integral_prod g hgi]
    simp only [hg]
    rw [gauss2_iter hc hd, hd']
    unfold gaussBox
    rw [show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, rpow_neg_one,
      show (-(1 : ℝ) / 2) = -(1 / 2) by ring, rpow_neg hdet.le, ← sqrt_eq_rpow,
      sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hs : 0 < sqrt (covMat w).det := sqrt_pos.mpr hdet
    field_simp

/-- **LEAF D** (note 20 G4 on `ℝ^k`, `k ∈ {1,2}`). `∫_{ℝ^k} e^{-uᵀΣu/2} du = (2π)^{k/2}(det Σ)^{-1/2}
= (2π)^k · gaussBox w`, and the integrand is integrable. `k = 1`: `integral_gaussian` through
`MeasurableEquiv.funUnique`; `k = 2`: `gauss2_iter` (engine/scratch/pnp-thmA/G4.lean) with
`a = Σ₀₀/2, b = Σ₀₁/2, c = Σ₁₁/2` (`covMat_quad_two`) and `MeasurableEquiv.finTwoArrow`
(volume-preserving: `MeasureTheory.volume_preserving_finTwoArrow`) + `integral_prod`;
integrability from `integrable_exp_neg_mul_sq` after the same completion of squares.
Estimated 120–200 lines; medium. -/
theorem integral_exp_neg_quadQ {n k : ℕ} (hk : k = 1 ∨ k = 2) (w : Fin n → Fin k → ℤ)
    (hdet : 0 < (covMat w).det) :
    Integrable (fun u : Fin k → ℝ => exp (-quadQ w u)) ∧
      ∫ u, exp (-quadQ w u) = (2 * π) ^ k * gaussBox w := by
  rcases hk with rfl | rfl
  · exact integral_exp_neg_quadQ_one w hdet
  · exact integral_exp_neg_quadQ_two w hdet

/-- **E** (lower bound, PROVED here; was a leaf) on the Gaussian mass). `k = 2`: `gaussBox_ge_two` gives exactly
`(2π)² G ≥ 24π/(K²n)`. `k = 1`: `gaussBox_ge_one` gives `2πG ≥ √(12π/(K²n))`, and `√x ≥ 2x` for
`x = 12π/(K²n) ≤ 1/4`. Estimated 30–60 lines; easy. -/
theorem gaussMass_ge {n k K : ℕ} (hk : k = 1 ∨ k = 2) (hK : 1 ≤ K) (w : Fin n → Fin k → ℤ)
    (hw : ∀ i j, |w i j| ≤ K) (hdet : 0 < (covMat w).det) (h48 : 48 * π ≤ (K : ℝ) ^ 2 * n) :
    24 * π / ((K : ℝ) ^ 2 * n) ≤ (2 * π) ^ k * gaussBox w := by
  have hKn : 0 < (K : ℝ) ^ 2 * n := lt_of_lt_of_le (by positivity) h48
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hKn
    · exact h
  have hK0 : 0 < K := by omega
  rcases hk with rfl | rfl
  · have hge := gaussBox_ge_one w le_rfl hn hK0 hw hdet
    rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, rpow_neg (by positivity), ← sqrt_eq_rpow,
      ← sqrt_eq_rpow] at hge
    set x := 6 / ((K : ℝ) ^ 2 * n) with hx
    have hx0 : 0 < x := by positivity
    have hx8 : 8 * π * x ≤ 1 := by
      rw [hx, mul_div_assoc', div_le_one hKn]; linarith
    have hs : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
    have hss : sqrt (2 * π) ^ 2 = 2 * π := sq_sqrt (by positivity)
    have e : 24 * π / ((K : ℝ) ^ 2 * n) = 4 * π * x := by rw [hx]; ring
    rw [e, pow_one]
    have h1 : 4 * π * x ≤ sqrt (2 * π) * sqrt x := by
      rw [← sqrt_mul (by positivity)]
      apply le_sqrt_of_sq_le
      have : (4 * π * x) ^ 2 = 2 * π * x * (8 * π * x) := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hx8
    have h2 : 2 * π * ((sqrt (2 * π))⁻¹ * sqrt x) = sqrt (2 * π) * sqrt x := by
      have hne : sqrt (2 * π) ≠ 0 := hs.ne'
      calc 2 * π * ((sqrt (2 * π))⁻¹ * sqrt x)
          = sqrt (2 * π) ^ 2 * (sqrt (2 * π))⁻¹ * sqrt x := by rw [hss]; ring
        _ = sqrt (2 * π) * sqrt x := by field_simp
    rw [← h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hge (by positivity))
  · have hge := gaussBox_ge_two w le_rfl hn hK0 hw hdet
    calc 24 * π / ((K : ℝ) ^ 2 * n) = (2 * π) ^ 2 * ((2 * π)⁻¹ * (12 / ((K : ℝ) ^ 2 * n))) := by
          field_simp; ring
      _ ≤ (2 * π) ^ 2 * gaussBox w := mul_le_mul_of_nonneg_left hge (by positivity)

/-- **LEAF F** (eventual real inequalities for `r = n^{-1/3}`). All conjuncts except the last are
`r → 0`, `n → ∞`; the last says `16π² e^{-κn^{1/3}/48} + 64π² 2^{-⌈κn⌉} + e^{-κn^{1/3}/24}(1+24π/(κn))
≤ 24π K^{-2} n^{-4/3}` eventually (`n r² = n^{1/3}`; use
`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` with `x = n^{1/3}`). Estimated 80–150 lines;
medium (pure real analysis, no measure theory). -/
theorem eventually_small (K : ℕ) (hK : 1 ≤ K) (κ : ℝ) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ r : ℝ, r = (n : ℝ) ^ (-(1 : ℝ) / 3) →
      2 * (K : ℝ) * r ≤ 1 ∧ ((K : ℝ) ^ 4 / 36 + (K : ℝ) ^ 2 / 3) * r ≤ 1 ∧ r ≤ 1 ∧ 4 ≤ n ∧
      2 ≤ κ * n ∧ 48 * π ≤ (K : ℝ) ^ 2 * n ∧
      (4 * π) ^ 2 * exp (-(κ * n * r ^ 2 / 48)) + 64 * π ^ 2 * (1 / 2) ^ ⌈κ * n⌉₊ +
          exp (-(κ * n * r ^ 2 / 24)) * (1 + 24 * π / (κ * n)) ≤
        r * (24 * π / ((K : ℝ) ^ 2 * n)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set A : ℝ := 80 * π ^ 2 + 1 + 12 * π with hA
  have hApos : 0 < A := by positivity
  set ε : ℝ := 24 * π / (A * (K : ℝ) ^ 2) with hε
  have hεpos : 0 < ε := div_pos (by positivity) (mul_pos hApos (pow_pos hKpos 2))
  have hx : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (4 : ℝ) * exp (-(κ / 48) * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ ε :=
    hx.eventually ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (κ / 48)
      (by positivity)).eventually (eventually_le_nhds hεpos))
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      max (max (2 * (K : ℝ)) ((K : ℝ) ^ 4 / 36 + (K : ℝ) ^ 2 / 3)) 1 ≤
        (n : ℝ) ^ ((1 : ℝ) / 3) :=
    hx.eventually (Filter.eventually_ge_atTop _)
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, max (max 4 (2 / κ)) (48 * π) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨N₀, hN⟩ := Filter.eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨N₀, fun n hn r hr => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hN n hn
  set x := (n : ℝ) ^ ((1 : ℝ) / 3) with hxdef
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) e2
  have hx2K : 2 * (K : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) e2
  have hxc : (K : ℝ) ^ 4 / 36 + (K : ℝ) ^ 2 / 3 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) e2
  have hn4 : (4 : ℝ) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) e3
  have hnκ : 2 / κ ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) e3
  have hn48 : 48 * π ≤ (n : ℝ) := le_trans (le_max_right _ _) e3
  have hxpos : 0 < x := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hrx : r = x⁻¹ := by
    rw [hr, hxdef, ← rpow_neg hnpos.le]; ring_nf
  have hnx : (n : ℝ) = x ^ 3 := by
    rw [hxdef, ← rpow_natCast, ← rpow_mul hnpos.le]; norm_num
  have hκn : 2 ≤ κ * n := (div_le_iff₀' hκ).1 hnκ
  have hκnpos : 0 < κ * n := by linarith
  refine ⟨?_, ?_, ?_, by exact_mod_cast hn4, hκn, ?_, ?_⟩
  · rw [hrx, mul_inv_le_iff₀ hxpos]; linarith
  · rw [hrx, mul_inv_le_iff₀ hxpos]; linarith
  · rw [hrx]; exact inv_le_one_of_one_le₀ hx1
  · exact le_trans hn48 (le_mul_of_one_le_left hnpos.le (one_le_pow₀ hK1))
  · have hnr2 : κ * n * r ^ 2 = κ * x := by
      rw [hrx, hnx]; field_simp
    rw [hnr2]
    set E := exp (-(κ * x / 48)) with hE
    have hxn : x ≤ n := by
      rw [hnx]
      have h2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
      calc x = x * 1 := (mul_one x).symm
        _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left h2 hxpos.le
        _ = x ^ 3 := by ring
    have hT2 : (1 / 2 : ℝ) ^ ⌈κ * n⌉₊ ≤ E := by
      have h12 : (1 / 2 : ℝ) ≤ exp (-1 / 48) := by
        have := add_one_le_exp (-1 / 48 : ℝ); linarith
      have hm : κ * x ≤ (⌈κ * n⌉₊ : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hxn hκ.le) (Nat.le_ceil _)
      calc (1 / 2 : ℝ) ^ ⌈κ * n⌉₊ ≤ exp (-1 / 48) ^ ⌈κ * n⌉₊ :=
            pow_le_pow_left₀ (by norm_num) h12 _
        _ = exp ((⌈κ * n⌉₊ : ℝ) * (-1 / 48)) := (exp_nat_mul _ _).symm
        _ ≤ E := by rw [hE]; exact exp_le_exp.2 (by linarith)
    have hT3 : exp (-(κ * x / 24)) ≤ E := by
      rw [hE]; exact exp_le_exp.2 (by nlinarith)
    have h24 : 24 * π / (κ * n) ≤ 12 * π := by
      rw [div_le_iff₀ hκnpos]; nlinarith [pi_pos]
    have hE0 : 0 < E := exp_pos _
    have b2 : 64 * π ^ 2 * (1 / 2 : ℝ) ^ ⌈κ * n⌉₊ ≤ 64 * π ^ 2 * E :=
      mul_le_mul_of_nonneg_left hT2 (by positivity)
    have b3 : exp (-(κ * x / 24)) * (1 + 24 * π / (κ * n)) ≤ E * (1 + 12 * π) :=
      mul_le_mul hT3 (by linarith) (by positivity) hE0.le
    have key : x ^ 4 * E ≤ ε := by
      have : x ^ (4 : ℝ) = x ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
      rw [← this, hE, show -(κ * x / 48) = -(κ / 48) * x by ring]
      exact e1
    have hfinal : A * E ≤ r * (24 * π / ((K : ℝ) ^ 2 * n)) := by
      rw [hrx, hnx, show x⁻¹ * (24 * π / ((K : ℝ) ^ 2 * x ^ 3)) = ε * A / x ^ 4 by
        rw [hε]; field_simp]
      rw [le_div_iff₀ (by positivity)]
      calc A * E * x ^ 4 = A * (x ^ 4 * E) := by ring
        _ ≤ A * ε := mul_le_mul_of_nonneg_left key hApos.le
        _ = ε * A := by ring
    have hAE : A * E = (4 * π) ^ 2 * E + 64 * π ^ 2 * E + E * (1 + 12 * π) := by
      rw [hA]; ring
    linarith [b2, b3, hfinal, hAE]

/-- **Discrete local limit theorem on the box `[1,B]^n`** (replaces note 20 Prop. E + note 19
A4/A6 as the input of Theorem A; see `23-lean-plan.md` §0a, session 3). For `k ∈ {1,2}`, weights
`w_i ∈ {-K..K}^k` with zero column sums, every unit class occurring at least `κn` times and
`B ≥ n`: `#{a ∈ [1,B]^n : Σ_i a_i w_i = 0} = B^{n-k} G (1 + O_{κ,K}(n^{-1/3}))`, with `G = gaussBox w`.
Route: exact torus identity `card_relations_eq_integral_real`, then the Dirichlet kernel
`D_B(φ)/B = χ(Bφ)·(φ/2)/sin(φ/2)` reduces the integrand to note 20's χ-products.
Proved from the leaves of section `LatticeLLTProof`. -/
theorem latticeLLT (k : ℕ) (hk : k = 1 ∨ k = 2) (K : ℕ) (hK : 1 ≤ K) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ B : ℕ, n ≤ B → ∀ w : Fin n → Fin k → ℤ,
      (∀ i j, |w i j| ≤ K) → (∀ j, ∑ i, w i j = 0) →
      (∀ c : Fin k → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
        κ * n ≤ ((univ.filter fun i => w i = c).card : ℝ)) →
      |(((loBox n B).filter fun a => ∀ j, ∑ i, w i j * a i = 0).card : ℝ) -
          (B : ℝ) ^ (n - k) * gaussBox w| ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 3) * (B : ℝ) ^ (n - k) * gaussBox w := by
  obtain ⟨N₀, hN₀⟩ := eventually_small K hK κ hκ
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = (K : ℝ) ^ 4 / 36 + (K : ℝ) ^ 2 / 3 := ⟨_, rfl⟩
  refine ⟨2 * c₁ + 1, N₀, ?_⟩
  intro n hn B hBn w hw hcol hU
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = (n : ℝ) ^ (-(1 : ℝ) / 3) := ⟨_, rfl⟩
  rw [← hr_def]
  obtain ⟨hKr, hc1r, hr1, hn4, hκn, h48, htail⟩ := hN₀ n hn r hr_def
  rw [← hc₁] at hc1r
  have hk2 : k ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hnpos : (0 : ℝ) < n := by linarith
  have hB4 : 4 ≤ B := le_trans hn4 hBn
  have hBR : (n : ℝ) ≤ B := by exact_mod_cast hBn
  have hBpos : (0 : ℝ) < B := by linarith
  have hrpos : 0 < r := by rw [hr_def]; exact rpow_pos_of_pos hnpos _
  have hr3 : r ^ 3 * n = 1 := by
    have : r ^ 3 = (n : ℝ)⁻¹ := by
      rw [hr_def, ← rpow_natCast, ← rpow_mul hnpos.le,
        show (-(1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
    rw [this, inv_mul_cancel₀ hnpos.ne']
  have hL : 0 < κ * n := by positivity
  have hdet : 0 < (covMat w).det := by
    rcases hk with rfl | rfl
    · exact covMat_det_pos_one w hL hU
    · exact covMat_det_pos_two w hL hU
  obtain ⟨hint, hM⟩ := integral_exp_neg_quadQ hk w hdet
  have hME := gaussMass_ge hk hK w hw hdet h48
  -- names for the integrals
  obtain ⟨M, hMdef⟩ : ∃ x, x = ∫ u, exp (-quadQ w u) := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ x, x = ∫ u in cubeR k (π * B), phiB B w u := ⟨_, rfl⟩
  obtain ⟨I₁, hI₁⟩ : ∃ x, x = ∫ u in cubeR k r, phiB B w u := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ x, x = ∫ u in cubeR k (2 * π) \ cubeR k r, phiB B w u := ⟨_, rfl⟩
  obtain ⟨I₃, hI₃⟩ : ∃ x, x = ∫ u in cubeR k (π * B) \ cubeR k (2 * π), phiB B w u :=
    ⟨_, rfl⟩
  obtain ⟨G₁, hG₁⟩ : ∃ x, x = ∫ u in cubeR k r, exp (-quadQ w u) := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ x, x = ∫ u in (cubeR k r)ᶜ, exp (-quadQ w u) := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ x : ℝ, x = (n : ℝ) * ((2 * (K : ℝ) * r) ^ 4 / 576 +
      (2 * (K : ℝ) * r) ^ 2 / (12 * (B : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hMval : M = (2 * π) ^ k * gaussBox w := by rw [hMdef, hM]
  -- the count and the Gaussian value in terms of `J` and `M`
  have hcard : ((((loBox n B).filter fun a => ∀ j, ∑ i, w i j * a i = 0).card : ℕ) : ℝ) =
      ((2 * π) ^ k)⁻¹ * ((B : ℝ) ^ (n - k) * J) := by
    rw [card_relations_eq_integral_real n B k w hcol, integral_torus_eq_scaled n k B (by omega) w, div_eq_mul_inv,
      ← pow_sub₀ _ hBpos.ne' (by omega : k ≤ n), hJdef]
  have hGB : gaussBox w = ((2 * π) ^ k)⁻¹ * M := by
    rw [hMval, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  -- region split
  have h2πr : r ≤ 2 * π := by linarith [pi_gt_three]
  have h2πB : 2 * π ≤ π * B := by
    have : (4 : ℝ) ≤ B := by exact_mod_cast hB4
    nlinarith [pi_pos]
  have hJsplit : J = I₁ + I₂ + I₃ := by
    rw [hJdef, hI₁, hI₂, hI₃,
      setIntegral_sdiff (measurableSet_cubeR k _) (integrableOn_phiB B w _) (cubeR_mono h2πB),
      setIntegral_sdiff (measurableSet_cubeR k _) (integrableOn_phiB B w _) (cubeR_mono h2πr)]
    ring
  have hMsplit : M = G₁ + G₂ := by
    rw [hMdef, hG₁, hG₂, integral_add_compl (measurableSet_cubeR k r) hint]
  -- the leaf bounds
  have hδle : δ ≤ c₁ * r := by
    have e1 : (n : ℝ) * ((2 * (K : ℝ) * r) ^ 4 / 576) = (K : ℝ) ^ 4 / 36 * r * (r ^ 3 * n) := by
      ring
    have hB1' : (1 : ℝ) ≤ B := by linarith
    have hnr : (n : ℝ) * r ≤ (B : ℝ) ^ 2 := by
      have h1 : (n : ℝ) * r ≤ n := mul_le_of_le_one_right hnpos.le hr1
      nlinarith only [h1, hBR, hB1']
    have h3 : (n : ℝ) * r ^ 2 / (B : ℝ) ^ 2 ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hnr hrpos.le]
    have e2 : (n : ℝ) * ((2 * (K : ℝ) * r) ^ 2 / (12 * (B : ℝ) ^ 2)) =
        (K : ℝ) ^ 2 / 3 * ((n : ℝ) * r ^ 2 / (B : ℝ) ^ 2) := by
      field_simp; ring
    rw [hδdef, mul_add, e1, hr3, mul_one, e2, hc₁]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2 / 3)
    linarith only [this]
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 := le_trans hδle hc1r
  have hb1 : |I₁ - G₁| ≤ 2 * δ * G₁ := by
    rw [hI₁, hG₁, hδdef]
    exact main_region_bound hk2 K B (by omega) w hw hrpos hKr (hδdef ▸ hδ1)
  have hb2 : |I₂| ≤ (4 * π) ^ k * exp (-(κ * n * r ^ 2 / 48)) := by
    rw [hI₂]; exact middle_region_bound hk B hB4 w hL hU hrpos h2πr
  have hm₀ : 2 ≤ ⌈κ * n⌉₊ := by
    have := Nat.le_ceil (κ * n)
    exact_mod_cast hκn.trans this
  have hb3 : |I₃| ≤ 64 * π ^ 2 * (1 / 2) ^ ⌈κ * n⌉₊ := by
    rw [hI₃]
    exact far_region_bound hk B (by omega) w hm₀ fun c h1 h2 => by
      exact_mod_cast Nat.ceil_le.mpr (hU c h1 h2)
  have hb4 : G₂ ≤ exp (-(κ * n * r ^ 2 / 24)) * (1 + 24 * π / (κ * n)) := by
    rw [hG₂]; exact gauss_tail_bound hk w hL hU hrpos
  have hG₁0 : 0 ≤ G₁ := by
    rw [hG₁]; exact setIntegral_nonneg (measurableSet_cubeR k r) fun u _ => (exp_pos _).le
  have hG₂0 : 0 ≤ G₂ := by
    rw [hG₂]; exact setIntegral_nonneg (measurableSet_cubeR k r).compl fun u _ => (exp_pos _).le
  have hG₁M : G₁ ≤ M := by linarith
  have h4π : (4 * π) ^ k ≤ (4 * π) ^ 2 :=
    pow_le_pow_right₀ (by linarith [pi_gt_three]) hk2
  have hb2' : |I₂| ≤ (4 * π) ^ 2 * exp (-(κ * n * r ^ 2 / 48)) :=
    hb2.trans (mul_le_mul_of_nonneg_right h4π (exp_pos _).le)
  have hprod : δ * G₁ ≤ c₁ * r * M :=
    mul_le_mul hδle hG₁M hG₁0 (by rw [hc₁]; positivity)
  have hrM : r * (24 * π / ((K : ℝ) ^ 2 * n)) ≤ r * M := by
    rw [hMval]; exact mul_le_mul_of_nonneg_left hME hrpos.le
  have key : |J - M| ≤ (2 * c₁ + 1) * r * M := by
    have e : J - M = (I₁ - G₁) + I₂ + I₃ - G₂ := by rw [hJsplit, hMsplit]; ring
    rw [e]
    have a1 := abs_le.mp hb1
    have a2 := abs_le.mp hb2'
    have a3 := abs_le.mp hb3
    rw [abs_le]
    constructor <;>
      linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hb4, hG₂0, hprod, hrM, htail]
  -- final
  have hD : 0 ≤ ((2 * π) ^ k)⁻¹ * (B : ℝ) ^ (n - k) := by positivity
  rw [hcard, hGB,
    show ((2 * π) ^ k)⁻¹ * ((B : ℝ) ^ (n - k) * J) - (B : ℝ) ^ (n - k) * (((2 * π) ^ k)⁻¹ * M)
      = ((2 * π) ^ k)⁻¹ * (B : ℝ) ^ (n - k) * (J - M) by ring,
    abs_mul, abs_of_nonneg hD]
  calc ((2 * π) ^ k)⁻¹ * (B : ℝ) ^ (n - k) * |J - M|
      ≤ ((2 * π) ^ k)⁻¹ * (B : ℝ) ^ (n - k) * ((2 * c₁ + 1) * r * M) :=
        mul_le_mul_of_nonneg_left key hD
    _ = (2 * c₁ + 1) * r * (B : ℝ) ^ (n - k) * (((2 * π) ^ k)⁻¹ * M) := by ring

end LatticeLLTProof


open Classical in
/-- The relation vectors counted in Theorem A: `y ≠ 0`, `Σ y_i = 0`, `⟨y,a⟩ = 0`,
`(y,0) ∈ L(a, M(a,e))`, `|y|² < R`, `(y,0) ∉ ℤ·e`. (Entries are bounded by `n` automatically
when `R ≤ n`.) -/
noncomputable def loRelations {n : ℕ} (a e : Fin n → ℤ) (R : ℝ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ => Icc (-(n : ℤ)) n).filter fun y =>
    y ≠ 0 ∧ ∑ i, y i = 0 ∧ ∑ i, y i * a i = 0 ∧ (y, (0 : ℤ)) ∈ loLattice a (loTarget a e) ∧
      ((∑ i, y i ^ 2 : ℤ) : ℝ) < R ∧ ∀ k : ℤ, (y, (0 : ℤ)) ≠ k • (e, (0 : ℤ))

/-- A counted relation defeats `Good(a,e)` once `R ≤ ‖e‖²` and `M(a,e) ≠ 0`. -/
theorem not_LOGood_of_mem_loRelations {n : ℕ} (a e y : Fin n → ℤ) (R : ℝ)
    (hR : R ≤ ∑ i, ((e i : ℤ) : ℝ) ^ 2) (hM : loTarget a e ≠ 0) (hy : y ∈ loRelations a e R) :
    ¬ LOGood a e := by
  simp only [loRelations, mem_filter] at hy
  obtain ⟨-, hy0, -, hya, -, hyR, -⟩ := hy
  refine not_LOGood_of_relation a e y hya hy0 hM ?_
  have : ((∑ i, y i ^ 2 : ℤ) : ℝ) ≤ ((∑ i, e i ^ 2 : ℤ) : ℝ) := by push_cast at hyR ⊢; linarith
  exact_mod_cast this

open Classical in
/-- `X(a) = #{y ∈ F : ⟨y,a⟩ = 0}` (note 19 A3). -/
noncomputable def relCount {n : ℕ} (F : Finset (Fin n → ℤ)) (a : Fin n → ℤ) : ℕ :=
  (F.filter fun y => ∑ i, y i * a i = 0).card

/-- Finite Chebyshev (note 19 A10). NOTE: needs `0 ≤ μ` (false for `μ < 0`). -/
theorem card_lt_half_mean_le {α : Type*} (s : Finset α) (X : α → ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hmean : ∑ a ∈ s, X a = μ * s.card) :
    ((s.filter fun a => X a < μ / 2).card : ℝ) * μ ^ 2 ≤ 4 * (∑ a ∈ s, X a ^ 2 - μ ^ 2 * s.card) := by
  have hexp : ∑ a ∈ s, (X a - μ) ^ 2 = ∑ a ∈ s, X a ^ 2 - μ ^ 2 * s.card := by
    have : ∀ a, (X a - μ) ^ 2 = X a ^ 2 - 2 * μ * X a + μ ^ 2 := fun a => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hmean]
    ring
  have h1 : ∑ a ∈ s.filter (fun a => X a < μ / 2), (X a - μ) ^ 2 ≤ ∑ a ∈ s, (X a - μ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have h2 : ∑ a ∈ s.filter (fun a => X a < μ / 2), μ ^ 2 / 4 ≤
      ∑ a ∈ s.filter (fun a => X a < μ / 2), (X a - μ) ^ 2 :=
    sum_le_sum fun a ha => by have := (mem_filter.1 ha).2; nlinarith
  rw [sum_const, nsmul_eq_mul] at h2
  linarith

theorem card_loBox (n B : ℕ) : (loBox n B).card = B ^ n := by
  simp [loBox, Fintype.card_piFinset]

open Classical in
theorem theoremA_of_family (d ε δ : ℝ) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hfam : ∀ D > 0, ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ B : ℕ,
      (2 : ℝ) ^ ((n : ℝ) / D) ≤ B → (B : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / d) →
      ∃ F : Finset (Fin n → ℤ),
        (∀ y ∈ F, y ≠ 0 ∧ ∑ i, y i = 0 ∧ ((∑ i, y i ^ 2 : ℤ) : ℝ) < (1 / 2 - δ) * n) ∧
        ∃ μ : ℝ, 4 * (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) ≤ μ ∧
          ∑ a ∈ loBox n B, (relCount F a : ℝ) = μ * (B : ℝ) ^ n ∧
          4 * (∑ a ∈ loBox n B, (relCount F a : ℝ) ^ 2 - μ ^ 2 * (B : ℝ) ^ n) ≤
            η * μ ^ 2 * (B : ℝ) ^ n) :
    ∀ D > 0, ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ B : ℕ,
      (2 : ℝ) ^ ((n : ℝ) / D) ≤ B → (B : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / d) →
      (((loBox n B).filter fun a => ¬ ∀ e : Fin n → ℤ, (∀ i, e i = 0 ∨ e i = 1) →
          (1 / 2 - δ) * (n : ℝ) ≤ ∑ i, ((e i : ℤ) : ℝ) →
          2 * (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) ≤ (loRelations a e ((1 / 2 - δ) * n)).card).card
          : ℝ) ≤ η * (B : ℝ) ^ n := by
  intro D hD η hη
  obtain ⟨N₀, hN⟩ := hfam D hD η hη
  refine ⟨max N₀ 1, fun n hn B hB1 hB2 => ?_⟩
  have hn0 : N₀ ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  obtain ⟨F, hF, μ, hμ, hsum, hvar⟩ := hN n hn0 B hB1 hB2
  have hμpos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set bad := (loBox n B).filter fun a => ¬ ∀ e : Fin n → ℤ, (∀ i, e i = 0 ∨ e i = 1) →
          (1 / 2 - δ) * (n : ℝ) ≤ ∑ i, ((e i : ℤ) : ℝ) →
          2 * (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) ≤ (loRelations a e ((1 / 2 - δ) * n)).card
  have hsub : bad ⊆ (loBox n B).filter (fun a => (relCount F a : ℝ) < μ / 2) := by
    intro a ha
    rw [mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    by_contra hlt
    push Not at hlt
    apply ha.2
    intro e he hsume
    have ha1 : ∀ i, 1 ≤ a i := by
      have := ha.1
      simp only [loBox, Fintype.mem_piFinset, mem_Icc] at this
      exact fun i => (this i).1
    have he0 : e ≠ 0 := by
      rintro rfl
      simp only [Pi.zero_apply, Int.cast_zero, sum_const_zero] at hsume
      have : (0 : ℝ) < (1 / 2 - δ) * n := mul_pos (by linarith) (by linarith)
      linarith
    have hM := loTarget_pos a e ha1 he he0
    have hcard : relCount F a ≤ (loRelations a e ((1 / 2 - δ) * n)).card := by
      unfold relCount
      apply card_le_card
      intro y hy
      rw [mem_filter] at hy
      obtain ⟨hy0, hysum, hynorm⟩ := hF y hy.1
      simp only [loRelations, mem_filter, Fintype.mem_piFinset, mem_Icc]
      refine ⟨fun i => ?_, hy0, hysum, hy.2, relation_mem_loLattice a _ y hy.2, hynorm,
        relation_not_mem_span_target a e y hy.2 hy0 hM.ne'⟩
      have hle : y i ^ 2 ≤ ∑ j, y j ^ 2 :=
        single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
      have hlt' : ((∑ j, y j ^ 2 : ℤ) : ℝ) < n := by nlinarith
      have : ∑ j, y j ^ 2 < (n : ℤ) := by exact_mod_cast hlt'
      constructor <;> nlinarith
    have hc : (relCount F a : ℝ) ≤ (loRelations a e ((1 / 2 - δ) * n)).card := by
      exact_mod_cast hcard
    linarith
  have hcheb := card_lt_half_mean_le (loBox n B) (fun a => (relCount F a : ℝ)) μ hμpos.le
    (by rw [card_loBox]; push_cast; exact hsum)
  rw [card_loBox] at hcheb
  push_cast at hcheb
  have hb : (bad.card : ℝ) ≤ ((loBox n B).filter (fun a => (relCount F a : ℝ) < μ / 2)).card := by
    exact_mod_cast card_le_card hsub
  have hμ2 : 0 < μ ^ 2 := by positivity
  have : (((loBox n B).filter (fun a => (relCount F a : ℝ) < μ / 2)).card : ℝ) * μ ^ 2 ≤
      (η * (B : ℝ) ^ n) * μ ^ 2 := by linarith
  have := le_of_mul_le_mul_right this hμ2
  linarith

theorem card_two_relations_le {n : ℕ} (B : ℕ) (y y' : Fin n → ℤ) (i₀ i₁ : Fin n)
    (hminor : y i₀ * y' i₁ - y i₁ * y' i₀ ≠ 0) :
    ((loBox n B).filter fun a => ∑ i, y i * a i = 0 ∧ ∑ i, y' i * a i = 0).card ≤ B ^ (n - 2) := by
  have hne : i₀ ≠ i₁ := by rintro rfl; exact hminor (by ring)
  let T := {j : Fin n // j ≠ i₀ ∧ j ≠ i₁}
  have hT : Fintype.card T = n - 2 := by
    rw [Fintype.card_subtype]
    have : (univ.filter fun j : Fin n => j ≠ i₀ ∧ j ≠ i₁) = univ \ {i₀, i₁} := by
      ext j; simp
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hne]
  have hbox : (Fintype.piFinset fun _ : T => Icc (1 : ℤ) B).card = B ^ (n - 2) := by
    simp [Fintype.card_piFinset, hT]
  rw [← hbox]
  refine card_le_card_of_injOn (fun a (j : T) => a j.1) ?_ ?_
  · intro a ha
    have ha' := (mem_filter.1 (mem_coe.1 ha)).1
    rw [loBox, Fintype.mem_piFinset] at ha'
    rw [mem_coe, Fintype.mem_piFinset]
    exact fun j => ha' j.1
  · intro a ha a' ha' heq
    simp only [coe_filter, Set.mem_ofPred_eq] at ha ha'
    have hoff : ∀ j, j ≠ i₀ ∧ j ≠ i₁ → a j = a' j := fun j hj => congrFun heq ⟨j, hj⟩
    have key : ∀ z : Fin n → ℤ, ∑ i, z i * a i = 0 → ∑ i, z i * a' i = 0 →
        z i₀ * (a i₀ - a' i₀) + z i₁ * (a i₁ - a' i₁) = 0 := by
      intro z h h'
      have : ∑ i, z i * (a i - a' i) = 0 := by
        simp only [mul_sub, sum_sub_distrib, h, h', sub_zero]
      rwa [Fintype.sum_eq_add i₀ i₁ hne (fun c hc => by rw [hoff c hc, sub_self, mul_zero])] at this
    have e1 := key y ha.2.1 ha'.2.1
    have e2 := key y' ha.2.2 ha'.2.2
    have d0 : (a i₀ - a' i₀) * (y i₀ * y' i₁ - y i₁ * y' i₀) = 0 := by
      linear_combination y' i₁ * e1 - y i₁ * e2
    have d1 : (a i₁ - a' i₁) * (y i₀ * y' i₁ - y i₁ * y' i₀) = 0 := by
      linear_combination y i₀ * e2 - y' i₀ * e1
    have h0 := (mul_eq_zero.1 d0).resolve_right hminor
    have h1 := (mul_eq_zero.1 d1).resolve_right hminor
    funext j
    by_cases hj0 : j = i₀
    · subst hj0; linarith
    by_cases hj1 : j = i₁
    · subst hj1; linarith
    exact hoff j ⟨hj0, hj1⟩


/-! ## Proof of Theorem A from `latticeLLT` (HFAM route, session 4, 2026-11-24)

Math (note 19 A1–A10). Fix `d > 1/c₀`, `ε > 0`. Put `ε₁ := min (ε/3) ((c₀ - 1/d)/3)`.
`exists_saddle` at `ω = 1/2` with error `ln 2 · ε₁` gives `s > 0`, `K` with `Q_K(s) < 1/2` and
`H := log θ_K(s) + s Q_K(s) ≥ ln 2 · (c₀ - ε₁)` (entropy of the truncated Gibbs law `G_{s,K}`
in nats); `K ≥ 1` since `H > 0`. **δ := (1/2 - Q_K(s))/2.**
**F := typeClass n K (roundCnt s K n)**: all `y ∈ {-K..K}^n` with exactly `n_k` entries equal to
`k`, where `n_k = ⌊π_k n⌋` (`k ≠ 0`), `n_0 = n - Σ_{k≠0} n_k`, `π = G_{s,K}` (`gibbs`).
Second moment: `Σ_a X² = Σ_{y,y'∈F} N₂(y,y')`, split into `y' = ±y` (≤ `N₁(y)`), typical pairs
(`latticeLLT` k = 2 + covariance `ρ = ⟨y,y'⟩/|y|²` small, `N₂ ≤ (1+x)N₁N₁'/Bⁿ`) and atypical pairs
(nonzero 2×2 minor ⟹ `N₂ ≤ B^{n-2}`; their number is `≤ |F|²/n²`).
All leaves (1, 2, 3, 4, 5, 6a, 6b, 7a, 7b, 8, 9a, 9b) are proved; leaves 2, 3, 4, 5, 7a, 7b were
proved in separate scratch files and merged here. -/

section HfamProof

open Real

/-- The statement of `PaperResults.latticeLLT`, verbatim, as a `Prop`. The theorem
`PaperResults.latticeLLT` is a term of this type; every result below that uses it takes
`hLLT : LatticeLLT` as an explicit hypothesis. -/
def LatticeLLT : Prop :=
  ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ K : ℕ, 1 ≤ K → ∀ κ : ℝ, 0 < κ →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ B : ℕ, n ≤ B → ∀ w : Fin n → Fin k → ℤ,
      (∀ i j, |w i j| ≤ K) → (∀ j, ∑ i, w i j = 0) →
      (∀ c : Fin k → ℤ, c ≠ 0 → (∀ j, |c j| ≤ 1) →
        κ * n ≤ ((univ.filter fun i => w i = c).card : ℝ)) →
      |(((loBox n B).filter fun a => ∀ j, ∑ i, w i j * a i = 0).card : ℝ) -
          (B : ℝ) ^ (n - k) * gaussBox w| ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 3) * (B : ℝ) ^ (n - k) * gaussBox w

/-! ### Definitions -/

/-- Truncated Gibbs law `G_{s,K}(k) = e^{-sk²}/θ_K(s)` (meaningful for `|k| ≤ K`). -/
noncomputable def gibbs (s : ℝ) (K : ℕ) (k : ℤ) : ℝ := Real.exp (-s * (k : ℝ) ^ 2) / thetaK s K

/-- Rounded type `π⁽ⁿ⁾` (note 19 L5/A2): `n_k = ⌊π_k n⌋` for `k ≠ 0`, `n_0 = n - Σ_{k≠0} n_k`. -/
noncomputable def roundCnt (s : ℝ) (K n : ℕ) (k : ℤ) : ℕ :=
  if k = 0 then n - ∑ j ∈ (Icc (-(K : ℤ)) K).erase 0, ⌊gibbs s K j * n⌋₊
  else ⌊gibbs s K k * n⌋₊

/-- Type class: vectors in `{-K..K}^n` with exactly `c k` entries equal to `k`, `|k| ≤ K`. -/
def typeClass (n K : ℕ) (c : ℤ → ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ => Icc (-(K : ℤ)) K).filter fun y =>
    ∀ k ∈ Icc (-(K : ℤ)) K, (univ.filter fun i => y i = k).card = c k

/-- `Σ_k n_k k²`, the common value of `|y|²` on the type class. -/
noncomputable def typeSq (s : ℝ) (K n : ℕ) : ℝ :=
  ∑ k ∈ Icc (-(K : ℤ)) K, (roundCnt s K n k : ℝ) * (k : ℝ) ^ 2

/-- Joint type counts `N_{ab}(y,y') = #{i : y_i = a, y'_i = b}`. -/
def jointCnt {n : ℕ} (y y' : Fin n → ℤ) (a b : ℤ) : ℕ :=
  (univ.filter fun i => y i = a ∧ y' i = b).card

/-- `(y,y')` is `ξ`-typical: `|N_{ab}/n - (c_a/n)(c_b/n)| ≤ ξ` for all `|a|,|b| ≤ K`. -/
def IsTypical (n K : ℕ) (c : ℤ → ℕ) (ξ : ℝ) (y y' : Fin n → ℤ) : Prop :=
  ∀ a ∈ Icc (-(K : ℤ)) K, ∀ b ∈ Icc (-(K : ℤ)) K,
    |(jointCnt y y' a b : ℝ) * n - (c a : ℝ) * c b| ≤ ξ * (n : ℝ) ^ 2

/-- `N₁(y) = #{a ∈ [1,B]^n : ⟨y,a⟩ = 0}`. -/
def relN1 {n : ℕ} (B : ℕ) (y : Fin n → ℤ) : ℕ :=
  ((loBox n B).filter fun a => ∑ i, y i * a i = 0).card

/-- `N₂(y,y') = #{a ∈ [1,B]^n : ⟨y,a⟩ = ⟨y',a⟩ = 0}`. -/
def relN2 {n : ℕ} (B : ℕ) (y y' : Fin n → ℤ) : ℕ :=
  ((loBox n B).filter fun a => ∑ i, y i * a i = 0 ∧ ∑ i, y' i * a i = 0).card

/-- `y` as an `n × 1` weight matrix (input of `latticeLLT`, `k = 1`). -/
def col {n : ℕ} (y : Fin n → ℤ) : Fin n → Fin 1 → ℤ := fun i _ => y i

/-- `(y, y')` as an `n × 2` weight matrix (input of `latticeLLT`, `k = 2`). -/
def pairMat {n : ℕ} (y y' : Fin n → ℤ) : Fin n → Fin 2 → ℤ := fun i => ![y i, y' i]

/-! ### Small facts (proved) -/

theorem gibbs_pos (s : ℝ) (K : ℕ) (k : ℤ) : 0 < gibbs s K k :=
  div_pos (Real.exp_pos _) (thetaK_pos s K)

theorem gibbs_neg (s : ℝ) (K : ℕ) (k : ℤ) : gibbs s K (-k) = gibbs s K k := by
  simp [gibbs]

theorem roundCnt_neg (s : ℝ) (K n : ℕ) (k : ℤ) : roundCnt s K n (-k) = roundCnt s K n k := by
  unfold roundCnt; simp [gibbs_neg]

/-! ### Leaves (all proved) -/

/-- PROVED here (was LEAF 1; easy, ~30 lines). `c₀ > 0`: for `s ≤ 1/2`, `θ(s) ≥ 1 + 2e^{-s} ≥ 2`, so
`f(s) ≥ 1`; for `s ≥ 1/2`, `f(s) ≥ s/(2 ln 2) ≥ 1/(4 ln 2)`. -/
theorem loC0_pos : 0 < loC0 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have key : ∀ s : Set.Ioi (0 : ℝ), (1 / 4 : ℝ) ≤ fOmega (1 / 2) s := by
    rintro ⟨s, hs⟩
    rw [Set.mem_Ioi] at hs
    simp only [fOmega]
    have hθ1 := one_le_theta hs
    have hlogb0 : 0 ≤ Real.logb 2 (theta s) := Real.logb_nonneg (by norm_num) hθ1
    have hlin : 0 ≤ s * (1 / 2) / Real.log 2 := by positivity
    by_cases h : s ≤ 1 / 2
    · have hI : Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by
        ext k; simp only [mem_Icc, mem_insert, mem_singleton]; omega
      have hK1 : thetaK s 1 = Real.exp (-s * ((-1 : ℤ) : ℝ) ^ 2) +
          (Real.exp (-s * ((0 : ℤ) : ℝ) ^ 2) + Real.exp (-s * ((1 : ℤ) : ℝ) ^ 2)) := by
        rw [thetaK, hI, sum_insert (by decide), sum_insert (by decide), sum_singleton]
      have he := Real.add_one_le_exp (-s)
      have hθ2 : 2 ≤ theta s := by
        refine le_trans ?_ (thetaK_le_theta hs 1)
        rw [hK1]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]; norm_num
        linarith
      have : 1 ≤ Real.logb 2 (theta s) := by
        rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hθ2
      linarith
    · push Not at h
      have : 1 / 4 ≤ s * (1 / 2) / Real.log 2 := by
        rw [le_div_iff₀ hl2]; nlinarith
      linarith
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  have h := le_ciInf key
  have e : loC0 = ⨅ s : Set.Ioi (0 : ℝ), fOmega (1 / 2) s := rfl
  rw [e]; linarith

/-- Helper for LEAF 2: the truncated Gibbs weights sum to `1`. -/
theorem sum_gibbs (s : ℝ) (K : ℕ) : ∑ k ∈ Icc (-(K : ℤ)) K, gibbs s K k = 1 := by
  simp only [gibbs, ← sum_div]
  exact div_self (thetaK_pos s K).ne'

/-- Helper for LEAF 2: `Σ_k G(k) k² = Q_K(s)`. -/
theorem sum_gibbs_mul_sq (s : ℝ) (K : ℕ) :
    ∑ k ∈ Icc (-(K : ℤ)) K, gibbs s K k * (k : ℝ) ^ 2 = qK s K := by
  simp only [gibbs, qK, momK, div_mul_eq_mul_div, ← sum_div]
  congr 1
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- LEAF 2 (easy–moderate, ~80 lines). Rounded type: total mass `n`, second moment
`Σ n_k k² ≤ n Q_K(s)`, and `n_k ≥ π_k n - 1` (for `k = 0`: `n_0 ≥ π_0 n`). Uses
`Σ_{|k|≤K} π_k = 1` and `Σ π_k k² = Q_K(s)`. -/
theorem roundCnt_spec (s : ℝ) (K n : ℕ) :
    ∑ k ∈ Icc (-(K : ℤ)) K, roundCnt s K n k = n ∧
    typeSq s K n ≤ n * qK s K ∧
    ∀ k ∈ Icc (-(K : ℤ)) K, gibbs s K k * n - 1 ≤ (roundCnt s K n k : ℝ) := by
  set S := (Icc (-(K : ℤ)) K).erase 0 with hS
  have h0 : (0 : ℤ) ∈ Icc (-(K : ℤ)) K := by simp
  have hg1 : gibbs s K 0 + ∑ j ∈ S, gibbs s K j = 1 := by
    rw [hS, add_sum_erase _ _ h0]; exact sum_gibbs s K
  have hfle : ((∑ j ∈ S, ⌊gibbs s K j * n⌋₊ : ℕ) : ℝ) ≤ ∑ j ∈ S, gibbs s K j * n := by
    push_cast
    exact sum_le_sum fun j _ => Nat.floor_le (by have := gibbs_pos s K j; positivity)
  have hSn : ∑ j ∈ S, gibbs s K j * n ≤ n := by
    rw [← sum_mul]
    have := (gibbs_pos s K 0).le
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hle : ∑ j ∈ S, ⌊gibbs s K j * n⌋₊ ≤ n := by
    exact_mod_cast hfle.trans hSn
  have hr0 : roundCnt s K n 0 = n - ∑ j ∈ S, ⌊gibbs s K j * n⌋₊ := by
    simp [roundCnt, hS]
  have hrk : ∀ k, k ≠ 0 → roundCnt s K n k = ⌊gibbs s K k * n⌋₊ := by
    intro k hk; simp [roundCnt, hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [← add_sum_erase _ _ h0, ← hS, hr0,
      sum_congr rfl fun j hj => hrk j (ne_of_mem_erase hj)]
    exact Nat.sub_add_cancel hle
  · rw [typeSq, ← sum_gibbs_mul_sq, mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp
    · rw [hrk k hk]
      have hf : (⌊gibbs s K k * n⌋₊ : ℝ) ≤ gibbs s K k * n :=
        Nat.floor_le (by have := gibbs_pos s K k; positivity)
      have hsq : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
      nlinarith
  · intro k _
    by_cases hk : k = 0
    · subst hk
      rw [hr0, Nat.cast_sub hle]
      have : gibbs s K 0 * n = n - ∑ j ∈ S, gibbs s K j * n := by
        rw [← sum_mul]; have := hg1; nlinarith
      linarith
    · rw [hrk k hk]
      have := Nat.lt_floor_add_one (gibbs s K k * n)
      linarith

/-- LEAF 3 (easy–moderate, ~80 lines). Members of a symmetric type class: `Σ y = 0`
(`sum_eq_zero_of_symmetric`), `|y|² = Σ_k c_k k²` (fiberwise sum), `|y_i| ≤ K`,
and `y ≠ 0` when `c 1 ≥ 1`. -/
theorem typeClass_spec (n K : ℕ) (c : ℤ → ℕ) (hc : ∀ k, c (-k) = c k) (y : Fin n → ℤ)
    (hy : y ∈ typeClass n K c) :
    ∑ i, y i = 0 ∧
    ∑ i, (y i : ℝ) ^ 2 = ∑ k ∈ Icc (-(K : ℤ)) K, (c k : ℝ) * (k : ℝ) ^ 2 ∧
    (∀ i, |y i| ≤ (K : ℤ)) ∧ (1 ≤ K → 1 ≤ c 1 → y ≠ 0) := by
  simp only [typeClass, mem_filter, Fintype.mem_piFinset] at hy
  obtain ⟨hmem, hcnt⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply sum_eq_zero_of_symmetric
    intro k
    by_cases hk : k ∈ Icc (-(K : ℤ)) K
    · have hk' : -k ∈ Icc (-(K : ℤ)) K := by
        simp only [mem_Icc] at hk ⊢; omega
      rw [hcnt k hk, hcnt (-k) hk', hc]
    · have hk' : -k ∉ Icc (-(K : ℤ)) K := by
        simp only [mem_Icc] at hk ⊢; omega
      have e1 : (univ.filter fun i => y i = k) = ∅ :=
        filter_false_of_mem fun i _ (h : y i = k) => hk (h ▸ hmem i)
      have e2 : (univ.filter fun i => y i = -k) = ∅ :=
        filter_false_of_mem fun i _ (h : y i = -k) => hk' (h ▸ hmem i)
      rw [e1, e2]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Icc (-(K : ℤ)) K)
      (fun i _ => hmem i)]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]), sum_const, nsmul_eq_mul,
      hcnt k hk]
  · intro i; exact abs_le.mpr (mem_Icc.mp (hmem i))
  · intro hK h1 hy0
    have h1m : (1 : ℤ) ∈ Icc (-(K : ℤ)) K := by simp only [mem_Icc]; omega
    have hpos : 0 < (univ.filter fun i => y i = 1).card := by rw [hcnt 1 h1m]; omega
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    have := (mem_filter.mp hi).2
    rw [hy0] at this
    simp at this

/-! ### Helpers for LEAF 4 (`card_typeClass_ge`) -/

section Leaf4Helpers

open Nat

theorem card_filter_get_eq_count (l : List ℤ) (k : ℤ) :
    (univ.filter fun i : Fin l.length => l.get i = k).card = l.count k := by
  have h1 : (univ.val.map l.get : Multiset ℤ) = (l : Multiset ℤ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  rw [← Multiset.coe_count, ← h1, Multiset.count_map, card_def, filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

theorem exists_mem_typeClass (n K : ℕ) (c : ℤ → ℕ)
    (hc : ∑ k ∈ Icc (-(K : ℤ)) K, c k = n) : ∃ y, y ∈ typeClass n K c := by
  obtain ⟨L, hL⟩ : ∃ L : List ℤ,
      L = (Icc (-(K : ℤ)) K).toList.flatMap fun k => List.replicate (c k) k := ⟨_, rfl⟩
  have hlen : L.length = n := by
    rw [hL, List.length_flatMap, ← hc, ← Finset.sum_map_toList]
    simp
  have hmem : ∀ x ∈ L, x ∈ Icc (-(K : ℤ)) K := by
    intro x hx
    rw [hL, List.mem_flatMap] at hx
    obtain ⟨k, hk, hx⟩ := hx
    rw [List.mem_replicate] at hx
    rw [hx.2]; exact (Finset.mem_toList).mp hk
  have hcount : ∀ k ∈ Icc (-(K : ℤ)) K, L.count k = c k := by
    intro k hk
    rw [hL, List.count_flatMap]
    have := Finset.sum_map_toList (Icc (-(K : ℤ)) K)
      (fun j => List.count k (List.replicate (c j) j))
    simp only [Function.comp_def]
    rw [this]
    simp [List.count_replicate, hk]
  subst hlen
  refine ⟨fun i => L.get i, ?_⟩
  simp only [typeClass, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => hmem _ (List.get_mem _ _), fun k hk => ?_⟩
  rw [card_filter_get_eq_count, hcount k hk]

theorem factorial_le_prod_mul_card_typeClass (n K : ℕ) (c : ℤ → ℕ)
    (hc : ∑ k ∈ Icc (-(K : ℤ)) K, c k = n) :
    n ! ≤ (∏ k ∈ Icc (-(K : ℤ)) K, (c k)!) * (typeClass n K c).card := by
  classical
  obtain ⟨y₀, hy₀⟩ := exists_mem_typeClass n K c hc
  have hy₀' := hy₀
  simp only [typeClass, mem_filter, Fintype.mem_piFinset] at hy₀'
  obtain ⟨hval, hcnt⟩ := hy₀'
  set f : Equiv.Perm (Fin n) → (Fin n → ℤ) := fun σ => y₀ ∘ σ with hf
  have hsub : (univ : Finset (Equiv.Perm (Fin n))).image f ⊆ typeClass n K c := by
    intro y hy
    obtain ⟨σ, -, rfl⟩ := mem_image.mp hy
    simp only [typeClass, mem_filter, Fintype.mem_piFinset, hf, Function.comp_apply]
    refine ⟨fun i => hval (σ i), fun k hk => ?_⟩
    rw [← hcnt k hk, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (σ.subtypeEquiv fun _ => Iff.rfl)
  have hstab : Fintype.card {g : Equiv.Perm (Fin n) // y₀ ∘ ⇑g = y₀} ≤
      ∏ k ∈ Icc (-(K : ℤ)) K, (c k)! := by
    rw [DomMulAct.stabilizer_card']
    have hsub2 : univ.image y₀ ⊆ Icc (-(K : ℤ)) K := by
      intro k hk
      obtain ⟨i, -, rfl⟩ := mem_image.mp hk
      exact hval i
    calc ∏ i ∈ univ.image y₀, (Fintype.card {a // y₀ a = i})!
        = ∏ i ∈ univ.image y₀, (c i)! := by
          refine prod_congr rfl fun i hi => ?_
          rw [Fintype.card_subtype, hcnt i (hsub2 hi)]
      _ ≤ ∏ k ∈ Icc (-(K : ℤ)) K, (c k)! :=
          prod_le_prod_of_subset_of_one_le hsub2 fun i _ _ => Nat.one_le_iff_ne_zero.mpr
            (Nat.factorial_ne_zero _)
  have hfib : ∀ y ∈ (univ : Finset (Equiv.Perm (Fin n))).image f,
      (univ.filter fun σ => f σ = y).card ≤ ∏ k ∈ Icc (-(K : ℤ)) K, (c k)! := by
    intro y hy
    obtain ⟨σ₀, -, rfl⟩ := mem_image.mp hy
    refine le_trans ?_ hstab
    rw [← Fintype.card_subtype]
    refine Fintype.card_le_of_injective
      (fun σ => ⟨σ.1 * σ₀⁻¹, ?_⟩) ?_
    · funext x
      have := congrFun σ.2 (σ₀⁻¹ x)
      simpa [hf, Equiv.Perm.coe_mul] using this
    · intro a b hab
      simp only [Subtype.mk.injEq, mul_left_inj] at hab
      exact Subtype.ext hab
  calc n ! = (univ : Finset (Equiv.Perm (Fin n))).card := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (∏ k ∈ Icc (-(K : ℤ)) K, (c k)!) * ((univ : Finset (Equiv.Perm (Fin n))).image f).card :=
        card_le_mul_card_image _ _ hfib
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card hsub)

theorem log_factorial_ge (m : ℕ) : (m : ℝ) * Real.log m - m ≤ Real.log (m ! : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hf] at h
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at this
  linarith

theorem log_factorial_le (m : ℕ) :
    Real.log (m ! : ℝ) ≤ 1 + Real.log (m + 1) + m * Real.log m - m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hanti := Stirling.log_stirlingSeq'_antitone (Nat.zero_le (m - 1))
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add,
    Nat.sub_add_cancel hm] at hanti
  rw [Stirling.log_stirlingSeq_formula, Stirling.log_stirlingSeq_formula] at hanti
  rw [Real.log_mul (by norm_num) hmpos.ne', Real.log_div hmpos.ne' (Real.exp_pos 1).ne',
    Real.log_exp] at hanti
  simp at hanti
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hlm1 : Real.log m ≤ Real.log (m + 1) := Real.log_le_log hmpos (by linarith)
  nlinarith

/-- `c (log a - log c) ≥ c - c²/a` (with `0 log 0 = 0`). -/
theorem mul_log_sub_log_ge {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) :
    c - c ^ 2 / a ≤ c * (Real.log a - Real.log c) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have h := Real.log_le_sub_one_of_pos (div_pos hc ha)
  rw [Real.log_div hc.ne' ha.ne'] at h
  have : c * (c / a - 1) = c ^ 2 / a - c := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hc.le]

/-- Entropy of a rounded type, in the form needed for LEAF 4. -/
theorem entropy_round_ge (I : Finset ℤ) (p : ℤ → ℝ) (c : ℤ → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ k ∈ I, 0 < p k) (hp1 : ∑ k ∈ I, p k = 1) (hc : ∑ k ∈ I, (c k : ℝ) = n)
    (hlow : ∀ k ∈ I, p k * n - 1 ≤ c k) :
    ∑ k ∈ I, (c k : ℝ) * (-Real.log (p k)) - ∑ k ∈ I, (I.card : ℝ) ^ 2 / p k ≤
      n * Real.log n - ∑ k ∈ I, (c k : ℝ) * Real.log (c k) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdev : ∀ k ∈ I, ((c k : ℝ) - p k * n) ^ 2 ≤ (I.card : ℝ) ^ 2 := by
    intro k hk
    have hlo : -1 ≤ (c k : ℝ) - p k * n := by linarith [hlow k hk]
    have hzero : ∑ j ∈ I, ((c j : ℝ) - p j * n) = 0 := by
      rw [sum_sub_distrib, ← sum_mul, hc, hp1]; ring
    have hsplit := add_sum_erase I (fun j => (c j : ℝ) - p j * n) hk
    have herase : -(((I.erase k).card : ℕ) : ℝ) ≤ ∑ j ∈ I.erase k, ((c j : ℝ) - p j * n) := by
      have := sum_le_sum (s := I.erase k) (f := fun _ => (-1 : ℝ))
        (g := fun j => (c j : ℝ) - p j * n)
        (fun j hj => by linarith [hlow j (mem_of_mem_erase hj)])
      simpa using this
    rw [card_erase_of_mem hk] at herase
    have hcard : 1 ≤ I.card := card_pos.mpr ⟨k, hk⟩
    have hcR : ((I.card - 1 : ℕ) : ℝ) = (I.card : ℝ) - 1 := by
      rw [Nat.cast_sub hcard, Nat.cast_one]
    rw [hcR] at herase
    have hcard1 : (1 : ℝ) ≤ I.card := by exact_mod_cast hcard
    have hhi : (c k : ℝ) - p k * n ≤ I.card := by linarith
    nlinarith
  have key : ∀ k ∈ I, (c k : ℝ) * (-Real.log (p k)) - (I.card : ℝ) ^ 2 / p k +
      (p k * n - c k) ≤ (c k : ℝ) * Real.log n - (c k : ℝ) * Real.log (c k) := by
    intro k hk
    have hpk := hp k hk
    have ha : 0 < p k * n := by positivity
    have h1 := mul_log_sub_log_ge (Nat.cast_nonneg (c k)) ha
    rw [Real.log_mul hpk.ne' (by positivity)] at h1
    have h2 : (c k : ℝ) - (c k : ℝ) ^ 2 / (p k * n) =
        -(((c k : ℝ) - p k * n) ^ 2 / (p k * n)) + (p k * n - c k) := by
      field_simp; ring
    have h3 : ((c k : ℝ) - p k * n) ^ 2 / (p k * n) ≤ (I.card : ℝ) ^ 2 / p k := by
      calc ((c k : ℝ) - p k * n) ^ 2 / (p k * n) ≤ ((c k : ℝ) - p k * n) ^ 2 / p k := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) hpk
            nlinarith
        _ ≤ (I.card : ℝ) ^ 2 / p k := div_le_div_of_nonneg_right (hdev k hk) hpk.le
    nlinarith
  have hs := sum_le_sum key
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, hp1,
    ← sum_mul, hc] at hs
  linarith

end Leaf4Helpers

/-- LEAF 4 (hard, ~200 lines; note 19 L5/A2). Size of the rounded type class:
`|F| ≥ exp(n (H - τ))` for large `n`, `H = log θ_K(s) + s Q_K(s)` = entropy of `G_{s,K}` (nats).
Route: `|T(π⁽ⁿ⁾)| = n!/Π n_k!` is the largest of `≤ (n+1)^{2K+1}` multinomial terms of
`(Σ_k π⁽ⁿ⁾_k)^n = 1`, so `|T| ≥ (n+1)^{-(2K+1)} e^{n H(π⁽ⁿ⁾)}`, and `H(π⁽ⁿ⁾) → H(π)`
(`|π⁽ⁿ⁾_k - π_k| ≤ 2K/n`); or Stirling bounds on `n!/Π n_k!`. -/
theorem card_typeClass_ge (s : ℝ) (hs : 0 < s) (K : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Real.exp (n * (Real.log (thetaK s K) + s * qK s K - τ)) ≤
        ((typeClass n K (roundCnt s K n)).card : ℝ) := by
  set I := Icc (-(K : ℤ)) K with hI
  set p := gibbs s K with hp
  set m : ℝ := (I.card : ℝ) with hm
  have hm1 : 1 ≤ m := by
    rw [hm]; exact_mod_cast card_pos.mpr ⟨0, by simp [hI]⟩
  have hppos : ∀ k, 0 < p k := gibbs_pos s K
  have hθ := thetaK_pos s K
  have hp1 : ∑ k ∈ I, p k = 1 := by
    rw [hp]; simp only [gibbs]; rw [← sum_div]; exact div_self hθ.ne'
  have hpq : ∑ k ∈ I, p k * (k : ℝ) ^ 2 = qK s K := by
    rw [hp]; simp only [gibbs, qK, momK]; rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hlogp : ∀ k, -Real.log (p k) = Real.log (thetaK s K) + s * (k : ℝ) ^ 2 := by
    intro k
    rw [hp]; simp only [gibbs]
    rw [Real.log_div (Real.exp_pos _).ne' hθ.ne', Real.log_exp]; ring
  set A : ℝ := s * ∑ k ∈ I, (k : ℝ) ^ 2 + ∑ k ∈ I, m ^ 2 / p k + m with hA
  have hτm : 0 < τ / (4 * m) := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound hτm)
  refine ⟨max 1 (max ⌈X⌉₊ ⌈2 * A / τ⌉₊), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnX : X ≤ (n : ℝ) + 1 := by
    have : ⌈X⌉₊ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
    have := (Nat.le_ceil X).trans (by exact_mod_cast this : (⌈X⌉₊ : ℝ) ≤ n)
    linarith
  have hnA : 2 * A / τ ≤ n := by
    have : ⌈2 * A / τ⌉₊ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hnA' : 2 * A ≤ τ * n := by
    rw [div_le_iff₀ hτ] at hnA; linarith
  have hlogn : Real.log ((n : ℝ) + 1) ≤ τ / (4 * m) * ((n : ℝ) + 1) := by
    have := hX _ hnX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
      at this
    exact (le_abs_self _).trans this
  obtain ⟨hsum, -, hlow⟩ := roundCnt_spec s K n
  set c := roundCnt s K n with hc
  have hcomb := factorial_le_prod_mul_card_typeClass n K c hsum
  have hcombR : ((Nat.factorial n : ℕ) : ℝ) ≤ (∏ k ∈ I, ((Nat.factorial (c k) : ℕ) : ℝ)) * ((typeClass n K c).card : ℝ) := by
    exact_mod_cast hcomb
  have hfpos : (0 : ℝ) < (Nat.factorial n : ℕ) := by exact_mod_cast Nat.factorial_pos n
  have hPpos : (0 : ℝ) < ∏ k ∈ I, ((Nat.factorial (c k) : ℕ) : ℝ) :=
    prod_pos fun k _ => by exact_mod_cast Nat.factorial_pos _
  have hT : (0 : ℝ) < (typeClass n K c).card := by
    by_contra h
    push Not at h
    have : (∏ k ∈ I, ((Nat.factorial (c k) : ℕ) : ℝ)) * ((typeClass n K c).card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hPpos.le h
    linarith
  rw [← Real.le_log_iff_exp_le hT]
  have hlogT : Real.log (Nat.factorial n : ℕ) - ∑ k ∈ I, Real.log (Nat.factorial (c k) : ℕ) ≤
      Real.log (typeClass n K c).card := by
    have := Real.log_le_log hfpos hcombR
    rw [Real.log_mul hPpos.ne' hT.ne', Real.log_prod (fun k _ => by positivity)] at this
    linarith
  have h1 := log_factorial_ge n
  have h2 : ∑ k ∈ I, Real.log (Nat.factorial (c k) : ℕ) ≤
      ∑ k ∈ I, (1 + Real.log ((c k : ℝ) + 1) + (c k : ℝ) * Real.log (c k) - c k) :=
    sum_le_sum fun k _ => log_factorial_le (c k)
  have hcR : ∑ k ∈ I, (c k : ℝ) = n := by exact_mod_cast hsum
  have h3 : ∑ k ∈ I, Real.log ((c k : ℝ) + 1) ≤ m * Real.log ((n : ℝ) + 1) := by
    have := sum_le_sum (s := I) (f := fun k => Real.log ((c k : ℝ) + 1))
      (g := fun _ => Real.log ((n : ℝ) + 1)) fun k hk => by
        have hle : c k ≤ n := by
          rw [← hsum]; exact single_le_sum (fun _ _ => Nat.zero_le _) hk
        have : (c k : ℝ) ≤ n := by exact_mod_cast hle
        exact Real.log_le_log (by positivity) (by linarith)
    simpa [hm] using this
  have hsplit : ∑ k ∈ I, (1 + Real.log ((c k : ℝ) + 1) + (c k : ℝ) * Real.log (c k) - c k) =
      m + ∑ k ∈ I, Real.log ((c k : ℝ) + 1) + ∑ k ∈ I, (c k : ℝ) * Real.log (c k) - n := by
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, hcR]; simp [hm]
  have hcore := entropy_round_ge I p c n hn1 (fun k _ => hppos k) hp1 hcR
    (fun k hk => by have := hlow k hk; rw [hp]; linarith)
  have h4 : ∑ k ∈ I, (c k : ℝ) * (-Real.log (p k)) ≥
      n * Real.log (thetaK s K) + s * (n * qK s K - ∑ k ∈ I, (k : ℝ) ^ 2) := by
    simp only [hlogp, mul_add, sum_add_distrib]
    rw [← sum_mul, hcR]
    have hsq : n * qK s K - ∑ k ∈ I, (k : ℝ) ^ 2 ≤ ∑ k ∈ I, (c k : ℝ) * (k : ℝ) ^ 2 := by
      rw [← hpq, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun k hk => ?_
      have := hlow k hk
      have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
      have h5 := mul_le_mul_of_nonneg_right this hk2
      have e : (p k * n - 1) * (k : ℝ) ^ 2 = n * (p k * (k : ℝ) ^ 2) - (k : ℝ) ^ 2 := by ring
      rw [hp] at e ⊢
      linarith
    have : ∑ k ∈ I, (c k : ℝ) * (s * (k : ℝ) ^ 2) = s * ∑ k ∈ I, (c k : ℝ) * (k : ℝ) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hsq hs.le
    linarith
  have hmlog : m * Real.log ((n : ℝ) + 1) ≤ τ * n / 2 := by
    have := mul_le_mul_of_nonneg_left hlogn (by linarith : (0 : ℝ) ≤ m)
    have e : m * (τ / (4 * m) * ((n : ℝ) + 1)) = τ * (n + 1) / 4 := by
      field_simp
    have : τ ≤ τ * n := le_mul_of_one_le_right hτ.le hnR
    linarith
  have hA' : s * (n * qK s K - ∑ k ∈ I, (k : ℝ) ^ 2) = s * n * qK s K - s * ∑ k ∈ I, (k : ℝ) ^ 2 := by
    ring
  have hgoal : (n : ℝ) * (Real.log (thetaK s K) + s * qK s K - τ) =
      n * Real.log (thetaK s K) + s * n * qK s K - τ * n := by ring
  rw [hgoal]
  linarith

/-! ### Helpers for LEAF 5 (Chernoff bound under the product Gibbs law) -/

/-- Chernoff bound for a product law on `T^n`: if `h` is centred under `q` and `|h| ≤ 1`, then
for `0 ≤ l ≤ 1`, `P(Σ h(z_i) ≥ t) ≤ exp(n l² - l t)`. -/
theorem chernoff_piFinset {α : Type*} (T : Finset α) (q h : α → ℝ)
    (hq : ∀ u ∈ T, 0 ≤ q u) (hq1 : ∑ u ∈ T, q u = 1) (hh : ∀ u ∈ T, |h u| ≤ 1)
    (hc : ∑ u ∈ T, q u * h u = 0) (n : ℕ) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (t : ℝ) :
    ∑ z ∈ Fintype.piFinset (fun _ : Fin n => T),
        (∏ i, q (z i)) * (if t ≤ ∑ i, h (z i) then (1 : ℝ) else 0) ≤
      Real.exp (n * l ^ 2 - l * t) := by
  have hstep : ∑ u ∈ T, q u * Real.exp (l * h u) ≤ Real.exp (l ^ 2) := by
    have h1 : ∀ u ∈ T, q u * Real.exp (l * h u) ≤ q u * (1 + l * h u) + q u * l ^ 2 := by
      intro u hu
      have hhu := hh u hu
      have hx : |l * h u| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hl0]
        calc l * |h u| ≤ 1 * 1 := mul_le_mul hl1 hhu (abs_nonneg _) zero_le_one
          _ = 1 := by norm_num
      have he := Real.abs_exp_sub_one_sub_id_le hx
      have hsq : (l * h u) ^ 2 ≤ l ^ 2 := by
        have h2 : h u ^ 2 ≤ 1 := by
          have : |h u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (h u)]
          rwa [sq_abs] at this
        rw [mul_pow]; nlinarith [sq_nonneg l]
      have he' : Real.exp (l * h u) ≤ 1 + l * h u + l ^ 2 := by
        have := (abs_le.1 he).2
        linarith
      have := mul_le_mul_of_nonneg_left he' (hq u hu)
      linarith
    calc ∑ u ∈ T, q u * Real.exp (l * h u)
        ≤ ∑ u ∈ T, (q u * (1 + l * h u) + q u * l ^ 2) := sum_le_sum h1
      _ = 1 + l ^ 2 := by
          have e1 : ∑ u ∈ T, (q u * (1 + l * h u) + q u * l ^ 2)
              = ∑ u ∈ T, q u + l * ∑ u ∈ T, q u * h u + (∑ u ∈ T, q u) * l ^ 2 := by
            rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun u _ => by ring
          rw [e1, hq1, hc]; ring
      _ ≤ Real.exp (l ^ 2) := by linarith [Real.add_one_le_exp (l ^ 2)]
  have hnn : 0 ≤ ∑ u ∈ T, q u * Real.exp (l * h u) :=
    sum_nonneg fun u hu => mul_nonneg (hq u hu) (Real.exp_pos _).le
  calc _ ≤ ∑ z ∈ Fintype.piFinset (fun _ : Fin n => T),
        Real.exp (-(l * t)) * ∏ i, (q (z i) * Real.exp (l * h (z i))) := by
        apply sum_le_sum
        intro z hz
        rw [Fintype.mem_piFinset] at hz
        have hw : 0 ≤ ∏ i, q (z i) := prod_nonneg fun i _ => hq _ (hz i)
        rw [prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, mul_comm (Real.exp _), mul_assoc,
          ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hw
        split_ifs with ht
        · apply Real.one_le_exp
          rw [← mul_sum]
          nlinarith [mul_le_mul_of_nonneg_left ht hl0]
        · exact (Real.exp_pos _).le
    _ = Real.exp (-(l * t)) * (∑ u ∈ T, q u * Real.exp (l * h u)) ^ n := by
        rw [← mul_sum, sum_pow']
    _ ≤ Real.exp (-(l * t)) * Real.exp (l ^ 2) ^ n := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

theorem gibbs_le_one (s : ℝ) (K : ℕ) (a : ℤ) (ha : a ∈ Icc (-(K : ℤ)) K) : gibbs s K a ≤ 1 := by
  rw [← sum_gibbs s K]
  exact single_le_sum (fun k _ => (gibbs_pos s K k).le) ha

theorem card_Icc_neg (K : ℕ) : (Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

/-- The rounded counts are within `2K + 1` of `π_a n`. -/
theorem roundCnt_close (s : ℝ) (K n : ℕ) (a : ℤ) (ha : a ∈ Icc (-(K : ℤ)) K) :
    |(roundCnt s K n a : ℝ) - gibbs s K a * n| ≤ 2 * K + 1 := by
  obtain ⟨h1, -, h3⟩ := roundCnt_spec s K n
  have hsum : ∑ k ∈ Icc (-(K : ℤ)) K, (roundCnt s K n k : ℝ) = n := by exact_mod_cast h1
  rw [← add_sum_erase _ _ ha] at hsum
  have hg := sum_gibbs s K
  rw [← add_sum_erase _ _ ha] at hg
  have hlow : ∑ k ∈ (Icc (-(K : ℤ)) K).erase a, (gibbs s K k * n - 1) ≤
      ∑ k ∈ (Icc (-(K : ℤ)) K).erase a, (roundCnt s K n k : ℝ) :=
    sum_le_sum fun k hk => h3 k (mem_of_mem_erase hk)
  rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem ha,
    card_Icc_neg] at hlow
  have e : (∑ k ∈ (Icc (-(K : ℤ)) K).erase a, gibbs s K k) * n = n - gibbs s K a * n := by
    rw [show (∑ k ∈ (Icc (-(K : ℤ)) K).erase a, gibbs s K k) = 1 - gibbs s K a by linarith]
    ring
  rw [e] at hlow
  push_cast at hlow
  have := h3 a ha
  rw [abs_le]; constructor <;> nlinarith

theorem roundCnt_le (s : ℝ) (K n : ℕ) (a : ℤ) (ha : a ∈ Icc (-(K : ℤ)) K) :
    (roundCnt s K n a : ℝ) ≤ n := by
  have h1 := (roundCnt_spec s K n).1
  have : roundCnt s K n a ≤ n :=
    (single_le_sum (f := fun k => roundCnt s K n k) (fun _ _ => Nat.zero_le _) ha).trans h1.le
  exact_mod_cast this

/-- On the rounded type class, the Gibbs weight is at least `e^{-nH}`. -/
theorem exp_neg_le_prod_gibbs (s : ℝ) (hs : 0 < s) (K n : ℕ) (y : Fin n → ℤ)
    (hy : y ∈ typeClass n K (roundCnt s K n)) :
    Real.exp (-(n * (Real.log (thetaK s K) + s * qK s K))) ≤ ∏ i, gibbs s K (y i) := by
  rw [typeClass, mem_filter, Fintype.mem_piFinset] at hy
  obtain ⟨hmem, hcnt⟩ := hy
  have hsq : ∑ i, ((y i : ℤ) : ℝ) ^ 2 = typeSq s K n := by
    rw [typeSq, ← sum_fiberwise_of_maps_to (s := univ) (t := Icc (-(K : ℤ)) K) (g := y)
      (fun i _ => hmem i)]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2]), sum_const, nsmul_eq_mul,
      hcnt k hk]
  have hQ := (roundCnt_spec s K n).2.1
  have hθ := thetaK_pos s K
  have hprod : ∏ i, gibbs s K (y i) =
      Real.exp (∑ i, -s * ((y i : ℤ) : ℝ) ^ 2) / thetaK s K ^ n := by
    simp only [gibbs]
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, Real.exp_sum]
  have hpow : thetaK s K ^ n = Real.exp (n * Real.log (thetaK s K)) := by
    rw [Real.exp_nat_mul, Real.exp_log hθ]
  rw [hprod, le_div_iff₀ (pow_pos hθ n), hpow, ← Real.exp_add, ← mul_sum, hsq]
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left hQ hs.le]

open Classical in
/-- Union + Chernoff bound: under the product law `(G ⊗ G)^n`, the probability that some joint
count deviates from its mean by `≥ nδ` is at most `2 (2K+1)² e^{-nδ²/4}`. -/
theorem sum_bad_le (s : ℝ) (K n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ z ∈ Fintype.piFinset (fun _ : Fin n => Icc (-(K : ℤ)) K ×ˢ Icc (-(K : ℤ)) K),
      (∏ i, (gibbs s K (z i).1 * gibbs s K (z i).2)) *
        (if ∃ ab ∈ Icc (-(K : ℤ)) K ×ˢ Icc (-(K : ℤ)) K,
            n * δ ≤ |∑ i, ((if z i = ab then (1 : ℝ) else 0) -
              gibbs s K ab.1 * gibbs s K ab.2)| then (1 : ℝ) else 0)
      ≤ 2 * ((Icc (-(K : ℤ)) K ×ˢ Icc (-(K : ℤ)) K).card : ℝ) * Real.exp (-(n * δ ^ 2 / 4)) := by
  set T := Icc (-(K : ℤ)) K ×ˢ Icc (-(K : ℤ)) K with hT
  let q : ℤ × ℤ → ℝ := fun u => gibbs s K u.1 * gibbs s K u.2
  let H : ℤ × ℤ → ℤ × ℤ → ℝ := fun ab u => (if u = ab then (1 : ℝ) else 0) - q ab
  have hq0 : ∀ u ∈ T, 0 ≤ q u := fun u _ => (mul_pos (gibbs_pos _ _ _) (gibbs_pos _ _ _)).le
  have hq1 : ∑ u ∈ T, q u = 1 := by
    rw [hT, sum_product, ← sum_mul_sum, sum_gibbs, one_mul]
  have hqle : ∀ ab ∈ T, q ab ≤ 1 := fun ab hab => hq1 ▸ single_le_sum hq0 hab
  have hH : ∀ ab ∈ T, ∀ u ∈ T, |H ab u| ≤ 1 := by
    intro ab hab u _
    have h0 := hq0 ab hab
    have h1 := hqle ab hab
    simp only [H]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hHc : ∀ ab ∈ T, ∑ u ∈ T, q u * H ab u = 0 := by
    intro ab hab
    simp only [H, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_mul, hq1,
      sum_ite_eq', hab, ite_true]
    ring
  have hl0 : 0 ≤ δ / 2 := by linarith
  have hl1 : δ / 2 ≤ 1 := by linarith
  have hexp : Real.exp (n * (δ / 2) ^ 2 - δ / 2 * (n * δ)) = Real.exp (-(n * δ ^ 2 / 4)) := by
    congr 1; ring
  have hplus : ∀ ab ∈ T, ∑ z ∈ Fintype.piFinset (fun _ : Fin n => T),
      (∏ i, q (z i)) * (if n * δ ≤ ∑ i, H ab (z i) then (1 : ℝ) else 0) ≤
        Real.exp (-(n * δ ^ 2 / 4)) := fun ab hab =>
    hexp ▸ chernoff_piFinset T q (H ab) hq0 hq1 (hH ab hab) (hHc ab hab) n hl0 hl1 _
  have hminus : ∀ ab ∈ T, ∑ z ∈ Fintype.piFinset (fun _ : Fin n => T),
      (∏ i, q (z i)) * (if n * δ ≤ ∑ i, -H ab (z i) then (1 : ℝ) else 0) ≤
        Real.exp (-(n * δ ^ 2 / 4)) := by
    intro ab hab
    refine hexp ▸ chernoff_piFinset T q (fun u => -H ab u) hq0 hq1
      (fun u hu => by rw [abs_neg]; exact hH ab hab u hu) ?_ n hl0 hl1 _
    simp only [mul_neg, sum_neg_distrib, hHc ab hab, neg_zero]
  calc _ ≤ ∑ z ∈ Fintype.piFinset (fun _ : Fin n => T), ∑ ab ∈ T,
        ((∏ i, q (z i)) * (if n * δ ≤ ∑ i, H ab (z i) then (1 : ℝ) else 0) +
          (∏ i, q (z i)) * (if n * δ ≤ ∑ i, -H ab (z i) then (1 : ℝ) else 0)) := by
        apply sum_le_sum
        intro z hz
        rw [Fintype.mem_piFinset] at hz
        have hw : 0 ≤ ∏ i, q (z i) := prod_nonneg fun i _ => hq0 _ (hz i)
        have hnn : ∀ ab ∈ T, 0 ≤ (∏ i, q (z i)) *
            (if n * δ ≤ ∑ i, H ab (z i) then (1 : ℝ) else 0) +
            (∏ i, q (z i)) * (if n * δ ≤ ∑ i, -H ab (z i) then (1 : ℝ) else 0) := by
          intro ab _
          apply add_nonneg <;> apply mul_nonneg hw <;> split_ifs <;> norm_num
        split_ifs with hb
        · obtain ⟨ab, hab, habs⟩ := hb
          refine le_trans ?_ (single_le_sum hnn hab)
          rw [le_abs] at habs
          rw [sum_neg_distrib]
          change n * δ ≤ ∑ i, H ab (z i) ∨ n * δ ≤ -∑ i, H ab (z i) at habs
          rcases habs with h | h
          · rw [ite_eq_left h, mul_one]
            have : 0 ≤ (∏ i, q (z i)) *
                (if n * δ ≤ -∑ i, H ab (z i) then (1 : ℝ) else 0) := by
              apply mul_nonneg hw; split_ifs <;> norm_num
            exact le_add_of_nonneg_right this
          · rw [ite_eq_left h, mul_one]
            have : 0 ≤ (∏ i, q (z i)) *
                (if n * δ ≤ ∑ i, H ab (z i) then (1 : ℝ) else 0) := by
              apply mul_nonneg hw; split_ifs <;> norm_num
            exact le_add_of_nonneg_left this
        · rw [mul_zero]; exact sum_nonneg hnn
    _ = ∑ ab ∈ T, (∑ z ∈ Fintype.piFinset (fun _ : Fin n => T),
          (∏ i, q (z i)) * (if n * δ ≤ ∑ i, H ab (z i) then (1 : ℝ) else 0) +
        ∑ z ∈ Fintype.piFinset (fun _ : Fin n => T),
          (∏ i, q (z i)) * (if n * δ ≤ ∑ i, -H ab (z i) then (1 : ℝ) else 0)) := by
        rw [sum_comm]; exact sum_congr rfl fun ab _ => sum_add_distrib
    _ ≤ ∑ ab ∈ T, (Real.exp (-(n * δ ^ 2 / 4)) + Real.exp (-(n * δ ^ 2 / 4))) :=
        sum_le_sum fun ab hab => add_le_add (hplus ab hab) (hminus ab hab)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem eventually_sq_mul_le_exp (C ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (n : ℝ) ^ 2 * C ≤ Real.exp (n * ε) := by
  refine ⟨⌈6 * |C| / ε ^ 3⌉₊, fun n hn => ?_⟩
  have hn' : 6 * |C| / ε ^ 3 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 := Real.pow_div_factorial_le_exp (n * ε) (mul_nonneg hn0 hε.le) 3
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at h3
  have h1 : 6 * |C| ≤ ε ^ 3 * n := by rw [div_le_iff₀ (by positivity)] at hn'; linarith
  have h2 : (n : ℝ) ^ 2 * C ≤ (n : ℝ) ^ 2 * |C| :=
    mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity)
  have h4 : (n : ℝ) ^ 2 * (6 * |C|) ≤ (n : ℝ) ^ 2 * (ε ^ 3 * n) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : (n * ε) ^ 3 / 6 = (n : ℝ) ^ 2 * (ε ^ 3 * n) / 6 := by ring
  rw [h5] at h3
  linarith

open Classical in
/-- LEAF 5 (hard, ~250 lines; note 19 A9′). Atypical pairs are rare: their number is at most
`|F|²/n²` for large `n`. Route: pairs of joint type `p` number `≤ e^{n H(p)}`, `|F|² ≥
(n+1)^{-2m} e^{2nH(π⁽ⁿ⁾)}`, `H(p) = 2H(π⁽ⁿ⁾) - D(p‖π⁽ⁿ⁾⊗π⁽ⁿ⁾)` (marginals are `π⁽ⁿ⁾`),
`pinsker`: `D ≥ ‖p - π⁽ⁿ⁾⊗π⁽ⁿ⁾‖₁²/2 ≥ ξ²/2`; at most `(n+1)^{m²}` joint types, `m = 2K+1`.
So the fraction is `≤ (n+1)^{m²+2m} e^{-nξ²/2} ≤ 1/n²` eventually. (Alternatively: Hoeffding for
sampling without replacement, since `y'` is a uniform permutation of a fixed vector.) -/
theorem card_atypical_le (s : ℝ) (hs : 0 < s) (K : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (n : ℝ) ^ 2 * ((((typeClass n K (roundCnt s K n)) ×ˢ (typeClass n K (roundCnt s K n))).filter
          fun p => ¬ IsTypical n K (roundCnt s K n) ξ p.1 p.2).card : ℝ) ≤
        ((typeClass n K (roundCnt s K n)).card : ℝ) ^ 2 := by
  -- Proof: change of measure to the product law `(G ⊗ G)^n` (weight `≥ e^{-2nH}` on `F × F`),
  -- a Chernoff bound for each joint count (`sum_bad_le`), and `|F| ≥ e^{n(H - δ²/16)}` (LEAF 4).
  set S := Icc (-(K : ℤ)) K with hS
  set δ : ℝ := min (ξ / 2) 1 with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδξ : δ ≤ ξ / 2 := min_le_left _ _
  set C : ℝ := 2 * ((S ×ˢ S).card : ℝ) with hC
  set m : ℝ := 2 * (K : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  obtain ⟨N4, hN4⟩ := card_typeClass_ge s hs K (δ ^ 2 / 16) (by positivity)
  obtain ⟨N5, hN5⟩ := eventually_sq_mul_le_exp C (δ ^ 2 / 8) (by positivity)
  refine ⟨max (max N4 N5) (max 1 ⌈4 * m / ξ⌉₊), fun n hn => ?_⟩
  have hn4 : N4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn5 : N5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnm : 4 * m / ξ ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmn : 4 * m ≤ ξ * n := by rw [div_le_iff₀ hξ] at hnm; linarith
  set c := roundCnt s K n with hc
  set F := typeClass n K c with hF
  set A := (F ×ˢ F).filter fun p => ¬ IsTypical n K c ξ p.1 p.2 with hA
  set H0 := Real.log (thetaK s K) + s * qK s K with hH0
  let zip : (Fin n → ℤ) × (Fin n → ℤ) → Fin n → ℤ × ℤ := fun p i => (p.1 i, p.2 i)
  let w : (Fin n → ℤ × ℤ) → ℝ := fun z => ∏ i, (gibbs s K (z i).1 * gibbs s K (z i).2)
  let bad : (Fin n → ℤ × ℤ) → Prop := fun z => ∃ ab ∈ S ×ˢ S,
      n * δ ≤ |∑ i, ((if z i = ab then (1 : ℝ) else 0) - gibbs s K ab.1 * gibbs s K ab.2)|
  -- weight lower bound on `F × F`
  have hwF : ∀ p ∈ A, Real.exp (-(2 * n * H0)) ≤ w (zip p) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 (mem_filter.1 hp).1
    have h1 : Real.exp (-(n * H0)) ≤ ∏ i, gibbs s K (p.1 i) :=
      exp_neg_le_prod_gibbs s hs K n p.1 hp1
    have h2 : Real.exp (-(n * H0)) ≤ ∏ i, gibbs s K (p.2 i) :=
      exp_neg_le_prod_gibbs s hs K n p.2 hp2
    have e : w (zip p) = (∏ i, gibbs s K (p.1 i)) * ∏ i, gibbs s K (p.2 i) := prod_mul_distrib
    rw [e, show -(2 * n * H0) = -(n * H0) + -(n * H0) by ring, Real.exp_add]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (prod_nonneg fun i _ => (gibbs_pos _ _ _).le)
  -- atypical pairs are bad for the product law
  have hbad : ∀ p ∈ A, bad (zip p) := by
    intro p hp
    obtain ⟨_, hnt⟩ := mem_filter.1 hp
    simp only [IsTypical, not_forall, not_le, exists_prop] at hnt
    obtain ⟨a, ha, b, hb, hlt⟩ := hnt
    refine ⟨(a, b), mem_product.2 ⟨ha, hb⟩, ?_⟩
    show (n : ℝ) * δ ≤
      |∑ i, ((if zip p i = (a, b) then (1 : ℝ) else 0) - gibbs s K a * gibbs s K b)|
    have hN : ∑ i, ((if zip p i = (a, b) then (1 : ℝ) else 0) - gibbs s K a * gibbs s K b)
        = (jointCnt p.1 p.2 a b : ℝ) - n * (gibbs s K a * gibbs s K b) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, jointCnt,
        natCast_card_filter]
      simp only [zip, Prod.mk.injEq]
    rw [hN]
    have hca : |(c a : ℝ) - gibbs s K a * n| ≤ m := roundCnt_close s K n a ha
    have hcb : |(c b : ℝ) - gibbs s K b * n| ≤ m := roundCnt_close s K n b hb
    have hcbn : (c b : ℝ) ≤ n := roundCnt_le s K n b hb
    have hcb0 : (0 : ℝ) ≤ c b := Nat.cast_nonneg _
    have hga0 : 0 ≤ gibbs s K a := (gibbs_pos s K a).le
    have hga1 : gibbs s K a ≤ 1 := gibbs_le_one s K a ha
    have hE : |(c a : ℝ) * c b - n ^ 2 * (gibbs s K a * gibbs s K b)| ≤ 2 * m * n := by
      rw [show (c a : ℝ) * c b - n ^ 2 * (gibbs s K a * gibbs s K b) =
        ((c a : ℝ) - gibbs s K a * n) * c b + (n * gibbs s K a) * ((c b : ℝ) - gibbs s K b * n)
        by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hcb0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ n * gibbs s K a)]
      have h1 : |(c a : ℝ) - gibbs s K a * n| * c b ≤ m * n := mul_le_mul hca hcbn hcb0 hm0.le
      have h2 : (n : ℝ) * gibbs s K a * |(c b : ℝ) - gibbs s K b * n| ≤ n * m :=
        mul_le_mul (by nlinarith) hcb (abs_nonneg _) hnpos.le
      linarith
    have htri : |(jointCnt p.1 p.2 a b : ℝ) * n - c a * c b| ≤
        |(jointCnt p.1 p.2 a b : ℝ) - n * (gibbs s K a * gibbs s K b)| * n + 2 * m * n := by
      rw [show (jointCnt p.1 p.2 a b : ℝ) * n - c a * c b =
        ((jointCnt p.1 p.2 a b : ℝ) - n * (gibbs s K a * gibbs s K b)) * n -
          ((c a : ℝ) * c b - n ^ 2 * (gibbs s K a * gibbs s K b)) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hnpos]; linarith
    have h3 := lt_of_lt_of_le hlt htri
    have h4 : ξ * n < |(jointCnt p.1 p.2 a b : ℝ) - n * (gibbs s K a * gibbs s K b)| + 2 * m := by
      by_contra hcon; push Not at hcon
      nlinarith
    nlinarith
  -- change of measure + Chernoff
  have hsum : (A.card : ℝ) * Real.exp (-(2 * n * H0)) ≤ C * Real.exp (-(n * δ ^ 2 / 4)) := by
    calc (A.card : ℝ) * Real.exp (-(2 * n * H0)) = ∑ p ∈ A, Real.exp (-(2 * n * H0)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ A, w (zip p) * (if bad (zip p) then (1 : ℝ) else 0) := by
          apply sum_le_sum; intro p hp; rw [ite_eq_left (hbad p hp), mul_one]; exact hwF p hp
      _ = ∑ z ∈ A.image zip, w z * (if bad z then (1 : ℝ) else 0) := by
          rw [sum_image]; intro p _ p' _ h
          exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
            (funext fun i => congrArg Prod.snd (congrFun h i))
      _ ≤ ∑ z ∈ Fintype.piFinset (fun _ : Fin n => S ×ˢ S),
            w z * (if bad z then (1 : ℝ) else 0) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro z hz
            obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
            obtain ⟨hp1, hp2⟩ := mem_product.1 (mem_filter.1 hp).1
            rw [hF, typeClass, mem_filter, Fintype.mem_piFinset] at hp1 hp2
            rw [Fintype.mem_piFinset]; intro i
            exact mem_product.2 ⟨hp1.1 i, hp2.1 i⟩
          · intro z _ _
            exact mul_nonneg
              (prod_nonneg fun i _ => (mul_pos (gibbs_pos _ _ _) (gibbs_pos _ _ _)).le)
              (by split_ifs <;> norm_num)
      _ ≤ C * Real.exp (-(n * δ ^ 2 / 4)) := by
          convert sum_bad_le s K n δ hδ0.le hδ1
  have hcardA : (A.card : ℝ) ≤ C * Real.exp (-(n * δ ^ 2 / 4)) * Real.exp (2 * n * H0) := by
    have := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (2 * n * H0)).le
    rwa [mul_assoc, ← Real.exp_add, show -(2 * n * H0) + 2 * n * H0 = 0 by ring, Real.exp_zero,
      mul_one] at this
  have hF4 : Real.exp (n * (H0 - δ ^ 2 / 16)) ≤ (F.card : ℝ) := hN4 n hn4
  have hF5 : (n : ℝ) ^ 2 * C ≤ Real.exp (n * (δ ^ 2 / 8)) := hN5 n hn5
  calc (n : ℝ) ^ 2 * A.card
      ≤ (n : ℝ) ^ 2 * (C * Real.exp (-(n * δ ^ 2 / 4)) * Real.exp (2 * n * H0)) :=
        mul_le_mul_of_nonneg_left hcardA (by positivity)
    _ = ((n : ℝ) ^ 2 * C) * Real.exp (-(n * δ ^ 2 / 4)) * Real.exp (2 * n * H0) := by ring
    _ ≤ Real.exp (n * (δ ^ 2 / 8)) * Real.exp (-(n * δ ^ 2 / 4)) * Real.exp (2 * n * H0) := by
        gcongr
    _ = Real.exp (n * (H0 - δ ^ 2 / 16)) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ (F.card : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hF4 2

/-- PROVED here (was LEAF 6a; easy, ~25 lines). `k = 1`: `det Σ = S/12`, so `G = 1/√(2π S/12)`. -/
theorem gaussBox_one_eq {m : ℕ} (w : Fin m → Fin 1 → ℤ) (h : 0 < ∑ i, ((w i 0 : ℤ) : ℝ) ^ 2) :
    gaussBox w = 1 / Real.sqrt (2 * π * ((∑ i, ((w i 0 : ℤ) : ℝ) ^ 2) / 12)) := by
  have hd : (covMat w).det = (∑ i, ((w i 0 : ℤ) : ℝ) ^ 2) / 12 := by
    rw [Matrix.det_fin_one, covMat_apply]; simp only [sq]; ring
  unfold gaussBox
  rw [hd, show -((1 : ℕ) : ℝ) / 2 = -(1 / 2) by norm_num, show (-(1 : ℝ) / 2) = -(1 / 2) by norm_num,
    ← Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, one_div]

/-- PROVED here (was LEAF 6b; easy, ~30 lines). `k = 2`: `det Σ = (S₀S₁ - P²)/144`, so
`G = 1/(2π √((S₀S₁ - P²)/144))`. -/
theorem gaussBox_two_eq {m : ℕ} (w : Fin m → Fin 2 → ℤ)
    (h : 0 < (∑ i, ((w i 0 : ℤ) : ℝ) ^ 2) * (∑ i, ((w i 1 : ℤ) : ℝ) ^ 2) -
      (∑ i, ((w i 0 : ℤ) : ℝ) * (w i 1 : ℤ)) ^ 2) :
    gaussBox w = 1 / (2 * π * Real.sqrt (((∑ i, ((w i 0 : ℤ) : ℝ) ^ 2) *
      (∑ i, ((w i 1 : ℤ) : ℝ) ^ 2) - (∑ i, ((w i 0 : ℤ) : ℝ) * (w i 1 : ℤ)) ^ 2) / 144)) := by
  have hsym : ∑ i, ((w i 1 : ℤ) : ℝ) * (w i 0 : ℤ) = ∑ i, ((w i 0 : ℤ) : ℝ) * (w i 1 : ℤ) :=
    sum_congr rfl fun i _ => mul_comm _ _
  have hd : (covMat w).det = ((∑ i, ((w i 0 : ℤ) : ℝ) ^ 2) * (∑ i, ((w i 1 : ℤ) : ℝ) ^ 2) -
      (∑ i, ((w i 0 : ℤ) : ℝ) * (w i 1 : ℤ)) ^ 2) / 144 := by
    rw [Matrix.det_fin_two, covMat_apply, covMat_apply, covMat_apply, covMat_apply, hsym]
    simp only [sq]; ring
  have hD : 0 < ((∑ i, ((w i 0 : ℤ) : ℝ) ^ 2) * (∑ i, ((w i 1 : ℤ) : ℝ) ^ 2) -
      (∑ i, ((w i 0 : ℤ) : ℝ) * (w i 1 : ℤ)) ^ 2) / 144 := by positivity
  unfold gaussBox
  rw [hd, show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
    show (-(1 : ℝ) / 2) = -(1 / 2) by norm_num, Real.rpow_neg hD.le, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_pos.2 hD
  field_simp

/-- LEAF 7a (moderate, ~80 lines; note 19 A8). Typical pairs have every unit class
`(a,b) ∈ {-1,0,1}²` of size `≥ κn`: `N_{ab} n ≥ c_a c_b - ξn² ≥ (π_a n - 1)(π_b n - 1) - ξ₀n²`;
take `m = min(π₀, π₁)`, `ξ₀ = m²/4`, `κ = m²/2`, `n` large (uses `roundCnt_spec`). -/
theorem typical_unit_ge (s : ℝ) (_hs : 0 < s) (K : ℕ) (hK : 1 ≤ K) :
    ∃ κ > 0, ∃ ξ₀ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ξ ≤ ξ₀,
      ∀ y ∈ typeClass n K (roundCnt s K n), ∀ y' ∈ typeClass n K (roundCnt s K n),
        IsTypical n K (roundCnt s K n) ξ y y' →
        ∀ a b : ℤ, |a| ≤ 1 → |b| ≤ 1 → κ * n ≤ (jointCnt y y' a b : ℝ) := by
  set m := min (gibbs s K 0) (gibbs s K 1) with hm
  have hm0 : 0 < m := lt_min (gibbs_pos _ _ _) (gibbs_pos _ _ _)
  have hga : ∀ a : ℤ, |a| ≤ 1 → m ≤ gibbs s K a := by
    intro a ha
    rcases (show a = -1 ∨ a = 0 ∨ a = 1 by rw [abs_le] at ha; omega) with h | h | h
    · subst h; rw [gibbs_neg]; exact min_le_right _ _
    · subst h; exact min_le_left _ _
    · subst h; exact min_le_right _ _
  refine ⟨m ^ 2 / 8, by positivity, m ^ 2 / 8, by positivity, ⌈2 / m⌉₊ + 1, ?_⟩
  intro n hn ξ hξ y _ y' _ ht a b ha hb
  have hn' : 2 / m < n := by
    have h1 := Nat.le_ceil (2 / m)
    have h2 : ((⌈2 / m⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn'
  have hmn : 2 ≤ m * n := by rw [div_lt_iff₀ hm0] at hn'; linarith
  have hI : ∀ a : ℤ, |a| ≤ 1 → a ∈ Icc (-(K : ℤ)) K := by
    intro a ha; rw [abs_le] at ha; simp only [mem_Icc]; constructor <;> omega
  obtain ⟨-, -, hlow⟩ := roundCnt_spec s K n
  have hca : ∀ a : ℤ, |a| ≤ 1 → m * n / 2 ≤ (roundCnt s K n a : ℝ) := by
    intro a ha
    have h1 := hlow a (hI a ha)
    have h2 : m * n ≤ gibbs s K a * n := mul_le_mul_of_nonneg_right (hga a ha) hnpos.le
    linarith
  have hab := (abs_le.mp (ht a (hI a ha) b (hI b hb))).1
  have hprod : (m * n / 2) * (m * n / 2) ≤ (roundCnt s K n a : ℝ) * roundCnt s K n b :=
    mul_le_mul (hca a ha) (hca b hb) (by positivity) (by positivity)
  have hξn : ξ * (n : ℝ) ^ 2 ≤ m ^ 2 / 8 * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hξ (by positivity)
  have key : m ^ 2 / 8 * n * n ≤ (jointCnt y y' a b : ℝ) * n := by nlinarith
  exact le_of_mul_le_mul_right key hnpos

/-- `Σ_i y_i y'_i = Σ_{a,b} a b N_{ab}` for vectors with entries in `[-K, K]`. -/
theorem sum_mul_eq_sum_jointCnt {n K : ℕ} (y y' : Fin n → ℤ)
    (hyI : ∀ i, y i ∈ Icc (-(K : ℤ)) K) (hy'I : ∀ i, y' i ∈ Icc (-(K : ℤ)) K) :
    ∑ i, (y i : ℝ) * y' i =
      ∑ a ∈ Icc (-(K : ℤ)) K, ∑ b ∈ Icc (-(K : ℤ)) K, (a : ℝ) * b * (jointCnt y y' a b : ℝ) := by
  calc ∑ i, (y i : ℝ) * y' i
      = ∑ i, ∑ a ∈ Icc (-(K : ℤ)) K, ∑ b ∈ Icc (-(K : ℤ)) K,
          (a : ℝ) * b * (if y i = a ∧ y' i = b then 1 else 0) := by
        refine sum_congr rfl fun i _ => ?_
        simp only [mul_ite, mul_one, mul_zero, ite_and, sum_ite_irrel, sum_const_zero]
        rw [sum_ite_eq, sum_ite_eq]; simp [hyI i, hy'I i]
    _ = ∑ a ∈ Icc (-(K : ℤ)) K, ∑ i, ∑ b ∈ Icc (-(K : ℤ)) K,
          (a : ℝ) * b * (if y i = a ∧ y' i = b then 1 else 0) := sum_comm
    _ = ∑ a ∈ Icc (-(K : ℤ)) K, ∑ b ∈ Icc (-(K : ℤ)) K, ∑ i,
          (a : ℝ) * b * (if y i = a ∧ y' i = b then 1 else 0) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [← mul_sum, jointCnt, card_filter]; push_cast; rfl

/-- For symmetric counts, `Σ_{|a| ≤ K} a c_a = 0`. -/
theorem sum_mul_cnt_eq_zero (K : ℕ) (c : ℤ → ℕ) (hc : ∀ k, c (-k) = c k) :
    ∑ a ∈ Icc (-(K : ℤ)) K, (a : ℝ) * c a = 0 := by
  have h : ∑ a ∈ Icc (-(K : ℤ)) K, (a : ℝ) * c a =
      ∑ a ∈ Icc (-(K : ℤ)) K, (((-a : ℤ)) : ℝ) * c (-a) := by
    apply sum_nbij' (fun a => -a) (fun a => -a)
    · intro a ha; simp only [mem_Icc] at ha ⊢; omega
    · intro a ha; simp only [mem_Icc] at ha ⊢; omega
    · intro a _; simp
    · intro a _; simp
    · intro a _; simp
  have h2 : ∑ a ∈ Icc (-(K : ℤ)) K, (((-a : ℤ)) : ℝ) * c (-a) =
      -∑ a ∈ Icc (-(K : ℤ)) K, (a : ℝ) * c a := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun a _ => ?_; rw [hc]; push_cast; ring
  linarith

/-- LEAF 7b (moderate, ~80 lines; note 19 A8). Covariance of a typical pair:
`n ⟨y,y'⟩ = Σ_{a,b} ab (N_{ab} n - c_a c_b)` because `Σ_{a,b} ab c_a c_b = (Σ_a a c_a)² = 0`
(symmetric counts), so `|⟨y,y'⟩| n ≤ (2K+1)² K² ξ n²`. -/
theorem typical_inner_le (n K : ℕ) (c : ℤ → ℕ) (hc : ∀ k, c (-k) = c k) (ξ : ℝ)
    (y y' : Fin n → ℤ) (hy : y ∈ typeClass n K c) (hy' : y' ∈ typeClass n K c)
    (ht : IsTypical n K c ξ y y') :
    |∑ i, (y i : ℝ) * y' i| * n ≤ (2 * (K : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 * ξ * (n : ℝ) ^ 2 := by
  set I := Icc (-(K : ℤ)) K with hIdef
  have hyI : ∀ i, y i ∈ I := fun i => Fintype.mem_piFinset.mp (mem_filter.mp hy).1 i
  have hy'I : ∀ i, y' i ∈ I := fun i => Fintype.mem_piFinset.mp (mem_filter.mp hy').1 i
  have h0I : (0 : ℤ) ∈ I := by simp [hIdef]
  have hξn : 0 ≤ ξ * (n : ℝ) ^ 2 := (abs_nonneg _).trans (ht 0 h0I 0 h0I)
  have h0 : ∑ a ∈ I, ∑ b ∈ I, (a : ℝ) * b * ((c a : ℝ) * c b) = 0 := by
    have : ∑ a ∈ I, ∑ b ∈ I, (a : ℝ) * b * ((c a : ℝ) * c b) =
        (∑ a ∈ I, (a : ℝ) * c a) * (∑ b ∈ I, (b : ℝ) * c b) := by
      rw [sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [this, sum_mul_cnt_eq_zero K c hc, zero_mul]
  have h3 : (∑ i, (y i : ℝ) * y' i) * n =
      ∑ a ∈ I, ∑ b ∈ I, (a : ℝ) * b * ((jointCnt y y' a b : ℝ) * n - (c a : ℝ) * c b) := by
    have e : ∀ a ∈ I, ∑ b ∈ I, (a : ℝ) * b * ((jointCnt y y' a b : ℝ) * n - (c a : ℝ) * c b) =
        (∑ b ∈ I, (a : ℝ) * b * (jointCnt y y' a b : ℝ)) * n -
          ∑ b ∈ I, (a : ℝ) * b * ((c a : ℝ) * c b) := by
      intro a _
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [sum_congr rfl e, sum_sub_distrib, h0, sub_zero, ← sum_mul,
      sum_mul_eq_sum_jointCnt y y' hyI hy'I]
  have hcard : ((I.card : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by
    rw [hIdef, Int.card_Icc]
    have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
    rw [this]; push_cast; ring
  have hterm : ∀ a ∈ I, ∀ b ∈ I,
      |(a : ℝ) * b * ((jointCnt y y' a b : ℝ) * n - (c a : ℝ) * c b)| ≤
        (K : ℝ) ^ 2 * (ξ * (n : ℝ) ^ 2) := by
    intro a ha b hb
    have hab : ∀ x ∈ I, |(x : ℝ)| ≤ K := by
      intro x hx
      rw [hIdef, mem_Icc] at hx
      rw [abs_le]; constructor
      · have : ((-(K : ℤ) : ℤ) : ℝ) ≤ x := by exact_mod_cast hx.1
        push_cast at this; exact this
      · exact_mod_cast hx.2
    rw [abs_mul, abs_mul, sq]
    have h1 := hab a ha
    have h2 := hab b hb
    have h3 := ht a ha b hb
    have : |(a : ℝ)| * |(b : ℝ)| ≤ (K : ℝ) * K :=
      mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul this h3 (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), h3]
  calc |∑ a ∈ I, ∑ b ∈ I, (a : ℝ) * b * ((jointCnt y y' a b : ℝ) * n - (c a : ℝ) * c b)|
      ≤ ∑ a ∈ I, |∑ b ∈ I, (a : ℝ) * b * ((jointCnt y y' a b : ℝ) * n - (c a : ℝ) * c b)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ I, ∑ b ∈ I, (K : ℝ) ^ 2 * (ξ * (n : ℝ) ^ 2) :=
        sum_le_sum fun a ha => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => hterm a ha b hb)
    _ = (2 * (K : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 * ξ * (n : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul, hcard]; ring

/-- PROVED here (was LEAF 8; easy–moderate, ~50 lines; note 19 A5). Two nonzero vectors of equal norm with all
2×2 minors zero are equal up to sign. (Pick `i` with `y_i ≠ 0`: `y_i y' = y'_i y`; equal norms
give `y_i² = y'_i²`.) -/
theorem eq_or_eq_neg_of_minors {n : ℕ} (y y' : Fin n → ℤ) (hy : y ≠ 0)
    (hS : ∑ i, y i ^ 2 = ∑ i, y' i ^ 2) (h : ∀ i j, y i * y' j - y j * y' i = 0) :
    y' = y ∨ y' = -y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra hc; push Not at hc; exact hy (funext hc)
  have hrel : ∀ j, y i * y' j = y j * y' i := fun j => by linarith [h i j]
  have hsq : y i ^ 2 * ∑ j, y' j ^ 2 = y' i ^ 2 * ∑ j, y j ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := hrel j
    calc y i ^ 2 * y' j ^ 2 = (y i * y' j) ^ 2 := by ring
      _ = (y j * y' i) ^ 2 := by rw [this]
      _ = y' i ^ 2 * y j ^ 2 := by ring
  have hSpos : 0 < ∑ j, y j ^ 2 := by
    have h1 : y i ^ 2 ≤ ∑ j, y j ^ 2 :=
      single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have h2 : 0 < y i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
    linarith
  rw [← hS] at hsq
  have h2 : y i ^ 2 = y' i ^ 2 := mul_right_cancel₀ hSpos.ne' hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · left; funext j
    have := hrel j
    rw [← h3] at this
    exact mul_left_cancel₀ hi (by linarith [this])
  · right; funext j
    have := hrel j
    have h4 : y' i = -y i := by linarith
    rw [h4] at this
    simp only [Pi.neg_apply]
    exact mul_left_cancel₀ hi (by linarith [this])

/-- PROVED here (was LEAF 9a; easy, ~30 lines). Exponential beats linear. -/
theorem eventually_mul_le_two_rpow (β : ℝ) (hβ : 0 < β) (M : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, M * (n : ℝ) ≤ (2 : ℝ) ^ (β * n) := by
  set c := β * Real.log 2 with hc
  have hcpos : 0 < c := mul_pos hβ (Real.log_pos (by norm_num))
  refine ⟨⌈2 * |M| / c ^ 2⌉₊, fun n hn => ?_⟩
  have hn' : 2 * |M| / c ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy : 0 ≤ c * n := mul_nonneg hcpos.le hn0
  have hq := Real.quadratic_le_exp_of_nonneg hy
  have e : Real.log 2 * (β * n) = c * n := by rw [hc]; ring
  rw [e]
  have h1 : 2 * |M| ≤ c ^ 2 * n := by rw [div_le_iff₀ (by positivity)] at hn'; linarith
  have h2 : M * n ≤ |M| * n := mul_le_mul_of_nonneg_right (le_abs_self M) hn0
  have h3 : 2 * |M| * n ≤ c ^ 2 * n * n := mul_le_mul_of_nonneg_right h1 hn0
  have h4 : (c * n) ^ 2 = c ^ 2 * n * n := by ring
  linarith

/-- PROVED here (was LEAF 9b; easy, ~20 lines). `C n^{-1/3} → 0`. -/
theorem eventually_rpow_third_le (C x : ℝ) (hx : 0 < x) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, C * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ x := by
  have h1 : Filter.Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1 : ℝ) / 3)) Filter.atTop
      (nhds (C * 0)) := by
    refine Filter.Tendsto.const_mul C ?_
    rw [show (-(1 : ℝ) / 3) = -(1 / 3) by ring]
    exact (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at h1
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 (h1 (Iic_mem_nhds hx))
  exact ⟨N, fun n hn => hN n hn⟩

/-! ### Reduction (proved from the leaves) -/

/-- Exchange of sums, first moment: `Σ_a X(a) = Σ_{y∈F} N₁(y)`. -/
theorem sum_relCount_eq {n : ℕ} (B : ℕ) (F : Finset (Fin n → ℤ)) :
    ∑ a ∈ loBox n B, (relCount F a : ℝ) = ∑ y ∈ F, (relN1 B y : ℝ) := by
  simp only [relCount, relN1, natCast_card_filter]
  exact sum_comm

/-- Exchange of sums, second moment: `Σ_a X(a)² = Σ_{y,y'∈F} N₂(y,y')`. -/
theorem sum_relCount_sq_eq {n : ℕ} (B : ℕ) (F : Finset (Fin n → ℤ)) :
    ∑ a ∈ loBox n B, (relCount F a : ℝ) ^ 2 = ∑ y ∈ F, ∑ y' ∈ F, (relN2 B y y' : ℝ) := by
  have h1 : ∀ a, (relCount F a : ℝ) ^ 2 = ∑ y ∈ F, ∑ y' ∈ F,
      (if ∑ i, y i * a i = 0 ∧ ∑ i, y' i * a i = 0 then (1 : ℝ) else 0) := by
    intro a
    rw [relCount, natCast_card_filter, sq, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    split_ifs <;> simp_all
  have h2 : ∀ y y' : Fin n → ℤ, (relN2 B y y' : ℝ) = ∑ a ∈ loBox n B,
      (if ∑ i, y i * a i = 0 ∧ ∑ i, y' i * a i = 0 then (1 : ℝ) else 0) := fun y y' => by
    rw [relN2, natCast_card_filter]
  rw [sum_congr rfl fun a _ => h1 a]
  simp only [h2]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_comm

/-- Abstract second-moment split (note 19 A10): diagonal + typical + atypical pairs. -/
theorem second_moment_split {α : Type*} [DecidableEq α] (F : Finset α) (neg : α → α)
    (f1 : α → ℝ) (f2 : α → α → ℝ) (T : α → α → Prop) [DecidableRel T] (V W x : ℝ)
    (hV : 0 < V) (hW : 0 ≤ W) (hx : 0 ≤ x) (hf1 : ∀ y ∈ F, 0 ≤ f1 y)
    (hdiag : ∀ y ∈ F, ∀ y' ∈ F, (y' = y ∨ y' = neg y) → f2 y y' ≤ f1 y)
    (htyp : ∀ y ∈ F, ∀ y' ∈ F, ¬ (y' = y ∨ y' = neg y) → T y y' →
      f2 y y' ≤ (1 + x) * (f1 y * f1 y') / V)
    (hatyp : ∀ y ∈ F, ∀ y' ∈ F, ¬ (y' = y ∨ y' = neg y) → ¬ T y y' → f2 y y' ≤ W)
    (hcount : (((F ×ˢ F).filter fun p => ¬ T p.1 p.2).card : ℝ) * W ≤
      x * (∑ y ∈ F, f1 y) ^ 2 / V)
    (hmean : 2 * ∑ y ∈ F, f1 y ≤ x * (∑ y ∈ F, f1 y) ^ 2 / V) :
    ∑ y ∈ F, ∑ y' ∈ F, f2 y y' ≤ (1 + 3 * x) * (∑ y ∈ F, f1 y) ^ 2 / V := by
  set g1 : α → α → ℝ := fun y y' => if y' = y ∨ y' = neg y then f1 y else 0 with hg1
  set g2 : α → α → ℝ := fun y y' => (1 + x) / V * (f1 y * f1 y') with hg2
  set g3 : α → α → ℝ := fun y y' => if ¬ T y y' then W else 0 with hg3
  have hpt : ∀ y ∈ F, ∀ y' ∈ F, f2 y y' ≤ g1 y y' + g2 y y' + g3 y y' := by
    intro y hy y' hy'
    have hg2' : 0 ≤ g2 y y' := by
      have := hf1 y hy; have := hf1 y' hy'; simp only [hg2]; positivity
    have hg3' : 0 ≤ g3 y y' := by simp only [hg3]; split_ifs <;> linarith
    by_cases hd : y' = y ∨ y' = neg y
    · have : g1 y y' = f1 y := ite_eq_left hd
      linarith [hdiag y hy y' hy' hd]
    · have h0 : g1 y y' = 0 := ite_eq_right hd
      by_cases ht : T y y'
      · have := htyp y hy y' hy' hd ht
        have e : (1 + x) * (f1 y * f1 y') / V = g2 y y' := by simp only [hg2]; ring
        linarith
      · have : g3 y y' = W := ite_eq_left ht
        linarith [hatyp y hy y' hy' hd ht]
  have hs1 : ∑ y ∈ F, ∑ y' ∈ F, g1 y y' ≤ 2 * ∑ y ∈ F, f1 y := by
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    simp only [hg1]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (F.filter fun y' => y' = y ∨ y' = neg y).card ≤ 2 := by
      refine (card_le_card ?_).trans (card_le_two (a := y) (b := neg y))
      intro z hz
      simp only [mem_filter] at hz
      rcases hz.2 with h | h <;> simp [h]
    have : ((F.filter fun y' => y' = y ∨ y' = neg y).card : ℝ) ≤ 2 := by exact_mod_cast hc
    nlinarith [hf1 y hy]
  have hs2 : ∑ y ∈ F, ∑ y' ∈ F, g2 y y' = (1 + x) * (∑ y ∈ F, f1 y) ^ 2 / V := by
    have e : ∀ y, ∑ y' ∈ F, g2 y y' = (1 + x) / V * (f1 y * ∑ y' ∈ F, f1 y') := fun y => by
      simp only [hg2, mul_sum]
    rw [sum_congr rfl fun y _ => e y, ← mul_sum, ← sum_mul, sq]; ring
  have hs3 : ∑ y ∈ F, ∑ y' ∈ F, g3 y y' =
      (((F ×ˢ F).filter fun p => ¬ T p.1 p.2).card : ℝ) * W := by
    simp only [hg3]
    rw [← sum_product' (f := fun y y' => if ¬ T y y' then W else 0), ← sum_filter, sum_const,
      nsmul_eq_mul]
  have htot := sum_le_sum fun y hy => sum_le_sum fun y' hy' => hpt y hy y' hy'
  simp only [sum_add_distrib] at htot
  rw [hs2, hs3] at htot
  have e : (1 + 3 * x) * (∑ y ∈ F, f1 y) ^ 2 / V =
      (1 + x) * (∑ y ∈ F, f1 y) ^ 2 / V + 2 * (x * (∑ y ∈ F, f1 y) ^ 2 / V) := by ring
  linarith

/-- Real-variable step of A8: `G₂ ≤ (1 + x₁) G₁²` when `P² ≤ x₁/(1+x₁) S²`. -/
theorem pair_gauss_le {S P x₁ : ℝ} (hS : 0 < S) (hx₁ : 0 ≤ x₁)
    (hP : P ^ 2 ≤ x₁ / (1 + x₁) * S ^ 2) :
    0 < S * S - P ^ 2 ∧
      1 / (2 * π * √((S * S - P ^ 2) / 144)) ≤ (1 + x₁) * (1 / √(2 * π * (S / 12))) ^ 2 := by
  have h1x : 0 < 1 + x₁ := by linarith
  have hpos : S ^ 2 / (1 + x₁) ≤ S * S - P ^ 2 := by
    have : x₁ / (1 + x₁) * S ^ 2 = S ^ 2 - S ^ 2 / (1 + x₁) := by field_simp; ring
    nlinarith
  have hpos' : 0 < S * S - P ^ 2 := lt_of_lt_of_le (by positivity) hpos
  refine ⟨hpos', ?_⟩
  have hr : S / (12 * (1 + x₁)) ≤ √((S * S - P ^ 2) / 144) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hq : S ^ 2 / (144 * (1 + x₁) ^ 2) ≤ S ^ 2 / (144 * (1 + x₁)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    calc (S / (12 * (1 + x₁))) ^ 2 = S ^ 2 / (144 * (1 + x₁) ^ 2) := by
          rw [div_pow, mul_pow]; norm_num
      _ ≤ S ^ 2 / (144 * (1 + x₁)) := hq
      _ = S ^ 2 / (1 + x₁) / 144 := by rw [div_div, mul_comm]
      _ ≤ (S * S - P ^ 2) / 144 := by linarith
  have h2 : 1 / (2 * π * √((S * S - P ^ 2) / 144)) ≤ 1 / (2 * π * (S / (12 * (1 + x₁)))) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hr (by positivity))
  have h3 : (1 / √(2 * π * (S / 12))) ^ 2 = 1 / (2 * π * (S / 12)) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [h3]
  calc 1 / (2 * π * √((S * S - P ^ 2) / 144)) ≤ 1 / (2 * π * (S / (12 * (1 + x₁)))) := h2
    _ = (1 + x₁) * (1 / (2 * π * (S / 12))) := by field_simp

/-- A9 via `latticeLLT` (`k = 1`): lower bound for `N₁(y)` on the type class. -/
theorem relN1_ge (hLLT : LatticeLLT) (s : ℝ) (K : ℕ) (hK : 1 ≤ K) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ B : ℕ, n ≤ B → σ * n ≤ (roundCnt s K n 1 : ℝ) →
      ∀ y ∈ typeClass n K (roundCnt s K n),
        (B : ℝ) ^ (n - 1) * gaussBox (col y) -
          C * (n : ℝ) ^ (-(1 : ℝ) / 3) * (B : ℝ) ^ (n - 1) * gaussBox (col y) ≤ relN1 B y := by
  obtain ⟨C, N₀, hN⟩ := hLLT 1 (Or.inl rfl) K hK σ hσ
  refine ⟨C, N₀, fun n hn B hB hc1 y hy => ?_⟩
  obtain ⟨hsum, -, habs, -⟩ := typeClass_spec n K (roundCnt s K n) (roundCnt_neg s K n) y hy
  have hmem := (mem_filter.1 hy).2
  have h := hN n hn B hB (col y) (fun i _ => habs i) (fun _ => hsum) ?_
  · have heq : ((loBox n B).filter fun a => ∀ j, ∑ i, col y i j * a i = 0) =
        (loBox n B).filter fun a => ∑ i, y i * a i = 0 := by
      ext a; simp [col]
    rw [heq] at h
    have := (abs_le.1 h).1
    unfold relN1; linarith
  · intro c hc0 hc1'
    have hc00 : c 0 ≠ 0 := fun h0 => hc0 (funext fun j => by fin_cases j; simpa using h0)
    have hc : c 0 = 1 ∨ c 0 = -1 := by
      have := hc1' 0; rw [abs_le] at this; omega
    have hfil : (univ.filter fun i => col y i = c) = univ.filter fun i => y i = c 0 := by
      ext i; simp [col, funext_iff, Fin.forall_fin_one]
    rw [hfil]
    rcases hc with h1 | h1
    · rw [h1, hmem 1 (by simp only [mem_Icc]; constructor <;> omega)]; exact hc1
    · rw [h1, hmem (-1) (by simp only [mem_Icc]; constructor <;> omega), roundCnt_neg]; exact hc1

/-- A8 via `latticeLLT` (`k = 2`): upper bound for `N₂(y,y')` on typical pairs. -/
theorem relN2_le (hLLT : LatticeLLT) (s : ℝ) (hs : 0 < s) (K : ℕ) (hK : 1 ≤ K) :
    ∃ ξ₀ > 0, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ξ ≤ ξ₀, ∀ B : ℕ, n ≤ B →
      ∀ y ∈ typeClass n K (roundCnt s K n), ∀ y' ∈ typeClass n K (roundCnt s K n),
        IsTypical n K (roundCnt s K n) ξ y y' →
        (relN2 B y y' : ℝ) ≤ (B : ℝ) ^ (n - 2) * gaussBox (pairMat y y') +
          C * (n : ℝ) ^ (-(1 : ℝ) / 3) * (B : ℝ) ^ (n - 2) * gaussBox (pairMat y y') := by
  obtain ⟨κ, hκ, ξ₀, hξ₀, N₁, hN₁⟩ := typical_unit_ge s hs K hK
  obtain ⟨C, N₂, hN₂⟩ := hLLT 2 (Or.inr rfl) K hK κ hκ
  refine ⟨ξ₀, hξ₀, C, max N₁ N₂, fun n hn ξ hξ B hB y hy y' hy' ht => ?_⟩
  obtain ⟨hsum, -, habs, -⟩ := typeClass_spec n K (roundCnt s K n) (roundCnt_neg s K n) y hy
  obtain ⟨hsum', -, habs', -⟩ := typeClass_spec n K (roundCnt s K n) (roundCnt_neg s K n) y' hy'
  have h := hN₂ n (le_of_max_le_right hn) B hB (pairMat y y') ?_ ?_ ?_
  · have heq : ((loBox n B).filter fun a => ∀ j, ∑ i, pairMat y y' i j * a i = 0) =
        (loBox n B).filter fun a => ∑ i, y i * a i = 0 ∧ ∑ i, y' i * a i = 0 := by
      ext a; simp [pairMat, Fin.forall_fin_two]
    rw [heq] at h
    have := (abs_le.1 h).2
    unfold relN2; linarith
  · intro i j; fin_cases j <;> simp [pairMat, habs i, habs' i]
  · intro j; fin_cases j <;> simp [pairMat, hsum, hsum']
  · intro c _ hc1
    have hfil : (univ.filter fun i => pairMat y y' i = c) =
        univ.filter fun i => y i = c 0 ∧ y' i = c 1 := by
      ext i; simp [pairMat, funext_iff, Fin.forall_fin_two]
    rw [hfil]
    exact hN₁ n (le_of_max_le_left hn) ξ hξ y hy y' hy' ht (c 0) (c 1) (hc1 0) (hc1 1)

theorem aux_q {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ^ 2 / 4 ≤ t / (1 + t) := by
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith

theorem aux_poly {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 12) :
    (1 + x / 4) * (1 + x / 16) ≤ (1 + x) * (1 - x / 16) ^ 2 := by
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

theorem aux_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 12) : 1 / 2 ≤ (1 - x / 16) ^ 2 := by
  nlinarith

/-- Parameter choice (note 19 A1): `ε₁`, and `s, K` from `exists_saddle` at `ω = 1/2`. -/
theorem exists_params (d ε : ℝ) (hd : 1 / loC0 < d) (hε : 0 < ε) :
    0 < d ∧ ∃ ε₁ > 0, 3 * ε₁ ≤ ε ∧ 0 < loC0 - 2 * ε₁ - 1 / d ∧
      ∃ s > 0, ∃ K : ℕ, 1 ≤ K ∧ qK s K < 1 / 2 ∧
        Real.log 2 * (loC0 - ε₁) ≤ Real.log (thetaK s K) + s * qK s K := by
  have hc0 : 0 < loC0 := loC0_pos
  have hdpos : 0 < d := lt_trans (by positivity) hd
  have hgap : 1 / d < loC0 := by
    rw [div_lt_iff₀ hc0] at hd
    rw [div_lt_iff₀ hdpos]; linarith [mul_comm d loC0]
  refine ⟨hdpos, ?_⟩
  set ε₁ : ℝ := min (ε / 3) ((loC0 - 1 / d) / 3) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min (by linarith) (by linarith)
  have hε₁a : ε₁ ≤ ε / 3 := min_le_left _ _
  have hε₁b : ε₁ ≤ (loC0 - 1 / d) / 3 := min_le_right _ _
  have hd' : 0 < 1 / d := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨ε₁, hε₁pos, by linarith, by linarith, ?_⟩
  obtain ⟨s, hs, K, hqK, hH⟩ :=
    exists_saddle (ω := 1 / 2) (by norm_num) (ε := Real.log 2 * ε₁) (by positivity)
  have hH' : Real.log 2 * (loC0 - ε₁) ≤ Real.log (thetaK s K) + s * qK s K := by
    have e : loC0 = cOmega (1 / 2) := rfl
    rw [e, mul_sub]; exact hH
  refine ⟨s, hs, K, ?_, hqK, hH'⟩
  by_contra hK0
  have hK0 : K = 0 := by omega
  subst hK0
  have ht : thetaK s 0 = 1 := by simp [thetaK]
  have hq : qK s 0 = 0 := by simp [qK, momK]
  rw [ht, hq, Real.log_one] at hH'
  have : 0 < loC0 - ε₁ := by linarith
  nlinarith

set_option maxHeartbeats 4000000 in
open Classical in
/-- **`hfam` of `theoremA_of_family`, from the leaves and `latticeLLT`.** With
`δ = (1/2 - Q_K(s))/2` and `F = typeClass n K (roundCnt s K n)`. -/
theorem hfam_of_leaves (hLLT : LatticeLLT) (d ε : ℝ) (hd : 1 / loC0 < d) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
    ∀ D > 0, ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ B : ℕ,
      (2 : ℝ) ^ ((n : ℝ) / D) ≤ B → (B : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / d) →
      ∃ F : Finset (Fin n → ℤ),
        (∀ y ∈ F, y ≠ 0 ∧ ∑ i, y i = 0 ∧ ((∑ i, y i ^ 2 : ℤ) : ℝ) < (1 / 2 - δ) * n) ∧
        ∃ μ : ℝ, 4 * (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) ≤ μ ∧
          ∑ a ∈ loBox n B, (relCount F a : ℝ) = μ * (B : ℝ) ^ n ∧
          4 * (∑ a ∈ loBox n B, (relCount F a : ℝ) ^ 2 - μ ^ 2 * (B : ℝ) ^ n) ≤
            η * μ ^ 2 * (B : ℝ) ^ n := by
  obtain ⟨hdpos, ε₁, hε₁, hε₁ε, hα, s, hs, K, hK, hqK, hH⟩ := exists_params d ε hd hε
  have hq0 := qK_nonneg s K
  refine ⟨(1 / 2 - qK s K) / 2, by linarith, by linarith, ?_⟩
  intro D hD η hη
  have hdne : d ≠ 0 := hdpos.ne'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- constants
  set x : ℝ := min η 1 / 12 with hxdef
  have hx : 0 < x := div_pos (lt_min hη one_pos) (by norm_num)
  have hx1 : x ≤ 1 / 12 := by
    have := min_le_right η 1; simp only [hxdef]; linarith
  have hxη : 12 * x ≤ η := by
    have := min_le_left η 1; simp only [hxdef]; linarith
  set π₁ : ℝ := gibbs s K 1 with hπ₁
  have hπ₁pos : 0 < π₁ := gibbs_pos s K 1
  set σ : ℝ := π₁ / 2 with hσ
  have hσpos : 0 < σ := by positivity
  set A : ℝ := (2 * (K : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 with hA
  have hApos : 0 < A := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    positivity
  set x₁ : ℝ := x / 4 with hx₁
  have hx₁0 : 0 ≤ x₁ := by positivity
  have hx₁1 : x₁ ≤ 1 := by linarith
  obtain ⟨C₁, N₁, hN1⟩ := relN1_ge hLLT s K hK hσpos
  obtain ⟨ξ₀, hξ₀, C₂, N₂, hN2⟩ := relN2_le hLLT s hs K hK
  set ξ : ℝ := min ξ₀ (σ * x₁ / (2 * A)) with hξdef
  have hξ : 0 < ξ := lt_min hξ₀ (by positivity)
  obtain ⟨Nc, hNc⟩ := card_typeClass_ge s hs K (Real.log 2 * ε₁) (by positivity)
  obtain ⟨Na, hNa⟩ := card_atypical_le s hs K ξ hξ
  obtain ⟨Nr1, hNr1⟩ := eventually_rpow_third_le C₁ (x / 16) (by positivity)
  obtain ⟨Nr2, hNr2⟩ := eventually_rpow_third_le C₂ (x / 16) (by positivity)
  obtain ⟨NB, hNB⟩ := eventually_mul_le_two_rpow (1 / D) (by positivity) 1
  set α : ℝ := loC0 - 2 * ε₁ - 1 / d with hαdef
  obtain ⟨Nα, hNα⟩ := eventually_mul_le_two_rpow α hα (4 / x)
  obtain ⟨Nε, hNε⟩ := eventually_mul_le_two_rpow (ε / 3) (by positivity) 8
  refine ⟨N₁ + N₂ + Nc + Na + Nr1 + Nr2 + NB + Nα + Nε + 2 + ⌈2 / π₁⌉₊ + ⌈2 / x⌉₊,
    fun n hn B hB1 hB2 => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
  have hnπ : 2 / π₁ ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / π₁⌉₊ ≤ n by omega))
  have hnx : 2 / x ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / x⌉₊ ≤ n by omega))
  have hπn : 2 ≤ π₁ * n := by rw [div_le_iff₀ hπ₁pos] at hnπ; linarith
  have hxn : 2 ≤ x * n := by rw [div_le_iff₀ hx] at hnx; linarith
  -- the type class
  set c : ℤ → ℕ := roundCnt s K n with hcdef
  set F : Finset (Fin n → ℤ) := typeClass n K c with hFdef
  obtain ⟨-, hSq, hlow⟩ := roundCnt_spec s K n
  have hcsym : ∀ k, c (-k) = c k := roundCnt_neg s K n
  have h1mem : (1 : ℤ) ∈ Icc (-(K : ℤ)) K := by simp only [mem_Icc]; constructor <;> omega
  have hc1 : σ * n ≤ (c 1 : ℝ) := by have := hlow 1 h1mem; simp only [hσ]; linarith
  have hc1one : 1 ≤ c 1 := by
    have : (1 : ℝ) ≤ c 1 := by simp only [hσ] at hc1; linarith
    exact_mod_cast this
  set Sn : ℝ := typeSq s K n with hSndef
  have hSneq : Sn = ∑ k ∈ Icc (-(K : ℤ)) K, (c k : ℝ) * (k : ℝ) ^ 2 := rfl
  have hSnle : Sn ≤ n / 2 := by
    have := mul_le_mul_of_nonneg_left hqK.le hnpos.le
    linarith
  have hSnge : (c 1 : ℝ) ≤ Sn := by
    rw [hSneq]
    calc (c 1 : ℝ) = (c 1 : ℝ) * ((1 : ℤ) : ℝ) ^ 2 := by simp
      _ ≤ _ := single_le_sum (f := fun k : ℤ => (c k : ℝ) * (k : ℝ) ^ 2)
          (fun k _ => by positivity) h1mem
  have hSnpos : 0 < Sn := by have := mul_pos hσpos hnpos; linarith
  have hFspec := fun y (hy : y ∈ F) => typeClass_spec n K c hcsym y hy
  set g : ℝ := 1 / √(2 * π * (Sn / 12)) with hgdef
  have hgpos : 0 < g := by rw [hgdef]; positivity
  have hg2 : 3 / n ≤ g ^ 2 := by
    have h3 : (1 / √(2 * π * (Sn / 12))) ^ 2 = 1 / (2 * π * (Sn / 12)) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [hgdef, h3, div_le_div_iff₀ hnpos (by positivity)]
    have := mul_le_mul Real.pi_le_four hSnle hSnpos.le (by norm_num)
    linarith
  have hg1n : 1 / n ≤ g := by
    by_contra hlt
    push Not at hlt
    have h1 : g * g < (1 / n) * (1 / n) := mul_self_lt_mul_self hgpos.le hlt
    have h2 : (1 / (n : ℝ)) * (1 / n) ≤ 3 / n := by
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hnpos]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 3 * n by linarith) hnpos.le
      linarith
    have : g ^ 2 = g * g := sq g
    linarith
  -- the box
  have hBn : n ≤ B := by
    have h := hNB n (by omega)
    have e : (1 / D) * (n : ℝ) = n / D := by ring
    rw [e, one_mul] at h
    exact_mod_cast h.trans hB1
  have hBpos : (0 : ℝ) < B := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    linarith
  set b : ℝ := (B : ℝ) ^ (n - 2) with hbdef
  have hb : 0 < b := pow_pos hBpos _
  have hB1' : (B : ℝ) ^ (n - 1) = b * B := by rw [hbdef, ← pow_succ]; congr 1; omega
  have hBn' : (B : ℝ) ^ n = b * B ^ 2 := by rw [hbdef, ← pow_add]; congr 1; omega
  set V : ℝ := (B : ℝ) ^ n with hVdef
  have hV : 0 < V := by rw [hBn']; exact mul_pos hb (pow_pos hBpos 2)
  have hu1 := hNr1 n (by omega)
  have hu2 := hNr2 n (by omega)
  -- first moment, per y (A9)
  have hgy : ∀ y ∈ F, gaussBox (col y) = g := by
    intro y hy
    have e : ∑ i, ((col y i 0 : ℤ) : ℝ) ^ 2 = Sn := by
      rw [hSneq]; simpa [col] using (hFspec y hy).2.1
    rw [gaussBox_one_eq (col y) (by rw [e]; exact hSnpos), e]
  have hN1' : ∀ y ∈ F, b * B * g * (1 - x / 16) ≤ (relN1 B y : ℝ) := by
    intro y hy
    have h := hN1 n (by omega) B hBn hc1 y hy
    rw [hgy y hy, hB1'] at h
    have hbg : 0 ≤ b * B * g := mul_nonneg (mul_nonneg hb.le hBpos.le) hgpos.le
    linarith [mul_le_mul_of_nonneg_right hu1 hbg]
  -- typical pairs (A8)
  have hTyp : ∀ y ∈ F, ∀ y' ∈ F, IsTypical n K c ξ y y' →
      (relN2 B y y' : ℝ) ≤ (1 + x) * ((relN1 B y : ℝ) * relN1 B y') / V := by
    intro y hy y' hy' ht
    have h := hN2 n (by omega) ξ (min_le_left _ _) B hBn y hy y' hy' ht
    rw [← hbdef] at h
    have hin := typical_inner_le n K c hcsym ξ y y' hy hy' ht
    rw [← hA] at hin
    set P : ℝ := ∑ i, (y i : ℝ) * y' i with hPdef
    have hAξ : A * ξ ≤ σ * x₁ / 2 := by
      calc A * ξ ≤ A * (σ * x₁ / (2 * A)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hApos.le
        _ = σ * x₁ / 2 := by field_simp
    have hPabs : |P| ≤ σ * x₁ / 2 * n := by
      have h1 : |P| * n ≤ (σ * x₁ / 2 * n) * n := by
        have : A * ξ * (n : ℝ) ^ 2 ≤ σ * x₁ / 2 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hAξ (by positivity)
        linarith [hin]
      exact le_of_mul_le_mul_right h1 hnpos
    have hP : P ^ 2 ≤ x₁ / (1 + x₁) * Sn ^ 2 := by
      have hq : x₁ ^ 2 / 4 ≤ x₁ / (1 + x₁) := aux_q hx₁0 hx₁1
      have hσS : (σ * n) ^ 2 ≤ Sn ^ 2 := pow_le_pow_left₀ (mul_nonneg hσpos.le hnpos.le) (hc1.trans hSnge) 2
      calc P ^ 2 = |P| ^ 2 := (sq_abs P).symm
        _ ≤ (σ * x₁ / 2 * n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hPabs 2
        _ = x₁ ^ 2 / 4 * (σ * n) ^ 2 := by ring
        _ ≤ x₁ ^ 2 / 4 * Sn ^ 2 := mul_le_mul_of_nonneg_left hσS (by positivity)
        _ ≤ x₁ / (1 + x₁) * Sn ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    obtain ⟨hdet, hG⟩ := pair_gauss_le hSnpos hx₁0 hP
    rw [← hgdef] at hG
    have hG2 : gaussBox (pairMat y y') = 1 / (2 * π * √((Sn * Sn - P ^ 2) / 144)) := by
      have e0 : ∑ i, ((pairMat y y' i 0 : ℤ) : ℝ) ^ 2 = Sn := by
        rw [hSneq]; simpa [pairMat] using (hFspec y hy).2.1
      have e1 : ∑ i, ((pairMat y y' i 1 : ℤ) : ℝ) ^ 2 = Sn := by
        rw [hSneq]; simpa [pairMat] using (hFspec y' hy').2.1
      have e2 : ∑ i, ((pairMat y y' i 0 : ℤ) : ℝ) * (pairMat y y' i 1 : ℤ) = P := by
        simp [pairMat, hPdef]
      rw [gaussBox_two_eq _ (by rw [e0, e1, e2]; exact hdet), e0, e1, e2]
    rw [hG2] at h
    set G2 : ℝ := 1 / (2 * π * √((Sn * Sn - P ^ 2) / 144)) with hG2def
    have hG2pos : 0 < G2 :=
      div_pos one_pos (mul_pos (by positivity) (Real.sqrt_pos.2 (div_pos hdet (by norm_num))))
    have hstep1 : (relN2 B y y' : ℝ) ≤ b * G2 * (1 + x / 16) := by
      have : 0 ≤ b * G2 := mul_nonneg hb.le hG2pos.le
      linarith [mul_le_mul_of_nonneg_right hu2 this]
    have hstep2 : b * G2 * (1 + x / 16) ≤ b * ((1 + x₁) * g ^ 2) * (1 + x / 16) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hb.le) (by linarith)
    have hZ : 0 ≤ b * B * g * (1 - x / 16) := by
      have : 0 ≤ 1 - x / 16 := by linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg hb.le hBpos.le) hgpos.le) this
    have hprod : (b * B * g * (1 - x / 16)) ^ 2 ≤ (relN1 B y : ℝ) * relN1 B y' := by
      rw [sq]; exact mul_le_mul (hN1' y hy) (hN1' y' hy') hZ (hZ.trans (hN1' y hy))
    have hpoly : (1 + x₁) * (1 + x / 16) ≤ (1 + x) * (1 - x / 16) ^ 2 := by
      simp only [hx₁]; exact aux_poly hx.le hx1
    rw [hBn', le_div_iff₀ (mul_pos hb (pow_pos hBpos 2))]
    calc (relN2 B y y' : ℝ) * (b * B ^ 2)
        ≤ b * ((1 + x₁) * g ^ 2) * (1 + x / 16) * (b * B ^ 2) :=
          mul_le_mul_of_nonneg_right (hstep1.trans hstep2) (mul_pos hb (pow_pos hBpos 2)).le
      _ = (b * B * g) ^ 2 * ((1 + x₁) * (1 + x / 16)) := by ring
      _ ≤ (b * B * g) ^ 2 * ((1 + x) * (1 - x / 16) ^ 2) :=
          mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
      _ = (1 + x) * (b * B * g * (1 - x / 16)) ^ 2 := by ring
      _ ≤ (1 + x) * ((relN1 B y : ℝ) * relN1 B y') :=
          mul_le_mul_of_nonneg_left hprod (by linarith)
  -- atypical, non-diagonal pairs (A5)
  have hAtyp : ∀ y ∈ F, ∀ y' ∈ F, ¬ (y' = y ∨ y' = -y) → (relN2 B y y' : ℝ) ≤ b := by
    intro y hy y' hy' hd
    have hS : ∑ i, y i ^ 2 = ∑ i, y' i ^ 2 := by
      have h1 := (hFspec y hy).2.1
      have h2 := (hFspec y' hy').2.1
      have : ((∑ i, y i ^ 2 : ℤ) : ℝ) = ((∑ i, y' i ^ 2 : ℤ) : ℝ) := by
        push_cast; rw [h1, h2]
      exact_mod_cast this
    have hy0 : y ≠ 0 := (hFspec y hy).2.2.2 hK hc1one
    obtain ⟨i₀, i₁, hm⟩ : ∃ i j, y i * y' j - y j * y' i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hd (eq_or_eq_neg_of_minors y y' hy0 hS hcon)
    have h := card_two_relations_le B y y' i₀ i₁ hm
    have h' : (relN2 B y y' : ℝ) ≤ ((B ^ (n - 2) : ℕ) : ℝ) := by
      unfold relN2; exact_mod_cast h
    rw [hbdef]; push_cast at h'; exact h'
  -- diagonal pairs
  have hDiag : ∀ y y' : Fin n → ℤ, (relN2 B y y' : ℝ) ≤ relN1 B y := by
    intro y y'
    have : relN2 B y y' ≤ relN1 B y := card_le_card fun a ha => by
      simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
    exact_mod_cast this
  -- sums
  set S1 : ℝ := ∑ y ∈ F, (relN1 B y : ℝ) with hS1def
  set Fc : ℝ := (F.card : ℝ) with hFcdef
  have hFc0 : 0 ≤ Fc := Nat.cast_nonneg _
  have hS1 : Fc * (b * B * g * (1 - x / 16)) ≤ S1 := by
    have := sum_le_sum hN1'
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have hFc := hNc n (by omega)
  have hFbig : (2 : ℝ) ^ ((loC0 - 2 * ε₁) * n) ≤ Fc := by
    refine le_trans ?_ hFc
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hH hnpos.le]
  have hsplit2 : (2 : ℝ) ^ ((loC0 - 2 * ε₁) * n) = (2 : ℝ) ^ (α * n) * (2 : ℝ) ^ ((n : ℝ) / d) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hαdef]; field_simp; ring
  have hA2 := hNα n (by omega)
  have hFB : 4 / x * n * B ≤ Fc := by
    calc 4 / x * n * B ≤ (2 : ℝ) ^ (α * n) * (2 : ℝ) ^ ((n : ℝ) / d) :=
          mul_le_mul hA2 hB2 hBpos.le (by positivity)
      _ = (2 : ℝ) ^ ((loC0 - 2 * ε₁) * n) := hsplit2.symm
      _ ≤ Fc := hFbig
  have hgx : (1 / (n : ℝ)) * (1 / 2) ≤ g * (1 - x / 16) :=
    mul_le_mul hg1n (by linarith) (by norm_num) hgpos.le
  have hS1low : Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2)) ≤ S1 := by
    refine le_trans ?_ hS1
    have : Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2)) ≤ Fc * (b * B) * (g * (1 - x / 16)) :=
      mul_le_mul_of_nonneg_left hgx (mul_nonneg hFc0 (mul_nonneg hb.le hBpos.le))
    linarith [show Fc * (b * B) * (g * (1 - x / 16)) = Fc * (b * B * g * (1 - x / 16)) by ring]
  have h2V : 2 * V ≤ x * S1 := by
    rw [hBn']
    have h1 : x * (Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2))) ≤ x * S1 :=
      mul_le_mul_of_nonneg_left hS1low hx.le
    have h2 : 2 * (b * B ^ 2) ≤ x * (Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2))) := by
      have hxF : 4 * n * B ≤ x * Fc := by
        have := mul_le_mul_of_nonneg_left hFB hx.le
        rwa [show x * (4 / x * n * B) = 4 * n * B by field_simp] at this
      have e : x * (Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2))) = (x * Fc) * (b * B) / (2 * n) := by
        field_simp
      rw [e, le_div_iff₀ (mul_pos two_pos hnpos)]
      linarith [mul_le_mul_of_nonneg_right hxF (mul_nonneg hb.le hBpos.le)]
    linarith
  have hS1pos : 0 < S1 := pos_of_mul_pos_right (by linarith) hx.le
  have hmean : 2 * S1 ≤ x * S1 ^ 2 / V := by
    rw [le_div_iff₀ hV]; linarith [mul_le_mul_of_nonneg_left h2V hS1pos.le]
  have hcount : (((F ×ˢ F).filter fun p => ¬ IsTypical n K c ξ p.1 p.2).card : ℝ) * b ≤
      x * S1 ^ 2 / V := by
    have hat : (n : ℝ) ^ 2 * (((F ×ˢ F).filter fun p => ¬ IsTypical n K c ξ p.1 p.2).card : ℝ)
        ≤ Fc ^ 2 := hNa n (by omega)
    set At : ℝ := (((F ×ˢ F).filter fun p => ¬ IsTypical n K c ξ p.1 p.2).card : ℝ)
    rw [le_div_iff₀ hV, hBn']
    have hZ0 : 0 ≤ b * B * g * (1 - x / 16) := by
      have : 0 ≤ 1 - x / 16 := by linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg hb.le hBpos.le) hgpos.le) this
    have hS1sq : (Fc * (b * B * g * (1 - x / 16))) ^ 2 ≤ S1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hFc0 hZ0) hS1 2
    have hk : 1 ≤ x * (n : ℝ) ^ 2 * g ^ 2 * (1 - x / 16) ^ 2 := by
      have h1 : 3 ≤ n * g ^ 2 := by rw [div_le_iff₀ hnpos] at hg2; linarith
      have h2 : 1 / 2 ≤ (1 - x / 16) ^ 2 := aux_half hx.le hx1
      have h3 : 6 ≤ (x * n) * (n * g ^ 2) := by
        have := mul_le_mul hxn h1 (by norm_num) (by linarith); linarith
      have := mul_le_mul h3 h2 (by norm_num) (by linarith)
      linarith
    calc At * b * (b * B ^ 2) = (n ^ 2 * At) * (b * B) ^ 2 / n ^ 2 := by field_simp
      _ ≤ Fc ^ 2 * (b * B) ^ 2 / n ^ 2 := by gcongr
      _ ≤ Fc ^ 2 * (b * B) ^ 2 / n ^ 2 * (x * n ^ 2 * g ^ 2 * (1 - x / 16) ^ 2) :=
          le_mul_of_one_le_right (by positivity) hk
      _ = x * (Fc * (b * B * g * (1 - x / 16))) ^ 2 := by field_simp
      _ ≤ x * S1 ^ 2 := mul_le_mul_of_nonneg_left hS1sq hx.le
  refine ⟨F, ?_, S1 / V, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hsum, hsq, -, hne⟩ := hFspec y hy
    refine ⟨hne hK hc1one, hsum, ?_⟩
    push_cast
    rw [hsq, ← hSneq]
    linarith [mul_lt_mul_of_pos_left (show qK s K / 2 < 1 / 4 by linarith) hnpos]
  · have hE : (2 : ℝ) ^ (α * n) =
        (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) * (2 : ℝ) ^ ((ε - 2 * ε₁) * n) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hαdef]; ring
    have hE2 : (2 : ℝ) ^ ((ε / 3) * n) ≤ (2 : ℝ) ^ ((ε - 2 * ε₁) * n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith) hnpos.le)
    have h8 := hNε n (by omega)
    have hFα : (2 : ℝ) ^ (α * n) * B ≤ Fc := by
      calc (2 : ℝ) ^ (α * n) * B ≤ (2 : ℝ) ^ (α * n) * (2 : ℝ) ^ ((n : ℝ) / d) :=
            mul_le_mul_of_nonneg_left hB2 (by positivity)
        _ = _ := hsplit2.symm
        _ ≤ Fc := hFbig
    have hμ : (2 : ℝ) ^ (α * n) ≤ S1 / V * (2 * n) := by
      rw [hBn', div_mul_eq_mul_div, le_div_iff₀ (mul_pos hb (pow_pos hBpos 2))]
      have e : Fc * (b * B) * ((1 / (n : ℝ)) * (1 / 2)) * (2 * n) = Fc * (b * B) := by
        field_simp
      linarith [mul_le_mul_of_nonneg_right hFα (mul_nonneg hb.le hBpos.le),
        mul_le_mul_of_nonneg_right hS1low (by linarith : (0 : ℝ) ≤ 2 * n)]
    have : 4 * (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) * (2 * n) ≤ S1 / V * (2 * n) := by
      calc 4 * (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) * (2 * n)
          = (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) * (8 * n) := by ring
        _ ≤ (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) * (2 : ℝ) ^ ((ε - 2 * ε₁) * n) :=
            mul_le_mul_of_nonneg_left (h8.trans hE2) (by positivity)
        _ = (2 : ℝ) ^ (α * n) := hE.symm
        _ ≤ S1 / V * (2 * n) := hμ
    exact le_of_mul_le_mul_right this (by linarith)
  · rw [sum_relCount_eq]; exact (div_mul_cancel₀ S1 hV.ne').symm
  · rw [sum_relCount_sq_eq]
    have hsp := second_moment_split F (fun y => -y) (fun y => (relN1 B y : ℝ))
      (fun y y' => (relN2 B y y' : ℝ)) (IsTypical n K c ξ) V b x hV hb.le hx.le
      (fun y _ => Nat.cast_nonneg _) (fun y _ y' _ _ => hDiag y y')
      (fun y hy y' hy' _ ht => hTyp y hy y' hy' ht) (fun y hy y' hy' hd _ => hAtyp y hy y' hy' hd)
      hcount hmean
    rw [← hS1def] at hsp
    have e1 : (S1 / V) ^ 2 * V = S1 ^ 2 / V := by field_simp
    have e2 : η * (S1 / V) ^ 2 * V = η * (S1 ^ 2 / V) := by field_simp
    have e3 : (1 + 3 * x) * S1 ^ 2 / V = S1 ^ 2 / V + 3 * x * (S1 ^ 2 / V) := by ring
    rw [e1, e2]
    have hQ : 0 ≤ S1 ^ 2 / V := div_nonneg (sq_nonneg _) hV.le
    linarith [mul_le_mul_of_nonneg_right hxη hQ]

open Classical in
/-- **Theorem A (note 19), conditional on `latticeLLT`** (and on the LEAF lemmas above).
Same statement as `PaperResults.theoremA`; `theoremA := theoremA_of_LLT latticeLLT`. -/
theorem theoremA_of_LLT (hLLT : LatticeLLT) (d ε : ℝ) (hd : 1 / loC0 < d) (hε : 0 < ε) :
    ∃ δ > 0, ∀ D > 0, ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ B : ℕ,
      (2 : ℝ) ^ ((n : ℝ) / D) ≤ B → (B : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / d) →
      (((loBox n B).filter fun a => ¬ ∀ e : Fin n → ℤ, (∀ i, e i = 0 ∨ e i = 1) →
          (1 / 2 - δ) * (n : ℝ) ≤ ∑ i, ((e i : ℤ) : ℝ) →
          2 * (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) ≤ (loRelations a e ((1 / 2 - δ) * n)).card).card
          : ℝ) ≤ η * (B : ℝ) ^ n := by
  obtain ⟨δ, hδ, hδ2, hfam⟩ := hfam_of_leaves hLLT d ε hd hε
  exact ⟨δ, hδ, theoremA_of_family d ε δ hδ hδ2 hfam⟩

end HfamProof

open Classical in
/-- **Note 19, Theorem A** ("almost no" side of LO §5(2)). Fix `d > 1/c₀`, `ε > 0`. There is
`δ > 0` such that for every fixed `D > 0`, w.h.p. over `a ∈ [1,B]^n` (uniformly in
`2^{n/D} ≤ B ≤ 2^{n/d}`), simultaneously for every 0/1 vector `e` with `Σe_i ≥ (1/2-δ)n`, the
lattice `L(a, M(a,e))` contains at least `2^{(c₀-1/d-ε)n}` vectors `(y,0)` up to sign (i.e. at
least twice that many `y`) with `Σy = 0`, `⟨y,a⟩ = 0`, `|y|² < (1/2-δ)n`, `(y,0) ∉ ℤe`.
Proved as `theoremA_of_LLT latticeLLT` (section `HfamProof`). -/
theorem theoremA (d ε : ℝ) (hd : 1 / loC0 < d) (hε : 0 < ε) :
    ∃ δ > 0, ∀ D > 0, ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ B : ℕ,
      (2 : ℝ) ^ ((n : ℝ) / D) ≤ B → (B : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / d) →
      (((loBox n B).filter fun a => ¬ ∀ e : Fin n → ℤ, (∀ i, e i = 0 ∨ e i = 1) →
          (1 / 2 - δ) * (n : ℝ) ≤ ∑ i, ((e i : ℤ) : ℝ) →
          2 * (2 : ℝ) ^ ((loC0 - 1 / d - ε) * n) ≤ (loRelations a e ((1 / 2 - δ) * n)).card).card
          : ℝ) ≤ η * (B : ℝ) ^ n := by
  exact theoremA_of_LLT latticeLLT d ε hd hε

/-- **Note 19, Lemma 0**: `lim (1/n) log₂ S_n(ωn) = c(ω)` for `ω > 0` (so `loC0` is LO's `c₀`
of (5.2)). Proved: upper bound L1 (`ballCount_le_theta`); lower bound by a tilted Chebyshev count
(`ballCount_ge`, replacing the note's type-class step L5) at a truncated saddle point
(`exists_saddle`, replacing L2/L6). -/
theorem lemma0 (ω : ℝ) (hω : 0 < ω) :
    Filter.Tendsto (fun n : ℕ => Real.logb 2 (ballCount n ⌊ω * n⌋₊) / n) Filter.atTop
      (nhds (cOmega ω)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ T : ℝ, ∀ᶠ n : ℕ in Filter.atTop, T ≤ (n : ℝ) := fun T =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop T
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower bound
    set c := cOmega ω
    set ε : ℝ := (c - a) * Real.log 2 / 4 with hε
    have hεpos : 0 < ε := by have : 0 < c - a := by linarith
                             positivity
    obtain ⟨s, hs, K, hqω, hsad⟩ := exists_saddle hω hεpos
    set q := qK s K
    set η : ℝ := min ((ω - q) / 2) (ε / s) with hη
    have hηpos : 0 < η := lt_min (by linarith) (by positivity)
    have hη1 : η ≤ (ω - q) / 2 := min_le_left _ _
    have hη2 : s * η ≤ ε := by
      have := min_le_right ((ω - q) / 2) (ε / s)
      rw [← hη] at this
      calc s * η ≤ s * (ε / s) := mul_le_mul_of_nonneg_left this hs.le
        _ = ε := by field_simp
    have hgap : 0 < ω - q - η := by linarith
    filter_upwards [hev 1, hev (K / ω), hev (1 / (ω - q - η)), hev (2 * (K : ℝ) ^ 4 / η ^ 2),
      hev (2 / (c - a) + 1)] with n h1 h2 h3 h4 h5
    have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hnR : (0 : ℝ) < n := by linarith
    set R := ⌊ω * n⌋₊
    have hKR : K ≤ R := by
      apply Nat.le_floor
      rw [div_le_iff₀ hω] at h2; linarith
    have hRq : (n : ℝ) * (q + η) ≤ R := by
      have hfl : ω * n - 1 < R := by
        have := Nat.lt_floor_add_one (ω * n); simp only [R]; linarith
      rw [div_le_iff₀ hgap] at h3
      nlinarith
    have hlow := ballCount_ge n R K hs.le hηpos hn hKR hRq
    have hhalf : (K : ℝ) ^ 4 / (η ^ 2 * n) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h4
      nlinarith
    have hY : Real.exp (s * n * (q - η)) * thetaK s K ^ n * (1 / 2) ≤ ballCount n R := by
      refine le_trans ?_ hlow
      have := thetaK_pos s K
      gcongr
      linarith
    have hYpos : 0 < Real.exp (s * n * (q - η)) * thetaK s K ^ n * (1 / 2) := by
      have := thetaK_pos s K; positivity
    have hlog : Real.log (Real.exp (s * n * (q - η)) * thetaK s K ^ n * (1 / 2)) ≤
        Real.log (ballCount n R) := Real.log_le_log hYpos hY
    have hθK := thetaK_pos s K
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity)
      (by positivity), Real.log_exp, Real.log_pow] at hlog
    have hhalf' : Real.log (1 / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hhalf'] at hlog
    rw [Real.logb, div_div, lt_div_iff₀ (by positivity)]
    have h5' : 2 < n * (c - a) := by
      have hca : 0 < c - a := by linarith
      rw [div_add_one hca.ne', div_le_iff₀ hca] at h5; nlinarith
    nlinarith
  · -- upper bound
    obtain ⟨⟨s, hs⟩, hfs⟩ := exists_lt_of_ciInf_lt (show cOmega ω < b from hb)
    simp only at hfs
    rw [Set.mem_Ioi] at hs
    filter_upwards [hev 1] with n h1
    have hnR : (0 : ℝ) < n := by linarith
    set R := ⌊ω * n⌋₊
    have hR : (R : ℝ) ≤ ω * n := Nat.floor_le (by positivity)
    have hup := ballCount_le_theta n R hs
    have hpos : (0 : ℝ) < ballCount n R := by exact_mod_cast one_le_ballCount n R
    have hθ := one_le_theta hs
    have hlog : Real.log (ballCount n R) ≤ s * R + n * Real.log (theta s) := by
      have := Real.log_le_log hpos hup
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at this
    have hf := log_two_mul_fOmega ω s
    refine lt_of_le_of_lt ?_ hfs
    rw [Real.logb, div_div, div_le_iff₀ (by positivity)]
    nlinarith

end TheoremA

section Theorem1'

open Classical in
/-- Relation vectors of Theorem 1′: `y ≠ 0`, `Σy = 0`, `⟨y,a⟩ = 0`, `4|y|² < n`. -/
noncomputable def cjRelations {n : ℕ} (a : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ => Icc (-(n : ℤ)) n).filter fun y =>
    y ≠ 0 ∧ ∑ i, y i = 0 ∧ ∑ i, y i * a i = 0 ∧ 4 * ∑ i, y i ^ 2 < n

/-- Each counted relation is a nonzero vector `(2y,0)` of the CJLOSS lattice, of squared norm
`< n = |v*|²`, different from `±v*` (for every `N`, `T`, `x*`). -/
theorem cj_shortVector_of_mem {n : ℕ} (hn : 0 < n) (a : Fin n → ℤ) (N T : ℤ) (xs y : Fin n → ℤ)
    (hy : y ∈ cjRelations a) :
    ((2 : ℤ) • y, (0 : ℤ)) ∈ cjLattice a N T ∧ ((2 : ℤ) • y, (0 : ℤ)) ≠ 0 ∧
      sqNorm ((2 : ℤ) • y, (0 : ℤ)) < n ∧
      ((2 : ℤ) • y, (0 : ℤ)) ≠ cjTarget xs ∧ ((2 : ℤ) • y, (0 : ℤ)) ≠ -cjTarget xs := by
  simp only [cjRelations, mem_filter] at hy
  obtain ⟨-, hy0, -, hya, hyn⟩ := hy
  refine ⟨relation_mem_cjLattice a N T y hya, ?_, ?_, cj_relation_ne_target hn xs y⟩
  · intro h
    apply hy0
    have h1 := congrArg Prod.fst h
    funext i
    have := congrFun h1 i
    simp at this
    simpa using this
  · simp only [sqNorm, Pi.smul_apply, smul_eq_mul]
    have : ∑ i, (2 * y i) ^ 2 = 4 * ∑ i, y i ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this]; simpa using hyn

end Theorem1'


/-! ## Bridge to formal-conjectures

Verbatim copies of the definitions of `FormalConjectures/Paper/LagariasOdlyzko.lean` (namespace
`LagariasOdlyzko`, nested here as `PaperResults.LagariasOdlyzko`), and a proof of its
`research solved` statement from `theoremA`. -/

namespace LagariasOdlyzko

/-- The basis of the Lagarias–Odlyzko lattice [LO85, (2.4)]: `b_i = (u_i, -a_i)` for `i ≤ n`
(`u_i` the `i`-th unit vector) and `b_{n+1} = (0, M)`, as vectors in `ℤⁿ × ℤ`. -/
def basis {n : ℕ} (a : Fin n → ℤ) (M : ℤ) : Fin n ⊕ Unit → (Fin n → ℤ) × ℤ
  | .inl i => (Pi.single i 1, -a i)
  | .inr _ => (0, M)

/-- The Lagarias–Odlyzko lattice `L(a, M) ⊆ ℤⁿ × ℤ` spanned by `basis a M` [LO85, (2.4)]. -/
def lattice {n : ℕ} (a : Fin n → ℤ) (M : ℤ) : Submodule ℤ ((Fin n → ℤ) × ℤ) :=
  Submodule.span ℤ (Set.range (basis a M))

/-- The subset-sum target `M(a, e) = ∑ eᵢ aᵢ` of the planted solution `e` [LO85, (3.2)]. -/
def target {n : ℕ} (a e : Fin n → ℤ) : ℤ := ∑ i, e i * a i

/-- The squared Euclidean norm on `ℤⁿ × ℤ`. -/
def sqNorm {n : ℕ} (v : (Fin n → ℤ) × ℤ) : ℤ := (∑ i, v.1 i ^ 2) + v.2 ^ 2

/-- The planted vector `(e, 0) ∈ L(a, M(a, e))` [LO85, (3.4)] is *a* shortest nonzero vector of
the lattice: no nonzero lattice vector is strictly shorter. Ties are allowed, so this is the
weakest reading of "`e` is the nonzero vector of shortest Euclidean norm in `L`" [LO85, Thm 3.3],
and "almost no `a` satisfy it" is the strongest reading of the "almost no" half of [LO85, §5(2)].
In particular it is implied by "`±(e, 0)` are the only shortest nonzero vectors". -/
def PlantedIsShortest {n : ℕ} (a e : Fin n → ℤ) : Prop :=
  ∀ w ∈ lattice a (target a e), w ≠ 0 → sqNorm ((e, 0) : (Fin n → ℤ) × ℤ) ≤ sqNorm w

/-- The Jacobi theta function `θ(s) = ∑_{k ∈ ℤ} e^{-s k²}` (for `s > 0`). -/
noncomputable def theta (s : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-s * (k : ℝ) ^ 2)

/-- The constant `c₀ = inf_{s > 0} (log₂ θ(s) + s · (1/2) / ln 2) = 1.5472433…`.
By the saddle-point (Chernoff) bound and its converse, this infimum is
`lim_{n → ∞} (1/n) log₂ #{x ∈ ℤⁿ : ‖x‖² ≤ n/2}`, which is how [LO85, (5.2)] defines `c₀`
(printed there without the factor `1/n`); LO's
Thm 3.2 evaluates the same expression at `s = x₀ = 0.997994` to get `c₀ ≤ 1.54725`.
The conjectured critical density is `β₀ = 1/c₀ = 0.6463107…`. -/
noncomputable def c₀ : ℝ :=
  ⨅ s : Set.Ioi (0 : ℝ), (Real.logb 2 (theta s) + s * (1 / 2) / Real.log 2)

/-- The sample space of LO's weights `a ∈ [1, B]ⁿ` [LO85, (3.3)]. -/
def sampleBox (n B : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) B

open Classical in
/-- **The "almost no" half of Lagarias–Odlyzko 1985, §5(2)**, exactly as stated in
`FormalConjectures/Paper/LagariasOdlyzko.lean` (`almost_no_above_critical_density`),
proved from `theoremA`. -/
theorem lagariasOdlyzko_sharpness_fc (d : ℝ) (hd : 1 / c₀ < d) :
    ∃ δ > 0, ∀ η > 0, ∀ᶠ n in Filter.atTop,
      (((sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊).filter fun a =>
          ∃ e : Fin n → ℤ, (∀ i, e i = 0 ∨ e i = 1) ∧ (1 / 2 - δ) * (n : ℝ) ≤ ∑ i, (e i : ℝ) ∧
            PlantedIsShortest a e).card : ℝ) ≤
        η * (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) ^ n := by
  have hd' : 1 / loC0 < d := hd
  have hdpos : 0 < d := lt_trans (one_div_pos.2 loC0_pos) hd'
  obtain ⟨δ, hδ, hA⟩ := theoremA d 1 hd' one_pos
  refine ⟨δ, hδ, fun η hη => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hA (2 * d) (by positivity) η hη
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ ⌈2 * d⌉₊, fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := le_of_max_le_left hn
  have hn₁ : 2 * d ≤ (n : ℝ) := (Nat.ceil_le.1 (le_of_max_le_right hn))
  set x : ℝ := (2 : ℝ) ^ ((n : ℝ) / (2 * d)) with hx
  have hx2 : (2 : ℝ) ≤ x := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (2 * d) := by rw [le_div_iff₀ (by positivity)]; linarith
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have hsq : (2 : ℝ) ^ ((n : ℝ) / d) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
    push_cast
    ring
  have hlow : (2 : ℝ) ^ ((n : ℝ) / (2 * d)) ≤ (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) := by
    rw [← hx, hsq]
    have := Nat.lt_floor_add_one (x ^ 2)
    nlinarith
  have hup : (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / d) :=
    Nat.floor_le (by positivity)
  refine le_trans ?_ (hN₀ n hn₀ _ hlow hup)
  have hbox : sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ = loBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ := rfl
  rw [hbox]
  exact_mod_cast Finset.card_le_card fun a ha => by
    rw [Finset.mem_filter] at ha ⊢
    obtain ⟨haB, e, he, hw, hP⟩ := ha
    refine ⟨haB, fun hall => ?_⟩
    have hcard := hall e he hw
    have hpos : 0 < (loRelations a e ((1 / 2 - δ) * n)).card := by
      have : (0 : ℝ) < (loRelations a e ((1 / 2 - δ) * n)).card :=
        lt_of_lt_of_le (by positivity) hcard
      exact_mod_cast this
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
    simp only [loRelations, Finset.mem_filter] at hy
    obtain ⟨-, hy0, -, -, hyL, hyR, -⟩ := hy
    have hle := hP (y, 0) hyL (by simpa using hy0)
    have hee : ∀ i, e i ^ 2 = e i := fun i => by rcases he i with h | h <;> simp [h]
    have h1 : sqNorm ((e, 0) : (Fin n → ℤ) × ℤ) = ∑ i, e i := by
      simp [sqNorm, hee]
    have h2 : sqNorm ((y, 0) : (Fin n → ℤ) × ℤ) = ∑ i, y i ^ 2 := by simp [sqNorm]
    rw [h1, h2] at hle
    have hle' : ((∑ i, e i : ℤ) : ℝ) ≤ ((∑ i, y i ^ 2 : ℤ) : ℝ) := by exact_mod_cast hle
    push_cast at hle' hyR hw
    linarith

end LagariasOdlyzko

end PaperResults

/-! ## The Challenge theorem, proved -/

namespace LagariasOdlyzko

open Classical in
/--
**The "almost no" half of the Lagarias–Odlyzko sharpness conjecture** [LO85, §5(2)].

For every density `d > 1/c₀ = 0.6463…` there is `δ > 0` such that for every `η > 0` and all large
`n`, among the weight vectors `a ∈ [1, B]ⁿ`, `B = ⌊2^{n/d}⌋`, at most a fraction `η` admit some
`e ∈ {0,1}ⁿ` with `∑ eᵢ ≥ (1/2 − δ)n` for which the planted vector `(e, 0)` is a shortest nonzero
vector of the lattice `L(a, ∑ eᵢ aᵢ)`.
-/
theorem almost_no_above_critical_density (d : ℝ) (hd : 1 / c₀ < d) :
    ∃ δ > 0, ∀ η > 0, ∀ᶠ n in Filter.atTop,
      (((sampleBox n ⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊).filter fun a =>
          ∃ e : Fin n → ℤ, (∀ i, e i = 0 ∨ e i = 1) ∧ (1 / 2 - δ) * (n : ℝ) ≤ ∑ i, (e i : ℝ) ∧
            PlantedIsShortest a e).card : ℝ) ≤
        η * (⌊(2 : ℝ) ^ ((n : ℝ) / d)⌋₊ : ℝ) ^ n := by
  exact PaperResults.LagariasOdlyzko.lagariasOdlyzko_sharpness_fc d hd

end LagariasOdlyzko
