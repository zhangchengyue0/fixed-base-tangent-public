import FixedBase.Reduction

/-! Extended-valued formulation of the restricted exponent. The supremum
in `ℝ≥0∞` also represents unbounded spectra. Its value at zero is characterized
by a quantified eventual lower bound with no boundedness assumption. -/

namespace FixedBase
open Filter
open scoped ENNReal
noncomputable section

def exponentSpectrum (b : ℕ) (x : ℝ) : Set ℝ :=
  {v | 0 ≤ v ∧ ∃ᶠ n : ℕ in atTop,
    intDistance ((b : ℝ)^n*x) < (b : ℝ)^(-(n : ℝ)*v)}

def vbExtended (b : ℕ) (x : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' exponentSpectrum b x)

theorem intDistance_lt_iff_exists_integer (x t : ℝ) :
    intDistance x < t ↔ ∃ z : ℤ, |x - (z : ℝ)| < t :=
  ⟨fun h => ⟨round x,h⟩, fun ⟨z,h⟩ => (intDistance_le x z).trans_lt h⟩

/-- In particular the use of `atTop` matches an infinite set of integer
exponents, including when the same distance value occurs many times. -/
theorem mem_exponentSpectrum_iff_infinite (b : ℕ) (x v : ℝ) :
    v ∈ exponentSpectrum b x ↔ 0 ≤ v ∧
      {n : ℕ | intDistance ((b : ℝ)^n*x) < (b : ℝ)^(-(n : ℝ)*v)}.Infinite := by
  exact and_congr_right (fun _ => Nat.frequently_atTop_iff_infinite)

theorem exponentSpectrum_zero_mem (b : ℕ) (x : ℝ) : 0 ∈ exponentSpectrum b x := by
  refine ⟨le_rfl, Filter.Eventually.frequently (Eventually.of_forall ?_)⟩
  intro n
  simpa only [intDistance, mul_zero, Real.rpow_zero] using
    (lt_of_le_of_lt (abs_sub_round ((b : ℝ)^n*x)) (by norm_num : (1:ℝ)/2 < 1))

theorem vbExtended_eq_zero_iff_distance (b : ℕ) (x : ℝ) :
    vbExtended b x = 0 ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (b : ℝ)^(-(n : ℝ)*ε) ≤ intDistance ((b : ℝ)^n*x) := by
  constructor
  · intro h ε hε
    by_contra hn
    have hf : ∃ᶠ n : ℕ in atTop, intDistance ((b : ℝ)^n*x) < (b : ℝ)^(-(n : ℝ)*ε) :=
      fun hnot => hn (hnot.mono (fun _ hx => not_lt.mp hx))
    have hsup : ENNReal.ofReal ε ≤ vbExtended b x :=
      le_sSup (show ENNReal.ofReal ε ∈ ENNReal.ofReal '' exponentSpectrum b x from
        ⟨ε, ⟨hε.le,hf⟩, rfl⟩)
    rw [h] at hsup
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hε)) hsup
  · intro h
    apply le_antisymm _ bot_le
    apply sSup_le
    rintro _ ⟨v, ⟨_, hf⟩, rfl⟩
    have hv : v ≤ 0 := by
      by_contra! hv
      exact hf ((h _ hv).mono (fun _ hn => not_lt.mpr hn))
    simp [ENNReal.ofReal_eq_zero.mpr hv]

/-- With an upper bounded spectrum the real supremum used in `Reduction`
has the same zero criterion. This side condition matters for general `x`. -/
theorem vb_eq_zero_iff_distance_of_bounded {b : ℕ} {x : ℝ}
    (hbounded : BddAbove (exponentSpectrum b x)) :
    vb b x = 0 ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (b : ℝ)^(-(n : ℝ)*ε) ≤ intDistance ((b : ℝ)^n*x) := by
  refine ⟨?_, vb_zero_of_distance⟩
  intro h ε hε
  by_contra hn
  have hf : ∃ᶠ n : ℕ in atTop, intDistance ((b : ℝ)^n*x) < (b : ℝ)^(-(n : ℝ)*ε) :=
    fun hnot => hn (hnot.mono (fun _ hx => not_lt.mp hx))
  have hsup : ε ≤ vb b x := le_csSup hbounded ⟨hε.le, hf⟩
  rw [h] at hsup
  exact (not_le_of_gt hε) hsup

theorem exponentSpectrum_eq_singleton_of_distance {b : ℕ} {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (b : ℝ)^(-(n : ℝ)*ε) ≤ intDistance ((b : ℝ)^n*x)) :
    exponentSpectrum b x = {0} := by
  ext v
  constructor
  · rintro ⟨hv,hf⟩
    apply Set.mem_singleton_iff.mpr
    by_contra hn
    exact hf ((h v (lt_of_le_of_ne hv (Ne.symm hn))).mono (fun _ he => not_lt.mpr he))
  · rintro rfl
    exact exponentSpectrum_zero_mem _ _

/-- Applying the weak inequality at ε/2 recovers the pointwise strict
inequality at ε, for each fixed positive ε and base at least two. -/
theorem eventually_strict_of_distance {b : ℕ} {x : ℝ} (hb : 2 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (b : ℝ)^(-(n : ℝ)*ε) ≤ intDistance ((b : ℝ)^n*x)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (b : ℝ)^(-(n : ℝ)*ε) < intDistance ((b : ℝ)^n*x) := by
  intro ε hε
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  filter_upwards [h (ε/2) (half_pos hε), eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact (Real.rpow_lt_rpow_of_exponent_lt hb' (by nlinarith [mul_pos hn' hε])).trans_le hn

end
end FixedBase

#print axioms FixedBase.vbExtended_eq_zero_iff_distance
#print axioms FixedBase.vb_eq_zero_iff_distance_of_bounded
#print axioms FixedBase.eventually_strict_of_distance
