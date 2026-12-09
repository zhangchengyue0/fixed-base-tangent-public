import FixedBase.Reduction

namespace FixedBase

open Filter

/-- Positive exponent-denominator pairs in the power-numerator inequality.
The fraction need not be reduced. -/
def powerApproximationPairs (b : ℕ) (ν : ℝ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧
    |Real.pi - 2*(b:ℝ)^p.1 / (p.2:ℝ)| ≤ (p.2:ℝ)^(-ν)}

/-- Eventual exclusion in the exponent implies finiteness of the entire set
of positive pairs. In fact every exceptional denominator satisfies q < b^n. -/
theorem finite_pairs_of_powerNumeratorBound {b : ℕ} (hb : 2 ≤ b)
    (h : PowerNumeratorBound b) (ν : ℝ) (hν : 1 < ν) :
    (powerApproximationPairs b ν).Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h ν hν)
  apply ((Set.finite_lt_nat N).prod (Set.finite_lt_nat (b^N))).subset
  rintro ⟨n,q⟩ ⟨_,hq,ha⟩
  change |Real.pi - 2*(b:ℝ)^n/(q:ℝ)| ≤ (q:ℝ)^(-ν) at ha
  have hn : n < N := by
    by_contra! hle
    have he := hN n hle (q:ℤ) (by exact_mod_cast hq)
    exact (not_lt_of_ge ha) (by simpa only [Int.cast_natCast] using he)
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < (q:ℝ) := zero_lt_one.trans_le hqR
  have herr := ha.trans (Real.rpow_le_one_of_one_le_of_nonpos hqR (by linarith))
  have hratio : 2 < 2*(b:ℝ)^n/q := by
    linarith [Real.pi_gt_three, le_abs_self (Real.pi-2*(b:ℝ)^n/q)]
  have hreal : (q:ℝ) < (b:ℝ)^n := by
    linarith [(lt_div_iff₀ hqpos).mp hratio]
  have hnat : q < b^n := by exact_mod_cast hreal
  exact ⟨hn,hnat.trans_le (Nat.pow_le_pow_right (by omega) hn.le)⟩

end FixedBase

#print axioms FixedBase.finite_pairs_of_powerNumeratorBound
