import OAI.NumberTheory.PiExponent.Approximation.MatrixArithmetic

namespace FixedBase
open OAI.PiExponent

/-- The coefficient in the written version of (11), also for inclusive lcmUpto. -/
theorem log_lcm_le_four_log_two (n : ℕ) :
    Real.log (Nat.lcmUpto n : ℝ) ≤ (4 * Real.log 2) * n := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  by_cases hn : n ≤ 16
  · have hh := (Nat.le_of_dvd (Nat.factorial_pos n) (Nat.lcmUpto_dvd_factorial n)).trans
        (n.factorial_le_pow.trans (Nat.pow_le_pow_left hn n))
    have hpos : 0 < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n)
    have hr := Real.log_le_log hpos (show (Nat.lcmUpto n : ℝ) ≤ (16:ℝ)^n by exact_mod_cast hh)
    rw [Real.log_pow, show (16 : ℝ) = 2^4 by norm_num, Real.log_pow] at hr
    convert hr using 1 <;> push_cast <;> ring
  · have hx : (16:ℝ) ≤ n := by exact_mod_cast (show 16 ≤ n by omega)
    have hs : 4 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
    have hspos : 0 < Real.sqrt n := by linarith
    have hhalf := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
    norm_num at hhalf
    have ht := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt n / 4 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num), Real.log_sqrt (by positivity), h4] at ht
    have hlog : Real.log n ≤ Real.sqrt n * Real.log 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hhalf)]
    have hprod := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (n:ℝ))
    have hey : Real.sqrt n * Real.sqrt n = (n:ℝ) := Real.mul_self_sqrt (by positivity)
    rw [← mul_assoc, hey] at hprod
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    have hb := Chebyshev.psi_le (show (1:ℝ) ≤ n by linarith)
    rw [h4] at hb
    linarith

theorem log_denominator_le {m : ℕ} {q : Fin m → ℕ} (F v0 H : ℝ)
    (hF : 0 ≤ F) (hv0 : 0 < v0) (hH : 0 < H)
    (hw : ∀ i, 0 < MatrixArithmetic.logWeights q i) :
    Real.log (MatrixArithmetic.denominator q (MatrixArithmetic.truncationOrders q F v0) H) ≤
      H * ((4 * Real.log 2) * F * m / v0 +
        (4 * Real.log 2) * ∑ i, 1 / MatrixArithmetic.logWeights q i) := by
  let w := MatrixArithmetic.logWeights q
  let T := MatrixArithmetic.truncationOrders q F v0
  let L := 4 * Real.log 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  change Real.log (∏ i, (Nat.lcmUpto (T i) : ℝ) ^ ⌊H / w i⌋₊) ≤ _
  rw [Real.log_prod (by intro i hi; exact pow_ne_zero _ (by exact_mod_cast Nat.lcmUpto_ne_zero (T i)))]
  simp_rw [Real.log_pow]
  calc
    _ ≤ ∑ i, (H / w i) * (L * (T i : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (Nat.floor_le (div_nonneg hH.le (hw i).le)) (log_lcm_le_four_log_two _)
        (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _))))
        (div_nonneg hH.le (hw i).le)
    _ = (H * L) * ∑ i, (T i : ℝ) / w i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro; intro; ring
    _ ≤ (H * L) * (F * (m : ℝ) / v0 + ∑ i, 1 / w i) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hH.le hL)
      simpa [T, MatrixArithmetic.truncationOrders, w] using
        (Arithmetic.sum_ceil_truncation_div_le Finset.univ w F v0 hF hv0 (fun i _ => hw i))
    _ = _ := by dsimp [L,w]; ring

end FixedBase
