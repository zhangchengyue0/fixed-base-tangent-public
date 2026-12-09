import OAI.NumberTheory.PiExponent.Approximation.Parameters

namespace FixedBase

/-- For ν ≤ 2 the old data type is empty, independently of its constructor's API. -/
theorem old_parameters_empty {ν : ℝ} (hν : ν ≤ 2)
    (p : OAI.PiExponent.Parameters ν) : False := by
  have hθ := p.theta_pos
  have hθA := p.theta_lt_A
  have hAB := p.A_lt_B
  have hC : 0 < (p.C : ℝ) := lt_trans zero_lt_one p.one_lt_C
  have hA : 0 < (p.A : ℝ) := hθ.trans hθA
  have hAC : (p.A : ℝ) * p.C < 1 := (lt_div_iff₀ hC).mp (hAB.trans p.B_lt_inv_C)
  have hA2 : (p.A : ℝ) * p.A < p.theta := by
    calc
      _ < (p.A : ℝ) * (p.C * p.theta) := mul_lt_mul_of_pos_left (hAB.trans p.B_lt_C_theta) hA
      _ = ((p.A : ℝ) * p.C) * p.theta := by ring
      _ < 1 * (p.theta : ℝ) := mul_lt_mul_of_pos_right hAC hθ
      _ = _ := one_mul _
  have hup := mul_le_mul_of_nonneg_right hν (sub_nonneg.mpr hθA.le)
  nlinarith [p.approximation_gap, sq_nonneg ((p.A : ℝ) - 1)]

end FixedBase
