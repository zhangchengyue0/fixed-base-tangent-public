import FixedBase.Reduction

namespace FixedBase
open Filter
open scoped Topology
noncomputable section

/-- The elementary real estimate behind the final application. -/
theorem abs_tan_mul_intDistance_le_one (x : ℝ) :
    |Real.tan x| * intDistance (x * (2 / Real.pi)) ≤ 1 := by
  let z := x * (2 / Real.pi)
  let k := round z
  have hπ := Real.pi_pos
  have hrem : Real.pi * (z - (k : ℝ)) = 2 * x - (k : ℝ) * Real.pi := by
    dsimp [z]
    field_simp
  have hsmall : |Real.pi * (z - (k : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    have hh := mul_le_mul_of_nonneg_left (abs_sub_round z) hπ.le
    change Real.pi * |z - (round z : ℝ)| ≤ _
    linarith
  have hsin : 2 * intDistance z ≤ |Real.sin (2 * x)| := by
    calc
      _ = 2 / Real.pi * |Real.pi * (z - (k : ℝ))| := by
        rw [abs_mul, abs_of_pos hπ]
        dsimp only [intDistance, k]
        field_simp
      _ ≤ _ := Real.mul_abs_le_abs_sin hsmall
      _ = _ := by rw [hrem, Real.sin_sub_int_mul_pi, abs_mul]; simp
  have hprod : |Real.tan x| * |Real.sin (2 * x)| ≤ 2 := by
    by_cases hcos : Real.cos x = 0
    · simp [Real.tan_eq_sin_div_cos, hcos]
    · have hid : Real.tan x * Real.sin (2 * x) = 2 * Real.sin x ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
        field_simp
      rw [← abs_mul, hid, abs_of_nonneg (by positivity)]
      nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  have hh := mul_le_mul_of_nonneg_left hsin (abs_nonneg (Real.tan x))
  change |Real.tan x| * intDistance z ≤ 1
  linarith

theorem tangent_limit_of_powerNumeratorBound {b : ℕ} (hb : 2 ≤ b)
    (h : PowerNumeratorBound b) :
    Tendsto (fun n : ℕ => |Real.tan ((b : ℝ)^n)| / (b : ℝ)^n) atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun n => (b : ℝ)^n
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hB : Tendsto B atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb'
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hup : Tendsto (fun n : ℕ => (B n)^(-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hhalf).comp hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact Eventually.of_forall (fun n => div_nonneg (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg b) n))
  · filter_upwards [distance_of_powerNumeratorBound hb h (1 / 2) hhalf] with n hn
    have hB₀ : 0 < B n := pow_pos (zero_lt_one.trans hb') _
    let e := (B n)^(-(1 / 2 : ℝ))
    have he : 0 < e := Real.rpow_pos_of_pos hB₀ _
    have hrewrite : (b : ℝ)^(-(n : ℝ) * (1 / 2 : ℝ)) = e := by
      rw [neg_mul, ← mul_neg, Real.rpow_natCast_mul (zero_lt_one.trans hb').le]
    rw [hrewrite] at hn
    have htan : |Real.tan (B n)| * e ≤ 1 :=
      (mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans (abs_tan_mul_intDistance_le_one _)
    have hunit : e * B n * e = 1 := by
      calc
        _ = (B n)^(-(1 / 2 : ℝ)) * (B n)^(1 : ℝ) * (B n)^(-(1 / 2 : ℝ)) := by
          rw [Real.rpow_one]
        _ = (B n)^((-(1 / 2 : ℝ) + 1) + (-(1 / 2 : ℝ))) := by
          rw [← Real.rpow_add hB₀, ← Real.rpow_add hB₀]
        _ = 1 := by norm_num
    apply (div_le_iff₀ hB₀).2
    by_contra! hg
    have hh := mul_lt_mul_of_pos_right hg he
    linarith

end
end FixedBase
