import Mathlib

namespace FixedBase
open Filter
open scoped Topology
noncomputable section

/-- Distance to the closest integer. -/
def intDistance (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem intDistance_le (x : ℝ) (z : ℤ) : intDistance x ≤ |x - (z : ℝ)| :=
  round_le x z

/-- The exponent in the question, with infinitely often along natural exponents. -/
def vb (b : ℕ) (x : ℝ) : ℝ :=
  sSup {v : ℝ | 0 ≤ v ∧
    ∃ᶠ n : ℕ in atTop, intDistance ((b : ℝ)^n * x) < (b : ℝ)^(-(n : ℝ)*v)}

/-- Eventual exclusion of (2), allowing every positive, unreduced denominator. -/
def PowerNumeratorBound (b : ℕ) : Prop :=
  ∀ ν : ℝ, 1 < ν → ∀ᶠ n : ℕ in atTop, ∀ q : ℤ, 0 < q →
    (q : ℝ)^(-ν) < |Real.pi - 2*(b : ℝ)^n / q|

theorem vb_zero_of_distance {b : ℕ} {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (b : ℝ)^(-(n : ℝ)*ε) ≤ intDistance ((b : ℝ)^n*x)) : vb b x = 0 := by
  let S : Set ℝ := {v | 0 ≤ v ∧
    ∃ᶠ n : ℕ in atTop, intDistance ((b : ℝ)^n*x) < (b : ℝ)^(-(n : ℝ)*v)}
  have h0 : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, Filter.Eventually.frequently (Eventually.of_forall ?_)⟩
    intro n
    simpa only [intDistance, mul_zero, Real.rpow_zero] using
      (lt_of_le_of_lt (abs_sub_round ((b : ℝ)^n*x)) (by norm_num : (1:ℝ)/2 < 1))
  have heq : S = {0} := by
    ext v
    constructor
    · rintro ⟨hv, hf⟩
      by_contra hn
      have hv' : v ≠ 0 := by simpa using hn
      exact hf ((h v (lt_of_le_of_ne hv (Ne.symm hv'))).mono (fun _ hle => not_lt.mpr hle))
    · rintro rfl
      exact h0
  change sSup S = 0
  rw [heq, csSup_singleton]

theorem distance_of_powerNumeratorBound {b : ℕ} (hb : 2 ≤ b)
    (exc : PowerNumeratorBound b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (b : ℝ)^(-(n : ℝ)*ε) ≤
      intDistance ((b : ℝ)^n*(2/Real.pi)) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : 0 < (b:ℝ) := lt_trans zero_lt_one hb'
  have hp := Real.pi_gt_three
  have hπ := Real.pi_pos
  let B : ℕ → ℝ := fun n => (b : ℝ)^n
  let X : ℕ → ℝ := fun n => B n * (2/Real.pi)
  let q : ℕ → ℤ := fun n => round (X n)
  have hB : Tendsto B atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb'
  have hX : Tendsto X atTop atTop := hB.atTop_mul_const (by positivity : 0 < 2/Real.pi)
  have hq : Tendsto (fun n => (q n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [hX.eventually_ge_atTop (c+1)] with n hn
    have hround := (abs_le.mp (abs_sub_round (X n))).2
    change c ≤ (round (X n) : ℝ)
    linarith
  have hlarge : ∀ᶠ n : ℕ in atTop, Real.pi ≤ (q n : ℝ)^(ε/2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp hq).eventually_ge_atTop _
  filter_upwards [exc (1+ε/2) (by linarith), hlarge, hq.eventually_ge_atTop 1,
      hB.eventually_ge_atTop 2] with n hn hbig hqn hBn
  have hqp : 0 < (q n : ℝ) := by linarith
  have hqz : 0 < q n := by exact_mod_cast hqp
  have hqB : (q n : ℝ) ≤ B n := by
    have hrat : 2/Real.pi ≤ (2:ℝ)/3 := (div_le_div_iff₀ hπ (by norm_num)).mpr (by linarith)
    have he := mul_le_mul_of_nonneg_left hrat (by linarith : 0 ≤ B n)
    have hh := (abs_le.mp (abs_sub_round (X n))).1
    change -(1/2:ℝ) ≤ X n - (q n : ℝ) at hh
    dsimp only [X] at hh
    linarith
  have hrewrite : (b : ℝ)^(-(n:ℝ)*ε) = (B n)^(-ε) := by
    rw [neg_mul, ← mul_neg, Real.rpow_natCast_mul hb0.le]
  rw [hrewrite]
  change (B n)^(-ε) ≤ |X n - (q n : ℝ)|
  by_contra! hsmall
  have hdist := lt_of_lt_of_le hsmall
    (Real.rpow_le_rpow_of_nonpos hqp hqB (by linarith : -ε ≤ 0))
  have hid : |Real.pi - 2*B n/(q n : ℝ)| = (Real.pi/(q n : ℝ)) * |X n - (q n : ℝ)| := by
    calc
      _ = |-(Real.pi/(q n : ℝ)) * (X n - (q n : ℝ))| := by
        congr 1
        dsimp [X]
        field_simp
        <;> ring
      _ = _ := by rw [abs_mul, abs_neg, abs_of_pos (div_pos hπ hqp)]
  have hcoef : Real.pi / (q n : ℝ) * ((q n : ℝ)^(-ε)) ≤ (q n : ℝ)^(-(1+ε/2)) := by
    calc
      _ ≤ (q n : ℝ)^(ε/2) / (q n : ℝ) * (q n : ℝ)^(-ε) := by gcongr
      _ = _ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (q n : ℝ),
          ← Real.rpow_add hqp, ← Real.rpow_add hqp]
        congr 1
        ring
  have hstrict := hn (q n) hqz
  change (q n : ℝ)^(-(1+ε/2)) < |Real.pi - 2*B n/(q n : ℝ)| at hstrict
  rw [hid] at hstrict
  exact (not_lt_of_ge (hcoef.trans hstrict.le)) (mul_lt_mul_of_pos_left hdist (div_pos hπ hqp))

/-- This implication records the remaining Diophantine hypothesis explicitly. -/
theorem vb_two_div_pi_of_powerNumeratorBound {b : ℕ} (hb : 2 ≤ b)
    (exc : PowerNumeratorBound b) : vb b (2/Real.pi) = 0 :=
  vb_zero_of_distance (distance_of_powerNumeratorBound hb exc)

end
end FixedBase
