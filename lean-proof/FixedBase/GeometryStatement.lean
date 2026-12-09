import FixedBase.Witness
import QuadraticPi.SeparatedWeightPA

/-! This adapter takes the explicit interpolation statement as an argument.
`FixedBase.Geometry` supplies its proof from the arXiv v1 source. -/

namespace FixedBase
open OAI.PiExponent QuadraticPi.SeparatedWeightPA

noncomputable section

private theorem Witness.truncation_large {b : ℕ} (v : Witness b) (i : Fin v.m) :
    MatrixArithmetic.logWeights v.q i / (v.θ : ℝ) ≤
      (MatrixArithmetic.truncationOrders v.q v.F v.v₀ i : ℝ) * (v.v₀ : ℝ) := by
  let w := MatrixArithmetic.logWeights v.q i
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hθ : 0 < (v.θ : ℝ) := v.cast_θ.symm ▸ v.shape.theta_pos
  have hF : 1 / (v.θ : ℝ) ≤ v.F := by
    have h := v.hFθ
    rw [← v.cast_θ] at h
    have h' : 1 / (v.θ : ℝ) < 2 / (v.θ : ℝ) := (div_lt_div_iff_of_pos_right hθ).mpr (by norm_num)
    exact (h'.trans h).le
  calc
    _ = (1 / (v.θ : ℝ)) * w := by ring
    _ ≤ v.F * w := mul_le_mul_of_nonneg_right hF hw
    _ ≤ _ := (div_le_iff₀ v.hv₀).mp (Nat.le_ceil _)

theorem exists_cofinalWitness_of_not_bound_of_pa (hPA : Statement)
    {b : ℕ} (hb : 2 ≤ b) (h : ¬ PowerNumeratorBound b) : ∃ v : Witness b, v.cofinal := by
  classical
  obtain ⟨ν, hν, s, F, hF, hFθ, m, hm, hvol, htotal, hSelect⟩ :=
    Selection.badData_of_not_bound hb h
  obtain ⟨w₀, v₀, hw, hv, hw₀, hv₀⟩ := s.rational_weights m
  have hθ : ((s.t ^ 2 : ℚ) : ℝ) = s.theta := by simp [Parameters.Shape.theta]
  have hθ₁ : s.theta < 1 := s.t_sq_lt_A.trans (s.A_lt_B.trans (s.B_lt_t.trans s.t_lt_one))
  let B : BaseData := {
    m := m, K := dimensionK s.C m, m_pos := hm,
    K_pos := dimensionK_one_le s.C s.one_lt_C.le m
    w0 := w₀, v0 := v₀, theta := s.t ^ 2
    w0_pos := by exact_mod_cast hw₀
    v0_pos := by exact_mod_cast hv₀
    theta_pos := by exact_mod_cast (hθ.symm ▸ s.theta_pos)
    theta_lt_one := by exact_mod_cast (hθ.symm ▸ hθ₁)
    fiber_volume := by
      have hh := hvol
      rw [← hθ] at hh
      exact_mod_cast hh
    total_volume := by
      have hh := htotal.trans_lt (by norm_num : (1:ℝ)/2 < 1)
      rw [← hw, ← hv, ← hθ] at hh
      exact_mod_cast hh }
  obtain ⟨T, hminor⟩ := cofinal_truncatedLog_minors hPA B
  obtain ⟨f, k, _hf, hT, hk, hk₀, hgap⟩ := hSelect T
  let v : Witness b := {
    ν, hν, shape := s, F, hF, hFθ, m, hm, w₀, v₀, hw, hv, hw₀, hv₀, f, k, hk,
    hkpos := hk₀, gap := hgap }
  let w : Fin B.m → ℚ := fun i => ((f i).weight : ℚ)
  have hW : AboveThresholds T w := by
    refine ⟨?_, hT⟩
    intro i
    have hi : 0 < (f i).weight := (show 0 < (f k).weight by exact_mod_cast hk₀).trans_le (hk i)
    change 0 < ((f i).weight : ℚ)
    exact_mod_cast hi
  have hcastW : (fun i : Fin B.m => (w i : ℝ)) = MatrixArithmetic.logWeights v.q := by
    funext i
    simp [w, v, Witness.q, MatrixArithmetic.logWeights, Selection.BadFraction.weight]
  let r := MatrixArithmetic.rationalCenters v.p v.q
  have hr (i : Fin B.m) : r i ≠ 0 := by
    have hqpos : 0 < v.q i := (by norm_num : 0 < 2).trans_le (f i).two_le_q
    have hbp : 0 < b := by omega
    have hp : (v.p i : ℂ) ≠ 0 := by
      have hpn : 0 < v.p i := by
        change 0 < 2 * (b : ℤ)^(f i).n
        positivity
      exact_mod_cast ne_of_gt hpn
    have hq : (v.q i : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hqpos
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hp) hq
  let U := MatrixArithmetic.truncationOrders v.q v.F v.v₀
  have hU (i : Fin B.m) : jetWeights B w i.succ ≤ (U i : ℚ) * jetWeights B w 0 := by
    change w i / B.theta ≤ (U i : ℚ) * B.v0
    have hi := v.truncation_large i
    rw [← hcastW] at hi
    change (w i : ℝ) / (B.theta : ℝ) ≤ (U i : ℝ) * (B.v0 : ℝ) at hi
    exact_mod_cast hi
  refine ⟨v, ?_⟩
  intro N
  have hH := hminor w hW r hr U hU N
  rw [hcastW] at hH
  obtain ⟨H, hNH, sel, _hinj, hsel⟩ := hH
  exact ⟨H, hNH, sel, hsel⟩

end
end FixedBase
