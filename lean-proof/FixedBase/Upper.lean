import FixedBase.Analytic
import FixedBase.Witness

namespace FixedBase.Witness
open OAI.PiExponent Filter
open scoped BigOperators Topology
noncomputable section
variable {b : ℕ} (v : Witness b)

def analyticData : PowerAnalytic.FixedData v.ν where
  base := ⟨v.θ, v.shape.A, v.shape.η, v.shape.A_pos,
    v.cast_θ.symm ▸ v.shape.theta_pos, v.shape.η_pos⟩
  m := v.m
  K := v.K
  w0 := v.w₀
  v0 := v.v₀
  F0 := v.F
  wstar := v.wmin
  p := v.p
  q := v.q
  K_pos := dimensionK_one_le _ v.shape.one_lt_C.le _
  w0_pos := v.hw₀
  v0_pos := v.hv₀
  F0_pos := v.hF
  wstar_pos := v.hkpos
  q_two := fun i => (v.f i).two_le_q
  wstar_lower := fun i => by
    change ((v.f v.k).weight : ℝ) ≤ ((v.f i).weight : ℝ)
    exact_mod_cast v.hk i
  approx := fun i => by simpa [Witness.p,Witness.q] using (v.f i).approx

def mainMin : ℝ := min (PowerAnalytic.collisionLimit v.analyticData) v.shape.mainExponent
def Ea : ℝ := v.analyticData.analyticError

theorem gap_concrete : 1 - v.D + (v.Ed + v.Ea) < v.mainMin := by
  have h := v.gap
  unfold Selection.eqThirteen at h
  have hc : PowerAnalytic.collisionLimit v.analyticData =
      (Real.log 2 / 4) * Parameters.collision v.shape.theta v.shape.A v.shape.B
        v.shape.C v.shape.η v.m := by
    dsimp [PowerAnalytic.collisionLimit,PowerAnalytic.collisionConstant,analyticData,Parameters.collision,K]
    rw [v.cast_θ,v.hv]
  rw [mainMin,hc]
  convert h using 1
  dsimp only [D,Ed,Ea,analyticData,PowerAnalytic.FixedData.analyticError,
    PowerAnalytic.FixedData.translationError,PowerAnalytic.FixedData.holomorphicError,
    Parameters.dimensionCost,Parameters.weightCost,Parameters.weightCoefficient,
    MatrixArithmetic.logWeights, Witness.q, wmin, Selection.BadFraction.weight, K]
  rw [v.hv,v.hw]
  ring

/-- The two analytic alternatives hold uniformly for every nonzero selected
minor, using the parameters of precisely this witness. -/
theorem upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ sel : v.Row H → v.Col H, (v.minor H sel).det ≠ 0 →
      Real.log ‖(v.minor H sel).det‖ / ((Fintype.card (v.Row H) : ℝ)*H)
        ≤ v.Ea - v.mainMin + ε := by
  let d := v.analyticData
  have hn : 0 ≤ v.ν := (lt_trans zero_lt_one v.hν).le
  have hε₂ : 0 < ε/2 := by linarith
  have hr := (PowerAnalytic.tendsto_analyticRemainder d).eventually (gt_mem_nhds hε₂)
  have hc := (PowerAnalytic.tendsto_collisionRate d).eventually
    (lt_mem_nhds (show PowerAnalytic.collisionLimit d - ε/2 < PowerAnalytic.collisionLimit d by linarith))
  filter_upwards [hr,hc,eventually_gt_atTop (0:ℝ)] with H hR hC hH
  intro sel hdet
  have hupper := PowerAnalytic.actual_minor_analytic_bound d hn hH sel hdet
  have hb := (PowerAnalytic.actualMean_bounds d H hH).2
  have h0 : PowerAnalytic.actualMean d H ≤ v.shape.theta := hb.trans_eq v.cast_θ
  have hmain : v.shape.mainExponent ≤
      v.ν * ((d.base.A : ℝ)*(1-d.base.eta) - PowerAnalytic.actualMean d H) := by
    apply mul_le_mul_of_nonneg_left _ hn
    exact sub_le_sub_left h0 _
  have hmin₁ : v.mainMin ≤ PowerAnalytic.collisionLimit d := min_le_left _ _
  have hmin₂ : v.mainMin ≤ v.shape.mainExponent := min_le_right _ _
  have hmax : max (-PowerAnalytic.collisionRate d H)
      (-v.ν * ((d.base.A : ℝ)*(1-d.base.eta)-PowerAnalytic.actualMean d H)) ≤ -v.mainMin+ε/2 := by
    apply max_le <;> linarith only [hmin₁,hmin₂,hmain,hC,hε₂]
  exact hupper.trans (by change d.analyticError + PowerAnalytic.analyticRemainder d H + _ ≤
                           d.analyticError - v.mainMin + ε
                         linarith only [hR,hmax])

end
end FixedBase.Witness
