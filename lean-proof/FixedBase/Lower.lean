import FixedBase.Packing
import FixedBase.Witness
import FixedBase.ConcreteArithmetic
import FixedBase.Lcm

/-! Specialize the exact lattice-packing bound to the actual interpolation minor. -/

namespace FixedBase.Witness

open Filter OAI.PiExponent MatrixArithmetic
open scoped BigOperators Topology
noncomputable section

variable {b : ℕ} (v : FixedBase.Witness b)

private def denomError : ℝ := (4*Real.log 2)*v.F*v.m/v.v₀ +
    (4*Real.log 2)*(∑ i, 1/logWeights v.q i)

/-- The nonzero-term data obtained after expanding the actual cleared minor. -/
private def HasTerm (H : ℝ) (sel : v.Row H → v.Col H) : Prop :=
  ∃ a : v.Row H → Fin v.m → ℕ,
    Function.Injective (fun r => (r.2.1 0, a r)) ∧
    (∀ r i, r.2.1 i.succ ≤ a r i) ∧
    (∀ r, ∑ i, logWeights v.q i * (a r i : ℝ) ≤ H) ∧
    -(Fintype.card (v.Row H) : ℝ)*Real.log (denominator v.q
        (truncationOrders v.q v.F v.v₀) H) - columnCost v.q sel +
      rowCost v.K v.v₀ v.θ v.q H +
      ((∑ r, ∑ i, (v.f i).n * (a r i-r.2.1 i.succ) : ℕ):ℝ)*Real.log b ≤
        Real.log ‖(v.minor H sel).det‖

private theorem lower_from_costs (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hterms : ∀ H, 0 < H → ∀ sel : v.Row H → v.Col H,
      (v.minor H sel).det ≠ 0 → v.HasTerm H sel)
    (hden : ∀ H, 0 < H → Real.log (denominator v.q (truncationOrders v.q v.F v.v₀) H)
      ≤ H*v.denomError) :
    ∀ᶠ H : ℝ in atTop, ∀ sel : v.Row H → v.Col H,
      (v.minor H sel).det ≠ 0 → -1 + v.D - v.Ed - δ ≤
        Real.log ‖(v.minor H sel).det‖/((Fintype.card (v.Row H):ℝ)*H) := by
  let W : Fin v.m → ℚ := fun i => (v.f i).weight
  have hq (i) : 2 ≤ v.q i := (v.f i).two_le_q
  have hwR (i) : 0 < logWeights v.q i := ceil_log_weight_pos (hq i)
  have hcast : (fun i => (W i : ℝ)) = logWeights v.q := by
    funext i
    simp [W,Selection.BadFraction.weight,logWeights,q]
  have hwQ (i) : 0 < W i := by
    have hh : 0 < (W i:ℝ) := by simpa only [← hcast] using hwR i
    exact_mod_cast hh
  have hK : 0 < v.K := Nat.zero_lt_one.trans_le
    (dimensionK_one_le _ v.shape.one_lt_C.le _)
  have hvQ : 0 < v.v₀ := by exact_mod_cast v.hv₀
  have hθR : 0 < (v.θ:ℝ) := v.cast_θ.symm ▸ v.shape.theta_pos
  have hθQ : 0 < v.θ := by exact_mod_cast hθR
  have hp := Packing.eventual_minor_eq11 v.hm hK W hwQ hvQ hθQ
    (E:=v.denomError) v.hkpos hδ
  rw [hcast] at hp
  have hwmin (i) : v.wmin ≤ logWeights v.q i := by
    change ((v.f v.k).weight:ℝ) ≤ ((v.f i).weight:ℝ)
    exact_mod_cast v.hk i
  have hround (i) : logWeights v.q i - 1 ≤ Real.log (v.q i) := by
    have hq1 : (1:ℝ) ≤ v.q i := by exact_mod_cast (show 1 ≤ v.q i by have := hq i; omega)
    have hx := Nat.ceil_lt_add_one (Real.log_nonneg hq1)
    unfold logWeights
    linarith
  have hpower (i) : Real.log (v.q i) ≤ ((v.f i).n:ℝ)*Real.log b := by
    have hh := Real.log_le_log (by exact_mod_cast (show 0 < v.q i by have := hq i; omega))
      (v.f i).q_lt_power.le
    simpa only [q,Real.log_pow] using hh
  filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with H hpack hH
  intro sel hn
  obtain ⟨a,hi,hβ,hs,ht⟩ := hterms H hH sel hn
  have hr := Packing.power_rounding_sum (logWeights v.q) (fun i => Real.log (v.q i))
    (fun i => (v.f i).n) a (fun r i => r.2.1 i.succ) v.hkpos hwmin hround hpower hβ hs
  have hc : columnCost v.q sel ≤ (Fintype.card (v.Row H):ℝ)*H :=
    selected_column_log_cost_le v.q hq v.hw₀ sel
  have hrc : (∑ r, Packing.cost (logWeights v.q) (a r)) -
        (Fintype.card (v.Row H):ℝ)*H/v.wmin ≤ rowCost v.K v.v₀ v.θ v.q H +
        ((∑ r, ∑ i, (v.f i).n*(a r i-r.2.1 i.succ) : ℕ):ℝ)*Real.log b := by
    simpa only [wmin,rowCost,mul_comm (Real.log _) (_ : ℝ)] using hr
  have hh := hpack a hi _ _ _ _ _ ht hc hrc (hden H hH)
  have hd : (v.m:ℝ)/((v.m:ℝ)+2)*(v.θ:ℝ)*(v.K:ℝ)^((v.m:ℝ)⁻¹) = v.D := by
    rw [v.cast_θ]
    rfl
  rw [hd] at hh
  change -1 + v.D - v.denomError - 1/v.wmin - δ ≤
    Real.log ‖(v.minor H sel).det‖/((Fintype.card (v.Row H):ℝ)*H) at hh
  have he : v.Ed = v.denomError+1/v.wmin := rfl
  rw [he]
  linarith only [hh]

/-- Equation (11) for the selected minor itself. No lower-bound, packing or
interpolation claim occurs as a hypothesis. -/
theorem lower (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, ∀ sel : v.Row H → v.Col H,
      (v.minor H sel).det ≠ 0 → -1 + v.D - v.Ed - δ ≤
        Real.log ‖(v.minor H sel).det‖/((Fintype.card (v.Row H):ℝ)*H) := by
  apply lower_from_costs v hb hδ
  · intro H _ sel hdet
    exact ConcreteArithmetic.selectedMinor_power_certificate b (fun i => (v.f i).n) v.q
      (by omega) (fun i => (v.f i).two_le_q) v.hw₀ sel hdet
  · intro H hH
    exact FixedBase.log_denominator_le v.F v.v₀ H v.hF.le v.hv₀ hH
      (fun i => ceil_log_weight_pos (v.f i).two_le_q)

end
end FixedBase.Witness

#print axioms FixedBase.Witness.lower
