import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import OAI.NumberTheory.PiExponent.LocalAlgebra.Dimension

/-! The parameter selection in equation (13). The two dimension modules imported
from OpenAI's 2026-09-24 manuscript are pinned, with their license in `OAI/`.
The floor-root limit and the exponent-one margin here are additional arguments. -/

namespace FixedBase.Parameters

open Filter OAI.PiExponent
open scoped Topology BigOperators

noncomputable section

/-- The rational choices are made before the dimension or the weights. -/
structure Shape (ν : ℝ) where
  t : ℚ
  A : ℚ
  B : ℚ
  η : ℚ
  t_pos : 0 < (t : ℝ)
  t_lt_one : (t : ℝ) < 1
  t_sq_lt_A : (t : ℝ) ^ 2 < A
  A_lt_B : (A : ℝ) < B
  B_lt_t : (B : ℝ) < t
  η_pos : 0 < (η : ℝ)
  η_lt_one : (η : ℝ) < 1
  margin : 1 - (t : ℝ) < ν * ((A : ℝ) * (1 - η) - (t : ℝ) ^ 2)

theorem exists_shape (ν : ℝ) (hν : 1 < ν) : Nonempty (Shape ν) := by
  have hν₀ : 0 < ν := zero_lt_one.trans hν
  obtain ⟨t, htν, ht₁⟩ := exists_rat_btwn
    (show 1 / ν < 1 from (div_lt_iff₀ hν₀).2 (by linarith))
  have ht₀ : 0 < (t : ℝ) := (one_div_pos.mpr hν₀).trans htν
  have hprod := (div_lt_iff₀ hν₀).mp htν
  have hgap : 1 - (t : ℝ) < ν * ((t : ℝ) - (t : ℝ)^2) := by
    nlinarith [mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hprod)]
  have hlo : (t : ℝ)^2 + (1 - (t : ℝ)) / ν < t := by
    have hx : (1 - (t : ℝ)) / ν < t - (t : ℝ)^2 :=
      (div_lt_iff₀ hν₀).2 (by linarith)
    linarith
  obtain ⟨A, hAlo, hAt⟩ := exists_rat_btwn hlo
  obtain ⟨B, hAB, hBt⟩ := exists_rat_btwn hAt
  have htA : (t : ℝ)^2 < A := by
    have := div_pos (sub_pos.mpr ht₁) hν₀
    linarith
  have hA₀ : 0 < (A : ℝ) := (sq_nonneg (t : ℝ)).trans_lt htA
  have hx : (1 - (t : ℝ)) / ν < A - (t : ℝ)^2 := by linarith
  have hmargin : 0 < ν * ((A : ℝ) - (t : ℝ)^2) - (1 - (t : ℝ)) := by
    have := (div_lt_iff₀ hν₀).mp hx
    linarith
  have hνA := mul_pos hν₀ hA₀
  obtain ⟨η, hη₀, hη⟩ := exists_rat_btwn (lt_min zero_lt_one (div_pos hmargin hνA))
  have hη' := (lt_div_iff₀ hνA).mp (hη.trans_le (min_le_right _ _))
  refine ⟨⟨t, A, B, η, ht₀, ht₁, htA, hAB, hBt, hη₀, hη.trans_le (min_le_left _ _), ?_⟩⟩
  nlinarith

/-- The full sequence of roots of the integer part of a geometric progression. -/
theorem tendsto_floor_pow_root {C : ℝ} (hC : 1 < C) :
    Tendsto (fun m : ℕ => (dimensionK C m : ℝ) ^ ((m : ℝ)⁻¹)) atTop (𝓝 C) := by
  have hC₀ := zero_lt_one.trans hC
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 : Tendsto (fun m : ℕ => (2 : ℝ)^((m : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      ((Real.continuous_const_rpow (a := (2 : ℝ)) (by norm_num)).tendsto 0).comp hinv
  have hlow : Tendsto (fun m : ℕ => C / (2 : ℝ)^((m : ℝ)⁻¹)) atTop (𝓝 C) := by
    simpa only [Pi.div_def, div_one] using (tendsto_const_nhds (x := C)).div h2 (by norm_num)
  have hlarge := (tendsto_pow_atTop_atTop_of_one_lt hC).eventually (eventually_ge_atTop (2 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [hlarge, eventually_ge_atTop 1] with m hm hpos
    have hn : m ≠ 0 := by omega
    have hfloor : C ^ m < (dimensionK C m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhalf : C ^ m / 2 ≤ (dimensionK C m : ℝ) := by linarith
    calc
      C / (2 : ℝ)^((m : ℝ)⁻¹) = (C ^ m / 2) ^ ((m : ℝ)⁻¹) := by
        rw [Real.div_rpow (pow_nonneg hC₀.le _) (by norm_num), Real.pow_rpow_inv_natCast hC₀.le hn]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hhalf (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hn : m ≠ 0 := by omega
    calc
      (dimensionK C m : ℝ) ^ ((m : ℝ)⁻¹) ≤ (C ^ m) ^ ((m : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (dimensionK_le C hC₀.le m) (by positivity)
      _ = C := Real.pow_rpow_inv_natCast hC₀.le hn

def packing (θ C : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) / ((m : ℝ) + 2) * θ * (dimensionK C m : ℝ) ^ ((m : ℝ)⁻¹)

theorem tendsto_packing {θ C : ℝ} (hC : 1 < C) :
    Tendsto (packing θ C) atTop (𝓝 (θ * C)) := by
  unfold packing
  simpa only [one_mul] using
    ((tendsto_natCast_div_add_atTop (2 : ℝ)).mul_const θ).mul (tendsto_floor_pow_root hC)

def collision (θ A B C η : ℝ) (m : ℕ) : ℝ :=
  η^2 * (dimensionK C m : ℝ) * θ^m /
    (((m : ℝ) + 1) * dimensionV θ B C m * A^m)

def dimensionCost (θ B C F : ℝ) (m : ℕ) : ℝ :=
  ((4 * Real.log 2) * F * (m : ℝ) + 2 * Real.log 2) / dimensionV θ B C m +
    100 * (dimensionK C m : ℝ) / dimensionW B m

def weightCoefficient (ν : ℝ) (K : ℕ) : ℝ :=
  1 + Real.log 4 + Real.log (2 * (K : ℝ)) + ν + Real.log (200 * (K : ℝ))

def weightCost {m : ℕ} (ν : ℝ) (K : ℕ) (w : Fin m → ℝ) (wmin : ℝ) : ℝ :=
  (4 * Real.log 2) * (∑ i, 1 / w i) + weightCoefficient ν K / wmin

/-- All possible weights above this cutoff work, so successive interpolation
thresholds can also be met after the dimension is frozen. -/
theorem weight_cost_cutoff (m K : ℕ) (ν ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℝ, 0 < X ∧ ∀ (wmin : ℝ) (w : Fin m → ℝ),
      X ≤ wmin → (∀ i, wmin ≤ w i) → weightCost ν K w wmin < ε := by
  let Λ : ℝ := 4 * Real.log 2
  let R := weightCoefficient ν K
  have hΛ : 0 ≤ Λ := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨max 1 ((Λ * m + R) / ε + 1), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro wmin w hmin hw
  have hpos : 0 < wmin := zero_lt_one.trans_le ((le_max_left _ _).trans hmin)
  have hbound : Λ * m + R < ε * wmin := by
    have hdiv : (Λ * m + R) / ε < wmin := by linarith [(le_max_right _ _).trans hmin]
    have := (div_lt_iff₀ hε).mp hdiv
    linarith
  have hsum : (∑ i, 1 / w i) ≤ (m : ℝ) * (1 / wmin) := by
    calc
      (∑ i, 1 / w i) ≤ ∑ _i : Fin m, 1 / wmin :=
        Finset.sum_le_sum (fun i _ => one_div_le_one_div_of_le hpos (hw i))
      _ = _ := by simp
  change Λ * _ + R / wmin < ε
  calc
    _ ≤ Λ * ((m : ℝ) * (1 / wmin)) + R / wmin :=
      add_le_add_left (mul_le_mul_of_nonneg_left hsum hΛ) _
    _ = (Λ * m + R) / wmin := by ring
    _ < ε := (div_lt_iff₀ hpos).2 hbound

namespace Shape

variable {ν : ℝ}

def theta (p : Shape ν) : ℝ := (p.t : ℝ)^2
def C (p : Shape ν) : ℝ := 1 / (p.t : ℝ)
def mainExponent (p : Shape ν) : ℝ := ν * ((p.A : ℝ) * (1 - p.η) - p.theta)

theorem theta_pos (p : Shape ν) : 0 < p.theta := pow_pos p.t_pos _
theorem A_pos (p : Shape ν) : 0 < (p.A : ℝ) := p.theta_pos.trans p.t_sq_lt_A
theorem B_pos (p : Shape ν) : 0 < (p.B : ℝ) := p.A_pos.trans p.A_lt_B
theorem one_lt_C (p : Shape ν) : 1 < p.C :=
  (lt_div_iff₀ p.t_pos).2 (by simpa using p.t_lt_one)
theorem C_theta (p : Shape ν) : p.C * p.theta = p.t := by
  unfold C theta
  field_simp [ne_of_gt p.t_pos]
theorem CB_small (p : Shape ν) : p.C * p.B < 1 := by
  unfold C
  have h := (div_lt_iff₀ p.t_pos).2 (by simpa using p.B_lt_t : (p.B : ℝ) < 1 * p.t)
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h

theorem D_limit (p : Shape ν) : Tendsto (packing p.theta p.C) atTop (𝓝 (p.t : ℝ)) := by
  simpa only [mul_comm p.theta p.C, p.C_theta] using
    (tendsto_packing (θ := p.theta) p.one_lt_C)

theorem rational_weights (p : Shape ν) (m : ℕ) :
    ∃ w₀ v₀ : ℚ, (w₀ : ℝ) = dimensionW p.B m ∧
      (v₀ : ℝ) = dimensionV p.theta p.B p.C m ∧
      0 < (w₀ : ℝ) ∧ 0 < (v₀ : ℝ) := by
  let w₀ : ℚ := (p.B ^ m)⁻¹
  let v₀ : ℚ := 2 * (dimensionK p.C m : ℚ) * (p.t ^ 2) ^ m * w₀
  have hw : (w₀ : ℝ) = dimensionW p.B m := by simp [w₀, dimensionW]
  have hv : (v₀ : ℝ) = dimensionV p.theta p.B p.C m := by
    simp [v₀, Shape.theta, dimensionV, hw]
  exact ⟨w₀, v₀, hw, hv, hw.symm ▸ dimensionW_pos p.B p.B_pos m,
    hv.symm ▸ dimensionV_pos p.theta p.B p.C p.theta_pos p.B_pos p.one_lt_C.le m⟩

theorem initial_cutoff (p : Shape ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : ℝ, 0 < F ∧ 2 / p.theta < F ∧ ν / F < ε := by
  let F : ℝ := max (2 / p.theta) (ν / ε) + 1
  have hFθ : 2 / p.theta < F := by dsimp [F]; linarith [le_max_left (2 / p.theta) (ν / ε)]
  have hF₀ := (div_pos (by norm_num : (0 : ℝ) < 2) p.theta_pos).trans hFθ
  have hh : ν / ε < F := by dsimp [F]; linarith [le_max_right (2 / p.theta) (ν / ε)]
  refine ⟨F, hF₀, hFθ, (div_lt_iff₀ hF₀).2 ?_⟩
  linarith [(div_lt_iff₀ hε).mp hh]

/-- Before choosing any of the interpolation weights, one finite dimension
satisfies the packing, analytic-collision, and dimension-cost constraints. -/
theorem eventually_dimension (p : Shape ν) (F ε : ℝ) (hF : 0 < F) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧
      (p.t : ℝ) - ε < packing p.theta p.C m ∧
      dimensionCost p.theta p.B p.C F m < ε ∧
      2 < (Real.log 2 / 4) * collision p.theta p.A p.B p.C p.η m := by
  let Λ : ℝ := 4 * Real.log 2
  let c : ℝ := Real.log 2 / 4
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hC := p.one_lt_C
  have hC₀ := zero_lt_one.trans hC
  have hlarge : 1 < p.C * p.theta / p.B := by
    rw [p.C_theta]
    exact (lt_div_iff₀ p.B_pos).2 (by simpa using p.B_lt_t)
  have hBA : 1 < (p.B : ℝ) / p.A := (lt_div_iff₀ p.A_pos).2 (by simpa using p.A_lt_B)
  have herr := (tendsto_dimension_error_majorant p.theta p.B p.C (Λ * F) (2 * Real.log 2)
      p.B_pos hC₀ p.CB_small hlarge).eventually (gt_mem_nhds hε)
  have hcol := (tendsto_dimension_collision p.A p.B p.η hBA p.η_pos).eventually
    (eventually_gt_atTop (2 / c))
  have hfloor := (tendsto_pow_atTop_atTop_of_one_lt hC).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hpack := p.D_limit.eventually (lt_mem_nhds (show (p.t : ℝ) - ε < p.t by linarith))
  filter_upwards [eventually_ge_atTop 1, hpack, herr, hcol, hfloor]
    with m hm hp he hl hf
  refine ⟨hm, hp, ?_, ?_⟩
  · exact (dimension_error_le p.theta p.B p.C (Λ * F) (2 * Real.log 2)
      p.theta_pos p.B_pos hC₀.le (mul_nonneg hΛ hF.le) (by positivity) m hf).trans_lt he
  · change 2 < c * (_ / _)
    rw [dimension_collision_identity p.theta p.A p.B p.C p.η p.theta_pos
      p.A_pos p.B_pos hC.le m]
    have hh := (div_lt_iff₀ hc).mp hl
    linarith

end Shape

/-- Existence in equation (13), together with the two geometric volume
hypotheses (3). The compact expression for the cost expands to the five
summands in the report. The output weight cutoff is uniform over all
vectors in the selected dimension. -/
theorem parameterSelection (ν : ℝ) (hν : 1 < ν) :
    ∃ p : Shape ν, ∃ F : ℝ, 0 < F ∧ 2 / p.theta < F ∧
    ∃ m : ℕ, 1 ≤ m ∧
      (dimensionK p.C m : ℝ) * p.theta ^ m < 1 ∧
      (dimensionK p.C m : ℝ) * (dimensionW p.B m / dimensionV p.theta p.B p.C m) *
        p.theta ^ m = 1 / 2 ∧
    ∃ X : ℝ, 0 < X ∧ ∀ (wmin : ℝ) (w : Fin m → ℝ),
      X ≤ wmin → (∀ i, wmin ≤ w i) →
      1 - packing p.theta p.C m +
          (ν / F + dimensionCost p.theta p.B p.C F m +
            weightCost ν (dimensionK p.C m) w wmin) <
        min ((Real.log 2 / 4) * collision p.theta p.A p.B p.C p.η m) p.mainExponent := by
  obtain ⟨p⟩ := exists_shape ν hν
  let δ := p.mainExponent - (1 - (p.t : ℝ))
  have hδ : 0 < δ := sub_pos.mpr p.margin
  let σ := min (δ / 8) (1 / 8 : ℝ)
  have hσ : 0 < σ := lt_min (div_pos hδ (by norm_num)) (by norm_num)
  have hσδ : σ ≤ δ / 8 := min_le_left _ _
  have hσ₁ : σ ≤ (1 / 8 : ℝ) := min_le_right _ _
  obtain ⟨F, hF, hFθ, hinit⟩ := p.initial_cutoff σ hσ
  obtain ⟨m, hm, hD, hdim, hcol⟩ := (p.eventually_dimension F σ hF hσ).exists
  have hvol := dimension_volume_lt_one p.theta p.C p.theta_pos
    (zero_lt_one.trans p.one_lt_C).le (p.C_theta.trans_lt p.t_lt_one) m hm
  have hvol₂ := dimension_volume p.theta p.B p.C p.theta_pos p.B_pos p.one_lt_C.le m
  obtain ⟨X, hX, hw⟩ := weight_cost_cutoff m (dimensionK p.C m) ν σ hσ
  refine ⟨p, F, hF, hFθ, m, hm, hvol, hvol₂, X, hX, ?_⟩
  intro wmin w hwmin hwi
  have htail := hw wmin w hwmin hwi
  apply lt_min
  · linarith [p.t_pos]
  · dsimp [δ] at hσδ
    linarith

end

end FixedBase.Parameters
