import FixedBase.Parameters
import FixedBase.Reduction

/-! Choosing the actual unreduced fractions after the interpolation thresholds. -/

namespace FixedBase.Selection

open Filter FixedBase.Parameters OAI.PiExponent
open scoped Topology
noncomputable section

structure BadFraction (b : ℕ) (ν : ℝ) where
  n : ℕ
  q : ℕ
  two_le_q : 2 ≤ q
  q_lt_power : (q : ℝ) < (b : ℝ)^n
  approx : |Real.pi - 2 * (b : ℝ)^n / (q : ℝ)| ≤ (q : ℝ)^(-ν)

def BadFraction.weight {b : ℕ} {ν : ℝ} (f : BadFraction b ν) : ℕ :=
  ⌈Real.log (f.q : ℝ)⌉₊

theorem BadFraction.weight_lt_log_power_add_one {b : ℕ} {ν : ℝ}
    (hb : 2 ≤ b) (f : BadFraction b ν) :
    (f.weight : ℝ) < (f.n : ℝ) * Real.log b + 1 := by
  have hq : (1 : ℝ) ≤ f.q := by exact_mod_cast (show 1 ≤ f.q from (by omega : 1 ≤ 2).trans f.two_le_q)
  have hp := f.q_lt_power
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlog := (Real.log_lt_log_iff (zero_lt_one.trans_le hq) (pow_pos hb₀ _)).2 hp
  rw [Real.log_pow] at hlog
  exact (Nat.ceil_lt_add_one (Real.log_nonneg hq)).trans (by linarith)

def Supply (b : ℕ) (ν : ℝ) : Prop :=
  ∀ W : ℝ, ∀ N : ℕ, ∃ f : BadFraction b ν, W < (f.weight : ℝ) ∧ N ≤ f.n

theorem supply_of_not_bound {b : ℕ} (hb : 2 ≤ b) (h : ¬ PowerNumeratorBound b) :
    ∃ ν : ℝ, 1 < ν ∧ Supply b ν := by
  unfold PowerNumeratorBound at h
  obtain ⟨ν, hn⟩ := not_forall.mp h
  by_cases hν : 1 < ν
  · have hf : ∃ᶠ n : ℕ in atTop, ∃ q : ℤ, 0 < q ∧
        |Real.pi - 2 * (b : ℝ)^n / (q : ℝ)| ≤ (q : ℝ)^(-ν) := by
      intro hnone
      apply hn
      intro _
      filter_upwards [hnone] with n hnone q hq
      exact lt_of_not_ge fun he => hnone ⟨q, hq, he⟩
    refine ⟨ν, hν, ?_⟩
    intro W N
    let S := max (2 : ℝ) (Real.exp W)
    have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
    have hgrowth := (tendsto_pow_atTop_atTop_of_one_lt hb').eventually_gt_atTop
      ((Real.pi + 1) * S / 2)
    obtain ⟨n, ⟨⟨q, hq, he⟩, hg, hnN⟩⟩ :=
      (hf.and_eventually (hgrowth.and (eventually_ge_atTop N))).exists
    have hq₁ : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
    have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans_le hq₁
    have he₁ := he.trans (Real.rpow_le_one_of_one_le_of_nonpos hq₁ (by linarith : -ν ≤ 0))
    have hπ := Real.pi_gt_three
    have he' := abs_le.mp he₁
    have hlt : (q : ℝ) < (b : ℝ)^n := by
      have hfrac : 2 < 2 * (b : ℝ)^n / (q : ℝ) := by linarith [he'.2]
      linarith [(lt_div_iff₀ hq₀).mp hfrac]
    have hub : 2 * (b : ℝ)^n ≤ (Real.pi + 1) * (q : ℝ) :=
      (div_le_iff₀ hq₀).mp (by linarith [he'.1])
    have hSq : S < (q : ℝ) := by
      by_contra! hh
      have hh' := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ Real.pi + 1)
      linarith
    have hq₂ : (2 : ℝ) ≤ (q : ℝ) := ((le_max_left _ _).trans hSq.le)
    have hlog := (Real.lt_log_iff_exp_lt hq₀).2 ((le_max_right _ _).trans_lt hSq)
    have hcast : (q.toNat : ℝ) = (q : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hq.le
    let f : BadFraction b ν := {
      n := n, q := q.toNat
      two_le_q := by exact_mod_cast (show (2 : ℝ) ≤ (q.toNat : ℝ) by rwa [hcast])
      q_lt_power := by rwa [hcast]
      approx := by rwa [hcast] }
    refine ⟨f, ?_, hnN⟩
    exact (hlog.trans_le (Nat.le_ceil _)) |> (by simpa [f, BadFraction.weight, hcast] using ·)
  · exact (hn fun hv => (hν hv).elim).elim

abbrev Thresholds (m : ℕ) := (i : Fin m) → (Fin i.val → ℚ) → ℚ

def previousPoint {m : ℕ} (i : Fin m) (j : Fin i.val) : Fin m :=
  ⟨j.val, j.isLt.trans i.isLt⟩

def previousWeights {m b : ℕ} {ν : ℝ} (f : Fin m → BadFraction b ν) (i : Fin m) :
    Fin i.val → ℚ := fun j => ((f (previousPoint i j)).weight : ℚ)

theorem choose_successively {b m : ℕ} {ν : ℝ} (hs : Supply b ν)
    (T : Thresholds m) (X : ℝ) :
    ∃ f : Fin m → BadFraction b ν,
      StrictMono (fun i => (f i).n) ∧
      (∀ i, X < ((f i).weight : ℝ)) ∧
      ∀ i, T i (previousWeights f i) < ((f i).weight : ℚ) := by
  classical
  let prev (i : Fin m) (j : Fin i.val) : previousPoint i j < i := j.isLt
  let W (i : Fin m) (g : (j : Fin m) → j < i → BadFraction b ν) : ℝ :=
    max X (T i (fun j => ((g (previousPoint i j) (prev i j)).weight : ℚ)) : ℝ)
  let N (i : Fin m) (g : (j : Fin m) → j < i → BadFraction b ν) : ℕ :=
    (Finset.univ.sup fun j : Fin i.val => (g (previousPoint i j) (prev i j)).n) + 1
  let step (i : Fin m) (g : (j : Fin m) → j < i → BadFraction b ν) :=
    (hs (W i g) (N i g)).choose
  let f : Fin m → BadFraction b ν := wellFounded_lt.fix step
  have heq (i : Fin m) : f i = step i (fun j _ => f j) :=
    wellFounded_lt.fix_eq _ _
  have hspec (i : Fin m) :
      W i (fun j _ => f j) < ((f i).weight : ℝ) ∧
      N i (fun j _ => f j) ≤ (f i).n := by
    have hh := (hs (W i (fun j _ => f j)) (N i (fun j _ => f j))).choose_spec
    change _ < ((step i (fun j _ => f j)).weight : ℝ) ∧ _ ≤ (step i (fun j _ => f j)).n at hh
    rwa [← heq i] at hh
  refine ⟨f, ?_, fun i => (le_max_left _ _).trans_lt (hspec i).1, ?_⟩
  · intro i j hij
    have bound := Finset.le_sup (s := (Finset.univ : Finset (Fin j.val)))
      (f := fun k => (f (previousPoint j k)).n) (Finset.mem_univ ⟨i.val, hij⟩)
    change (f i).n ≤ _ at bound
    exact (Nat.lt_succ_of_le bound).trans_le (hspec j).2
  · intro i
    have hh : (T i (previousWeights f i) : ℝ) < ((f i).weight : ℝ) :=
      (le_max_right _ _).trans_lt (hspec i).1
    exact_mod_cast hh

def eqThirteen {b m : ℕ} {ν : ℝ} (p : Shape ν) (F : ℝ)
    (f : Fin m → BadFraction b ν) (wmin : ℝ) : Prop :=
  1 - packing p.theta p.C m + (ν / F + dimensionCost p.theta p.B p.C F m +
    weightCost ν (dimensionK p.C m) (fun i => ((f i).weight : ℝ)) wmin) <
  min ((Real.log 2 / 4) * collision p.theta p.A p.B p.C p.η m) p.mainExponent

theorem badData_of_not_bound {b : ℕ} (hb : 2 ≤ b) (h : ¬ PowerNumeratorBound b) :
    ∃ ν : ℝ, 1 < ν ∧ ∃ p : Shape ν, ∃ F : ℝ, 0 < F ∧ 2 / p.theta < F ∧
    ∃ m : ℕ, 1 ≤ m ∧
      (dimensionK p.C m : ℝ) * p.theta ^ m < 1 ∧
      (dimensionK p.C m : ℝ) * (dimensionW p.B m / dimensionV p.theta p.B p.C m) *
        p.theta ^ m = 1 / 2 ∧
    ∀ T : Thresholds m, ∃ f : Fin m → BadFraction b ν, ∃ k : Fin m,
      StrictMono (fun i => (f i).n) ∧
      (∀ i, T i (previousWeights f i) < ((f i).weight : ℚ)) ∧
      (∀ i, (f k).weight ≤ (f i).weight) ∧
      0 < ((f k).weight : ℝ) ∧ eqThirteen p F f ((f k).weight : ℝ) := by
  classical
  obtain ⟨ν, hν, hs⟩ := supply_of_not_bound hb h
  obtain ⟨p, F, hF, hFθ, m, hm, hv₁, hv₂, X, hX, hcost⟩ := parameterSelection ν hν
  refine ⟨ν, hν, p, F, hF, hFθ, m, hm, hv₁, hv₂, ?_⟩
  intro T
  obtain ⟨f, hf, hw, hT⟩ := choose_successively hs T X
  have hnon : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_min_image (fun i => (f i).weight) hnon
  have hmin (i : Fin m) : (f k).weight ≤ (f i).weight := hk i (Finset.mem_univ _)
  refine ⟨f, k, hf, hT, hmin, hX.trans (hw k), ?_⟩
  exact hcost _ _ (hw k).le (fun i => by exact_mod_cast hmin i)

end
end FixedBase.Selection
