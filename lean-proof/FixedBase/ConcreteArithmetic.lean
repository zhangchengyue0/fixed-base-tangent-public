import FixedBase.Arithmetic
import OAI.NumberTheory.PiExponent.Approximation.MatrixArithmetic
import Mathlib.Analysis.CStarAlgebra.Classes

/-! The composite-base arithmetic applied to the actual upstream selected
minor. The logarithmic scaling estimate uses the same row and column costs
as `OAI.PiExponent.MatrixArithmetic.selectedMinor_clearing_bound`. -/

open scoped BigOperators
open OAI.PiExponent
open FixedBase.Arithmetic

namespace FixedBase.ConcreteArithmetic

noncomputable def jetEntry {m : ℕ} (D : ℂ) (x : Fin m → ℂ)
    (y : Fin m → Polynomial ℂ) (s h : ℕ) (β γ : Fin m → ℕ) : ℂ :=
  (Polynomial.C D * (1 + Polynomial.X) ^ h * ∏ i,
    ((γ i).choose (β i) : Polynomial ℂ) *
    (Polynomial.C (x i) + y i) ^ (γ i - β i)).coeff s

theorem jetEntry_factor {m : ℕ} (D : ℂ) (x : Fin m → ℂ)
    (y : Fin m → Polynomial ℂ) (s h : ℕ) (β γ : Fin m → ℕ) :
    jetEntry D x y s h β γ = D * (∏ i, ((γ i).choose (β i) : ℂ)) *
    ((1 + Polynomial.X)^h * ∏ i, (Polynomial.C (x i) + y i) ^ (γ i - β i)).coeff s := by
  unfold jetEntry
  rw [Finset.prod_mul_distrib]
  have hc : (∏ i, ((γ i).choose (β i) : Polynomial ℂ)) =
      Polynomial.C (∏ i, ((γ i).choose (β i) : ℂ)) := by simp
  rw [hc, ← Polynomial.coeff_C_mul, map_mul]
  congr 1
  ac_rfl

/-- Move the denominators `q_i` into each polynomial before translating. -/
theorem scale_entry {m : ℕ} (D : ℂ) (q : Fin m → ℕ) (hq : ∀ i, q i ≠ 0)
    (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ) (j s h : ℕ) (β γ : Fin m → ℕ) :
    D * (∏ i, (q i : ℂ)^γ i) / (∏ i, (q i : ℂ)^β i) *
      InterpolationMatrix.entry r G j s β h γ =
    jetEntry D (fun i => (q i : ℂ) * ((j : ℂ) * r i))
      (fun i => Polynomial.C (q i : ℂ) * G i) s h β γ := by
  classical
  rw [jetEntry_factor, InterpolationMatrix.entry_eq_binomial_product]
  by_cases hle : ∀ i, β i ≤ γ i
  · have hq' : ∀ i, (q i : ℂ) ≠ 0 := fun i => by exact_mod_cast hq i
    have hr : (∏ i, (q i : ℂ)^γ i) / (∏ i, (q i : ℂ)^β i) =
        ∏ i, (q i : ℂ)^(γ i - β i) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [div_eq_mul_inv] using (pow_sub₀ (q i : ℂ) (hq' i) (hle i)).symm
    have hy (i : Fin m) : Polynomial.C ((q i : ℂ) * ((j : ℂ) * r i)) +
        Polynomial.C (q i : ℂ) * G i = Polynomial.C (q i : ℂ) * (Polynomial.C ((j : ℂ) * r i) + G i) :=
      by rw [map_mul, mul_add]
    simp_rw [hy]
    rw [← InterpolationMatrix.scalar_product_mul_coeff, mul_div_assoc, hr]
    ring
  · push Not at hle
    obtain ⟨i,hi⟩ := hle
    have hz : (∏ t, ((γ t).choose (β t) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
    simp [hz]

theorem expand_jetEntry {m : ℕ} (D : ℂ) (x : Fin m → ℂ)
    (y : Fin m → Polynomial ℂ) (s h : ℕ) (β γ B : Fin m → ℕ)
    (hg : ∀ i, γ i ≤ B i) :
    jetEntry D x y s h β γ = ∑ a : (i : Fin m) → Fin (B i + 1),
      ((∏ i, ((a i).val.choose (β i) : ℂ)) * ∏ i, x i ^ ((a i).val - β i)) *
        jetEntry D 0 y s h (fun i => (a i).val) γ := by
  classical
  simpa only [jetEntry, Polynomial.lcoeff_apply, Polynomial.algebraMap_eq,
    Pi.zero_apply, map_zero, zero_add, Finset.prod_mul_distrib] using
    translate_jet (Polynomial.lcoeff ℂ s) (Polynomial.C D * (1+Polynomial.X)^h) x y γ β B hg

/-- The residual row is integral at every transverse label including labels
outside the weighted polynomial support, where its entries vanish. -/
theorem residual_integral {m : ℕ} (T q B : Fin m → ℕ) (hq : ∀ i, q i ≠ 0)
    (s h : ℕ) (a γ : Fin m → ℕ) (hg : ∀ i, γ i ≤ B i) :
    jetEntry (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ B i) 0
      (fun i => Polynomial.C (q i : ℂ) * InterpolationMatrix.truncatedLog (T i)) s h a γ ∈
      GaussianInt.toComplex.range := by
  let D := ∏ i, (Nat.lcmUpto (T i) : ℂ) ^ B i
  have hu := InterpolationMatrix.entry_truncatedLog_cleared_gaussian T q B
    (fun _ => 0) hq 0 s h a γ hg
  rw [scale_entry D q hq] at hu
  simpa [D, Pi.zero_def] using hu

def powerNumerator {m : ℕ} (b : ℕ) (n : Fin m → ℕ) (i : Fin m) : ℤ :=
  2 * (b : ℤ) ^ n i

def centerMultiplier (j : ℕ) : GaussianInt := ⟨0, 4 * (j : ℤ)⟩

theorem cancel_center {m : ℕ} (b : ℕ) (n q : Fin m → ℕ)
    (hq : ∀ i, q i ≠ 0) (j : ℕ) (i : Fin m) :
    (q i : ℂ) * ((j : ℂ) * MatrixArithmetic.rationalCenters (powerNumerator b n) q i) =
      (centerMultiplier j : ℂ) * (b : ℂ) ^ n i := by
  have hn : (q i : ℂ) ≠ 0 := by exact_mod_cast hq i
  simp only [MatrixArithmetic.rationalCenters, powerNumerator, centerMultiplier,
    GaussianInt.toComplex_def', Int.cast_zero, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_pow, zero_add]
  field_simp [hn]
  ring

abbrev Box {m : ℕ} (B : Fin m → ℕ) := (i : Fin m) → Fin (B i + 1)

/-- Build common integral row vectors from the actual `InterpolationMatrix.entry`
and identify the integral row sum with the scaled entry at every column. -/
theorem concrete_row_sum {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ℕ) (n q T B : Fin m → ℕ) (hq : ∀ i, q i ≠ 0)
    (j s h : ι → ℕ) (β γ : ι → Fin m → ℕ) (hg : ∀ c i, γ c i ≤ B i) :
    ∃ U : ℕ × Box B → ι → GaussianInt,
    (∀ z c, (U z c : ℂ) = jetEntry (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ B i) 0
      (fun i => Polynomial.C (q i : ℂ) * InterpolationMatrix.truncatedLog (T i))
      z.1 (h c) (fun i => (z.2 i).val) (γ c)) ∧ ∀ r c,
    ((assembled (fun r (a : Box B) => (s r,a)) U
      (fun r a => integerCenterScalar b n (β r) (fun i => (a i).val) (centerMultiplier (j r)))
      r c : GaussianInt) : ℂ) =
      (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ B i) * (∏ i, (q i : ℂ) ^ γ c i) /
      (∏ i, (q i : ℂ) ^ β r i) * InterpolationMatrix.entry
      (MatrixArithmetic.rationalCenters (powerNumerator b n) q)
      (fun i => InterpolationMatrix.truncatedLog (T i)) (j r) (s r) (β r) (h c) (γ c) := by
  classical
  let D : ℂ := ∏ i, (Nat.lcmUpto (T i) : ℂ) ^ B i
  let y := fun i => Polynomial.C (q i : ℂ) * InterpolationMatrix.truncatedLog (T i)
  have hex (z : ℕ × Box B) (c : ι) : ∃ v : GaussianInt,
      (v : ℂ) = jetEntry D 0 y z.1 (h c) (fun i => (z.2 i).val) (γ c) :=
    residual_integral T q B hq _ _ _ _ (hg c)
  choose U hU using hex
  refine ⟨U, hU, ?_⟩
  intro r c
  rw [scale_entry D q hq]
  simp_rw [cancel_center b n q hq]
  rw [expand_jetEntry _ _ _ _ _ _ _ B (hg c)]
  simp only [assembled, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, hU]
  simp [integerCenterScalar, map_prod, D, y, Pi.zero_def]

/-- Select a nonzero summand of minimum total exponent. It has nonzero
scalars and nonzero entries somewhere in each of its residual rows. -/
theorem minimum_choice {R ι A L : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype A] (b : R) (s : ι → A → L) (U : L → ι → R) (c : ι → A → R)
    (e : ι → A → ℕ) (he : ∀ i a, b ^ e i a ∣ c i a)
    (hdet : (assembled s U c).det ≠ 0) :
    ∃ r : ι → A, Function.Injective (fun i => s i (r i)) ∧
      (∀ i, c i (r i) ≠ 0) ∧ (∀ i, ∃ j, U (s i (r i)) j ≠ 0) ∧
      b ^ (∑ i, e i (r i)) ∣ (assembled s U c).det := by
  classical
  let term := fun r : ι → A => (∏ i, c i (r i)) * (picked s U r).det
  let good := Finset.univ.filter fun a => term a ≠ 0
  have hex : good.Nonempty := by
    by_contra! hh
    apply hdet
    rw [determinant_row_expansion]
    apply Finset.sum_eq_zero
    intro r _
    by_contra hn
    have hmem : r ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    simp [hh] at hmem
  obtain ⟨r,hr,hmin⟩ := good.exists_min_image (fun r => ∑ i, e i (r i)) hex
  have hn : term r ≠ 0 := (Finset.mem_filter.mp hr).2
  have hrc : ∀ i, c i (r i) ≠ 0 := by
    intro i hi
    have hz : (∏ i, c i (r i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    exact hn (by simp [term, hz])
  have hrd : (picked s U r).det ≠ 0 := fun hz => hn (by simp [term, hz])
  refine ⟨r, ?_, hrc, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    exact hrd (det_zero_of_repeated_label s U r hne hij)
  · intro i
    by_contra! hz
    exact hrd (Matrix.det_eq_zero_of_row_eq_zero i hz)
  · exact pow_dvd_assembled_det s U c b e _ he (fun z _ nz =>
      hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, nz⟩))

theorem real_scale_log_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Z : Matrix ι ι GaussianInt) (v w : ι → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (ha : A.det ≠ 0)
    {b E : ℕ} (hb : 0 < b) (hd : (b : GaussianInt)^E ∣ Z.det)
    (hentry : ∀ i j, (Z i j : ℂ) = (v i : ℂ) * ((w j : ℂ) * A i j)) :
    (E : ℝ)*Real.log b - ∑ i, Real.log (v i) - ∑ j, Real.log (w j) ≤ Real.log ‖A.det‖ := by
  have hdet := gauss_scaled_det A Z _ _ hentry
  have hr : (∏ i, (v i : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hv i).ne')
  have hc : (∏ i, (w i : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hw i).ne')
  have hz : Z.det ≠ 0 := by
    intro h
    rw [h, GaussianInt.toComplex_zero] at hdet
    exact mul_ne_zero (mul_ne_zero hr hc) ha hdet.symm
  have h := gaussian_scaled_log_det_bound A Z _ _ hb hz hd hentry
  simp only [norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv _), abs_of_pos (hw _)] at h
  rwa [Real.log_prod (fun i _ => (hv i).ne'), Real.log_prod (fun i _ => (hw i).ne')] at h

/-- Equation (8) for the actual nonzero selected minor.  The labels are
produced by the proof, including their weighted support and distinctness. -/
theorem selectedMinor_power_certificate {m K : ℕ} {w0 v0 θ F H : ℝ}
    (b : ℕ) (n q : Fin m → ℕ) (hb : 0 < b) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H →
      InterpolationMatrix.Column w0 (MatrixArithmetic.logWeights q) H)
    (hdet : (MatrixArithmetic.selectedMinor K w0 v0 θ F H (powerNumerator b n) q selection).det ≠ 0) :
    ∃ a : InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H → Fin m → ℕ,
      Function.Injective (fun ρ => (ρ.2.1 0, a ρ)) ∧
      (∀ ρ i, ρ.2.1 i.succ ≤ a ρ i) ∧
      (∀ ρ, (∑ i, MatrixArithmetic.logWeights q i * (a ρ i : ℝ)) ≤ H) ∧
      -(Fintype.card (InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H) : ℝ) *
        Real.log (MatrixArithmetic.denominator q (MatrixArithmetic.truncationOrders q F v0) H) -
        MatrixArithmetic.columnCost q selection + MatrixArithmetic.rowCost K v0 θ q H +
        ((∑ ρ, ∑ i, n i * (a ρ i - ρ.2.1 i.succ) : ℕ) : ℝ) * Real.log b ≤
        Real.log ‖(MatrixArithmetic.selectedMinor K w0 v0 θ F H (powerNumerator b n) q selection).det‖ := by
  classical
  let I := InterpolationMatrix.Row K v0 θ (MatrixArithmetic.logWeights q) H
  let β := fun ρ : I => fun i : Fin m => ρ.2.1 i.succ
  let γ := fun ρ : I => fun i : Fin m => (selection ρ).1 i.succ
  let J := fun ρ : I => ρ.1.val
  let s := fun ρ : I => ρ.2.1 0
  let h := fun ρ : I => (selection ρ).1 0
  let T := MatrixArithmetic.truncationOrders q F v0
  let B := fun i => ⌊H / MatrixArithmetic.logWeights q i⌋₊
  let w := MatrixArithmetic.logWeights q
  let D := MatrixArithmetic.denominator q T H
  let A := MatrixArithmetic.selectedMinor K w0 v0 θ F H (powerNumerator b n) q selection
  have hw : ∀ i, 0 < w i := fun i => MatrixArithmetic.ceil_log_weight_pos (hq i)
  have hqp : ∀ i, 0 < q i := fun i => by have := hq i; omega
  have hg : ∀ c i, γ c i ≤ B i := fun c i =>
    MatrixArithmetic.column_coordinate_le_floor hw0 hw (selection c) i
  obtain ⟨U, hU, hZ⟩ := concrete_row_sum b n q T B (fun i => (hqp i).ne') J s h β γ hg
  let lab := fun (ρ : I) (a : Box B) => (s ρ,a)
  let c := fun (ρ : I) (a : Box B) => integerCenterScalar b n (β ρ) (fun i => (a i).val)
    (centerMultiplier (J ρ))
  let e := fun (ρ : I) (a : Box B) => ∑ i, n i * ((a i).val - β ρ i)
  let Z := assembled lab U c
  let v := fun ρ : I => D * MatrixArithmetic.rowScale q (β ρ)
  let l := fun ρ : I => MatrixArithmetic.columnScale q (γ ρ)
  have hv : ∀ ρ, 0 < v ρ := fun ρ => mul_pos (MatrixArithmetic.denominator_pos _ _ _)
    (MatrixArithmetic.rowScale_pos hqp _)
  have hl : ∀ ρ, 0 < l ρ := fun ρ => MatrixArithmetic.columnScale_pos hqp _
  have hentry : ∀ ρ σ, (Z ρ σ : ℂ) = (v ρ : ℂ) * ((l σ : ℂ) * A ρ σ) := by
    intro ρ σ
    rw [show (Z ρ σ : ℂ) = _ from hZ ρ σ]
    simp only [v, l, D, MatrixArithmetic.denominator, MatrixArithmetic.columnScale,
      MatrixArithmetic.rowScale, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_mul]
    change _ = ((∏ i, (Nat.lcmUpto (T i) : ℂ) ^ B i) * (∏ i, (q i : ℂ) ^ β ρ i)⁻¹) *
      ((∏ i, (q i : ℂ) ^ γ σ i) * InterpolationMatrix.entry
        (MatrixArithmetic.rationalCenters (powerNumerator b n) q)
        (fun i => InterpolationMatrix.truncatedLog (T i)) (J ρ) (s ρ) (β ρ) (h σ) (γ σ))
    ring
  have hzd : Z.det ≠ 0 := by
    intro hz
    have hi := gauss_scaled_det A Z _ _ hentry
    rw [hz, GaussianInt.toComplex_zero] at hi
    exact mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hv i).ne'))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hl i).ne'))) hdet hi.symm
  have he : ∀ ρ a, (b : GaussianInt)^e ρ a ∣ c ρ a := fun _ _ => pow_dvd_translation_scalar _ _ _ _ _
  obtain ⟨r, hinj, hrc, hus, hdiv⟩ := minimum_choice (b : GaussianInt) lab U c e he hzd
  let a := fun (ρ : I) (i : Fin m) => (r ρ i).val
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro ρ σ heq
    apply hinj
    change (s ρ, r ρ) = (s σ, r σ)
    apply Prod.ext
    · exact congrArg (fun z : ℕ × (Fin m → ℕ) => z.1) heq
    · funext i
      apply Fin.ext
      exact congrArg (fun z : ℕ × (Fin m → ℕ) => z.2 i) heq
  · intro ρ i
    by_contra! hlo
    change (r ρ i).val < β ρ i at hlo
    apply hrc ρ
    unfold c integerCenterScalar
    have hz : (∏ t, ((r ρ t).val.choose (β ρ t) : GaussianInt)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hlo])
    rw [hz, zero_mul]
  · intro ρ
    obtain ⟨σ,hσ⟩ := hus ρ
    have hle : ∀ i, a ρ i ≤ γ σ i := by
      intro i
      by_contra! hi
      apply hσ
      apply GaussianInt.toComplex_eq_zero.mp
      rw [hU, jetEntry_factor]
      have hz : (∏ t, ((γ σ t).choose (a ρ t) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
      change _ * (∏ t, ((γ σ t).choose (a ρ t) : ℂ)) * _ = 0
      simp [hz]
    have hcol := InterpolationMatrix.column_weight_le hw0 hw (selection σ)
    have hmono : (∑ i, w i * (a ρ i : ℝ)) ≤ ∑ i, w i * (γ σ i : ℝ) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hle i) (hw i).le)
    have hh : 0 ≤ w0 * ((selection σ).1 0 : ℝ) := mul_nonneg hw0.le (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ i, w i * (γ σ i : ℝ) := hmono
      _ ≤ _ := by dsimp [γ] at *; linarith
  · have hh := real_scale_log_bound A Z v l hv hl hdet hb hdiv hentry
    have hD := MatrixArithmetic.denominator_pos q T H
    have hlogv (ρ : I) : Real.log (v ρ) = Real.log D + -(∑ i, (β ρ i : ℝ) * Real.log (q i)) := by
      change Real.log (D * MatrixArithmetic.rowScale q (β ρ)) = _
      rw [Real.log_mul (show D ≠ 0 from hD.ne') (MatrixArithmetic.rowScale_pos hqp _).ne',
        MatrixArithmetic.log_rowScale hqp]
    simp only [hlogv, l, MatrixArithmetic.log_columnScale hqp,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hh
    change -(Fintype.card I : ℝ)*Real.log D - (∑ ρ, ∑ i, (γ ρ i : ℝ)*Real.log (q i)) +
      (∑ ρ, ∑ i, (β ρ i : ℝ)*Real.log (q i)) + ((∑ ρ, e ρ (r ρ) : ℕ) : ℝ)*Real.log b ≤ _
    change _ ≤ Real.log ‖A.det‖
    linarith only [hh]

#print axioms selectedMinor_power_certificate

end FixedBase.ConcreteArithmetic
