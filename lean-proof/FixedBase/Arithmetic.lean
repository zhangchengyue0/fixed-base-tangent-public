import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Finite determinant arithmetic for the power-numerator argument.  A label
can be the pair `(s,a)`.  The available choices may depend on the original
row, so inequalities such as `a ≥ β` can be included in their type. -/

open scoped BigOperators

namespace FixedBase.Arithmetic

section RowExpansion

variable {R ι L : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, Fintype (T i)]

/-- Matrix of sums of scalar multiples of the labelled row vectors. -/
noncomputable def assembled (label : (i : ι) → T i → L)
    (u : L → ι → R) (c : (i : ι) → T i → R) : Matrix ι ι R :=
  Matrix.of fun i => ∑ a, c i a • u (label i a)

/-- Residual matrix after choosing one term from each row. -/
def picked (label : (i : ι) → T i → L) (u : L → ι → R)
    (r : (i : ι) → T i) : Matrix ι ι R :=
  Matrix.of fun i => u (label i (r i))

theorem determinant_row_expansion (label : (i : ι) → T i → L)
    (u : L → ι → R) (c : (i : ι) → T i → R) :
    (assembled label u c).det =
      ∑ r : (i : ι) → T i, (∏ i, c i (r i)) * (picked label u r).det := by
  classical
  change Matrix.detRowAlternating.toMultilinearMap
    (fun i => ∑ a, c i a • u (label i a)) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact Matrix.detRowAlternating.toMultilinearMap.map_smul_univ
    (fun i => c i (r i)) (fun i => u (label i (r i)))

omit [∀ i, Fintype (T i)] in
theorem det_zero_of_repeated_label (label : (i : ι) → T i → L)
    (u : L → ι → R) (r : (i : ι) → T i)
    {i j : ι} (hij : i ≠ j) (hsame : label i (r i) = label j (r j)) :
    (picked label u r).det = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  exact congrArg u hsame

/-- Only injective, nonvanishing choices need satisfy the lower bound on the
sum of exponents.  No coprimality or domain assumption is made. -/
theorem pow_dvd_assembled_det (label : (i : ι) → T i → L)
    (u : L → ι → R) (c : (i : ι) → T i → R)
    (b : R) (e : (i : ι) → T i → ℕ) (E : ℕ)
    (hrow : ∀ i a, b ^ e i a ∣ c i a)
    (hcost : ∀ r : (i : ι) → T i, Function.Injective (fun i => label i (r i)) →
      (∏ i, c i (r i)) * (picked label u r).det ≠ 0 → E ≤ ∑ i, e i (r i)) :
    b ^ E ∣ (assembled label u c).det := by
  classical
  rw [determinant_row_expansion]
  apply Finset.dvd_sum
  intro r _
  by_cases hterm : (∏ i, c i (r i)) * (picked label u r).det = 0
  · rw [hterm]
    exact dvd_zero _
  have hinj : Function.Injective (fun i => label i (r i)) := by
    intro i j heq
    by_contra hij
    exact hterm (by rw [det_zero_of_repeated_label label u r hij heq, mul_zero])
  have hprod : (∏ i, b ^ e i (r i)) ∣ ∏ i, c i (r i) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => hrow i (r i))
  rw [Finset.prod_pow_eq_pow_sum] at hprod
  exact dvd_mul_of_dvd_left ((pow_dvd_pow b (hcost r hinj hterm)).trans hprod) _

end RowExpansion

/-- The binomial coefficient identity needed to translate a monomial.  The
upper cutoff is independent of the particular column degree `g`. -/
theorem translate_one {R : Type*} [CommRing R] (x y : R)
    (g β B : ℕ) (hg : g ≤ B) :
    (g.choose β : R) * (x + y) ^ (g - β) = ∑ a : Fin (B + 1),
      ((a.val.choose β : R) * x ^ (a.val - β)) *
        ((g.choose a.val : R) * y ^ (g - a.val)) := by
  let f := fun a : ℕ => ((a.choose β : R) * x ^ (a - β)) *
    ((g.choose a : R) * y ^ (g - a))
  change _ = ∑ a : Fin (B + 1), f a.val
  rw [Fin.sum_univ_eq_sum_range]
  have hcut : ∑ a ∈ Finset.range (g + 1), f a = ∑ a ∈ Finset.range (B + 1), f a := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro a _ ha
    have hga : g < a := by simpa using ha
    simp [f, Nat.choose_eq_zero_of_lt hga]
  rw [← hcut]
  have hlo : ∀ a < β, f a = 0 := by
    intro a ha
    simp [f, Nat.choose_eq_zero_of_lt ha]
  by_cases hβ : β ≤ g
  · have h0 : ∑ a ∈ Finset.range β, f a = 0 :=
      Finset.sum_eq_zero fun a ha => hlo a (Finset.mem_range.mp ha)
    rw [show g + 1 = β + (g - β + 1) by omega, Finset.sum_range_add, h0, zero_add,
      add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hc : (g.choose (β + a) : R) * ((β + a).choose β : R) =
        (g.choose β : R) * ((g - β).choose a : R) := by
      have hn : g.choose (β + a) * (β + a).choose β = g.choose β * (g-β).choose a :=
        by simpa using (Nat.choose_mul (n := g) (k := β+a) (s := β) (by omega))
      simpa only [Nat.cast_mul] using congrArg (fun k : ℕ => (k : R)) hn
    dsimp only [f]
    rw [show β + a - β = a by omega, show g - (β + a) = g - β - a by omega]
    linear_combination -(x ^ a * y ^ (g - β - a)) * hc
  · rw [Nat.choose_eq_zero_of_lt (by omega : g < β), Nat.cast_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    have := Finset.mem_range.mp ha
    exact hlo a (by omega)

/-- The full multivariate algebraic translation, with uniform rectangular
cutoffs, valid over polynomial rings as well as over the Gaussian integers. -/
theorem translate_monomial {R d : Type*} [CommRing R] [Fintype d] [DecidableEq d]
    (x y : d → R) (g β B : d → ℕ) (hg : ∀ i, g i ≤ B i) :
    (∏ i, ((g i).choose (β i) : R) * (x i + y i) ^ (g i - β i)) =
      ∑ a : (i : d) → Fin (B i + 1),
        (∏ i, ((a i).val.choose (β i) : R) * x i ^ ((a i).val - β i)) *
        (∏ i, ((g i).choose (a i).val : R) * y i ^ (g i - (a i).val)) := by
  classical
  calc
    _ = ∏ i, ∑ a : Fin (B i + 1),
        ((a.val.choose (β i) : R) * x i ^ (a.val - β i)) *
        (((g i).choose a.val : R) * y i ^ (g i - a.val)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact translate_one _ _ _ _ _ (hg i)
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_mul_distrib]

/-- Apply any coefficient extractor to the polynomial identity. Taking `S`
to be a polynomial ring, `jet` extraction of coefficient `s`, and `pref`
the multiplier `D_H*(1+t)^h` gives the entry identity in (6). -/
theorem translate_jet {R S d : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype d] [DecidableEq d] (jet : S →ₗ[R] R) (pref : S) (x : d → R) (y : d → S)
    (g β B : d → ℕ) (hg : ∀ i, g i ≤ B i) :
    jet (pref * ∏ i, ((g i).choose (β i) : S) *
      (algebraMap R S (x i) + y i) ^ (g i - β i)) =
      ∑ a : (i : d) → Fin (B i + 1),
        (∏ i, ((a i).val.choose (β i) : R) * x i ^ ((a i).val - β i)) *
        jet (pref * ∏ i, ((g i).choose (a i).val : S) * y i ^ (g i - (a i).val)) := by
  classical
  rw [translate_monomial (fun i => algebraMap R S (x i)) y g β B hg, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  let c : R := ∏ i, ((a i).val.choose (β i) : R) * x i ^ ((a i).val - β i)
  let v : S := ∏ i, ((g i).choose (a i).val : S) * y i ^ (g i - (a i).val)
  have hc : (∏ i, ((a i).val.choose (β i) : S) *
      (algebraMap R S (x i)) ^ ((a i).val - β i)) = algebraMap R S c := by
    simp [c, map_prod]
  rw [hc]
  change jet (pref * (algebraMap R S c * v)) = c * jet (pref * v)
  calc
    _ = jet (c • (pref * v)) := by rw [Algebra.smul_def]; congr 1; ring
    _ = _ := jet.map_smul _ _

/-- The explicit integer power dividing a row coefficient in (6), with all
remaining binomials, powers of `2*i*j`, and other factors allowed in `k,z`. -/
theorem pow_dvd_translation_scalar {R d : Type*} [CommRing R] [Fintype d]
    (b k : R) (z : d → R) (n t : d → ℕ) :
    b ^ (∑ i, n i * t i) ∣ k * ∏ i, (z i * b ^ n i) ^ t i := by
  classical
  use k * ∏ i, z i ^ t i
  simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- Explicit integral numerator after clearing all powers of the individual
denominators. This applies to `R = GaussianInt[X]`, `S = ℂ[X]`. -/
theorem clear_product {R S d : Type*} [CommSemiring R] [CommSemiring S]
    [Fintype d] (f : R →+* S) (l p : d → R) (y : d → S) (B t : d → ℕ)
    (hclear : ∀ i, f (p i) = f (l i) * y i) (ht : ∀ i, t i ≤ B i) :
    f (∏ i, l i ^ (B i - t i) * p i ^ t i) =
      f (∏ i, l i ^ B i) * ∏ i, y i ^ t i := by
  classical
  simp only [map_prod, map_mul, map_pow, hclear, mul_pow]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (ht i)]

/-- Taylor polynomial of `log(1+t)` containing terms of degree `< T`. -/
noncomputable def logTrunc (T : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (T - 1), Polynomial.monomial (j + 1)
    (((-1 : ℂ) ^ (j + 2)) / (↑(j + 1 : ℕ) : ℂ))

/-- The precise common denominator, with the empty lcm equal to one. -/
def logDen (T : ℕ) : ℕ := (Finset.range (T - 1)).lcm (fun j => j + 1)

/-- After multiplying by the actual lcm, the logarithmic Taylor polynomial
comes from a polynomial over the Gaussian integers. -/
theorem clear_logTrunc (T : ℕ) :
    ∃ p : Polynomial GaussianInt, p.map GaussianInt.toComplex =
      Polynomial.C (logDen T : ℂ) * logTrunc T := by
  classical
  let l := logDen T
  refine ⟨∑ j ∈ Finset.range (T - 1), Polynomial.monomial (j+1)
    (((-1 : GaussianInt) ^ (j+2)) * ((l / (j+1) : ℕ) : GaussianInt)), ?_⟩
  rw [Polynomial.map_sum, logTrunc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hdiv : j+1 ∣ l := Finset.dvd_lcm hj
  have hn : l / (j+1) * (j+1) = l := Nat.div_mul_cancel hdiv
  have hj' : (↑(j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hc : ((l / (j+1) : ℕ) : ℂ) = (l : ℂ) / (↑(j+1 : ℕ) : ℂ) := by
    apply (eq_div_iff hj').2
    exact_mod_cast hn
  rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
  congr 1
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, hc]
  change (-1 : ℂ)^(j+2) * ((l : ℂ) / ↑(j+1 : ℕ)) = l * ((-1 : ℂ)^(j+2) / ↑(j+1 : ℕ))
  ring

/-- The scalar in (6), for a row with centre multiplier `k` (in the
application `4*i*j`) and multi-index `β`. -/
noncomputable def integerCenterScalar {d : Type*} [Fintype d] (b : ℕ)
    (n β a : d → ℕ) (k : GaussianInt) : GaussianInt :=
  (∏ i, ((a i).choose (β i) : GaussianInt)) *
    ∏ i, (k * (b : GaussianInt) ^ n i) ^ (a i - β i)

/-- Composite-base determinant divisor for all choices of `(s,a)`. The only
size input is a lower bound on the total cost of distinct admissible labels;
forbidden indices `a < β` are eliminated by their actual binomial factors. -/
theorem integer_center_det_dvd {ι d S A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype A] (b : ℕ) (n : d → ℕ) (β : ι → d → ℕ)
    (a : A → d → ℕ) (k : ι → GaussianInt) (s : ι → S)
    (U : S × A → ι → GaussianInt) (E : ℕ)
    (hcost : ∀ r : ι → A, Function.Injective (fun i => (s i, r i)) →
      (∀ i j, β i j ≤ a (r i) j) → E ≤ ∑ i, ∑ j, n j * (a (r i) j - β i j)) :
    (b : GaussianInt) ^ E ∣
      (assembled (fun i z => (s i,z)) U
        (fun i z => integerCenterScalar b n (β i) (a z) (k i))).det := by
  classical
  apply pow_dvd_assembled_det _ _ _ _ (fun i z => ∑ j, n j * (a z j - β i j))
  · intro i z
    exact pow_dvd_translation_scalar _ _ _ _ _
  · intro r hinj hterm
    apply hcost r hinj
    intro i j
    by_contra! hj
    have hrow : integerCenterScalar b n (β i) (a (r i)) (k i) = 0 := by
      unfold integerCenterScalar
      have hz : (∏ t, ((a (r i) t).choose (β i t) : GaussianInt)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Nat.choose_eq_zero_of_lt hj])
      rw [hz, zero_mul]
    exact hterm (by rw [Finset.prod_eq_zero (Finset.mem_univ i) hrow, zero_mul])

theorem one_le_norm_gaussian {z : GaussianInt} (hz : z ≠ 0) :
    1 ≤ ‖(z : ℂ)‖ := by
  have hp := GaussianInt.norm_pos.2 hz
  have h : (1 : ℤ) ≤ z.norm := by omega
  have hr : (1 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast h
  rw [GaussianInt.intCast_real_norm] at hr
  exact Complex.one_le_normSq_iff.mp hr

theorem power_le_norm_gaussian_of_dvd {b E : ℕ} {z : GaussianInt}
    (hz : z ≠ 0) (hd : (b : GaussianInt) ^ E ∣ z) :
    (b : ℝ) ^ E ≤ ‖(z : ℂ)‖ := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by
    intro h
    apply hz
    simp [hk, h]
  have hcast : (z : ℂ) = (b : ℂ) ^ E * (k : ℂ) := by
    rw [hk, map_mul, map_pow, map_natCast]
  rw [hcast, norm_mul, norm_pow]
  simpa using mul_le_mul_of_nonneg_left (one_le_norm_gaussian hk0)
    (show 0 ≤ (b : ℝ) ^ E by positivity)

/-- Change of determinant under the exact row and column scalings used in (8). -/
theorem gauss_scaled_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Z : Matrix ι ι GaussianInt) (v w : ι → ℂ)
    (hentry : ∀ i j, (Z i j : ℂ) = v i * (w j * A i j)) :
    (Z.det : ℂ) = (∏ i, v i) * (∏ j, w j) * A.det := by
  let B : Matrix ι ι ℂ := Matrix.of fun i j => w j * A i j
  have h : GaussianInt.toComplex.mapMatrix Z = Matrix.of (fun i j => v i * B i j) := by
    ext i j
    exact hentry i j
  change GaussianInt.toComplex Z.det = _
  rw [RingHom.map_det, h, Matrix.det_mul_column]
  dsimp only [B]
  rw [Matrix.det_mul_row, mul_assoc]

/-- Archimedean consequence including both scaling factors. -/
theorem gaussian_scaled_det_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Z : Matrix ι ι GaussianInt) (v w : ι → ℂ)
    {b E : ℕ} (hz : Z.det ≠ 0) (hd : (b : GaussianInt) ^ E ∣ Z.det)
    (hentry : ∀ i j, (Z i j : ℂ) = v i * (w j * A i j)) :
    (b : ℝ) ^ E ≤ ‖∏ i, v i‖ * ‖∏ j, w j‖ * ‖A.det‖ := by
  have h := power_le_norm_gaussian_of_dvd hz hd
  rw [gauss_scaled_det A Z v w hentry, norm_mul, norm_mul] at h
  exact h

/-- The logarithmic form of the scaling estimate. Positivity of all three
norms follows from the nonzero cleared determinant and the positive base. -/
theorem gaussian_scaled_log_det_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Z : Matrix ι ι GaussianInt) (v w : ι → ℂ)
    {b E : ℕ} (hb : 0 < b) (hz : Z.det ≠ 0) (hd : (b : GaussianInt) ^ E ∣ Z.det)
    (hentry : ∀ i j, (Z i j : ℂ) = v i * (w j * A i j)) :
    (E : ℝ) * Real.log b - Real.log ‖∏ i, v i‖ - Real.log ‖∏ i, w i‖ ≤
      Real.log ‖A.det‖ := by
  have h := gaussian_scaled_det_bound A Z v w hz hd hentry
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hpos := lt_of_lt_of_le (pow_pos hb' E) h
  have hne := ne_of_gt hpos
  have hvw := left_ne_zero_of_mul hne
  have hv := left_ne_zero_of_mul hvw
  have hw := right_ne_zero_of_mul hvw
  have ha := right_ne_zero_of_mul hne
  have hlog := Real.log_le_log (pow_pos hb' E) h
  rw [Real.log_pow, Real.log_mul hvw ha, Real.log_mul hv hw] at hlog
  linarith

end FixedBase.Arithmetic

#print axioms FixedBase.Arithmetic.determinant_row_expansion
#print axioms FixedBase.Arithmetic.det_zero_of_repeated_label
#print axioms FixedBase.Arithmetic.pow_dvd_assembled_det
#print axioms FixedBase.Arithmetic.translate_monomial
#print axioms FixedBase.Arithmetic.translate_jet
#print axioms FixedBase.Arithmetic.pow_dvd_translation_scalar
#print axioms FixedBase.Arithmetic.clear_product
#print axioms FixedBase.Arithmetic.clear_logTrunc
#print axioms FixedBase.Arithmetic.integer_center_det_dvd
#print axioms FixedBase.Arithmetic.gaussian_scaled_det_bound
#print axioms FixedBase.Arithmetic.gaussian_scaled_log_det_bound
