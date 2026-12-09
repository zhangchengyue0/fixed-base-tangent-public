import FixedBase.Packing

/-! The finite layer estimate (9), including the exact half-box offset.
Refining the grid converts the box integral into a limit of lattice counts. -/

namespace FixedBase.BoxPacking

open Filter Topology OAI.PiExponent FixedBase.Packing
open scoped BigOperators
noncomputable section

private abbrev Digits (m k : ℕ) := Fin m → Fin k

private def refinePoint {m k : ℕ} (a : Fin m → ℕ) (d : Digits m k) :
    Fin m → ℕ := fun i => k * a i + (d i).val

private theorem refine_injective {I : Type*} {m k : ℕ} (hk : 0 < k)
    (a : I → Fin m → ℕ) (ha : Function.Injective a) :
    Function.Injective (fun p : I × Digits m k => refinePoint (a p.1) p.2) := by
  rintro ⟨x,d⟩ ⟨y,e⟩ h
  apply Prod.ext
  · apply ha
    funext i
    have hh := congrArg (fun n : ℕ => n / k) (congrFun h i)
    simpa [refinePoint,Nat.mul_add_div hk, Nat.div_eq_of_lt (d i).isLt,
      Nat.div_eq_of_lt (e i).isLt] using hh
  · funext i
    apply Fin.ext
    have hh := congrArg (fun n : ℕ => n % k) (congrFun h i)
    simpa [refinePoint, Nat.mod_eq_of_lt (d i).isLt, Nat.mod_eq_of_lt (e i).isLt] using hh

/-- Reflection pairs opposite points of the residue box. -/
private theorem digit_sum (m k : ℕ) (w : Fin m → ℝ) :
    (∑ d : Digits m k, cost w (fun i => (d i).val)) =
    (k:ℝ)^m*((k:ℝ)-1)/2 * ∑ i, w i := by
  let f : Digits m k → ℝ := fun d => cost w (fun i => (d i).val)
  let e : Equiv.Perm (Digits m k) := Equiv.piCongrRight (fun _ => Fin.revPerm)
  have hpoint (d : Digits m k) : f (e d) + f d = ((k:ℝ)-1)*∑ i, w i := by
    unfold f cost
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hNat : ((d i).rev).val + (d i).val + 1 = k := by
      rw [Fin.val_rev]
      have hi := (d i).isLt
      omega
    have hh : (((d i).rev).val:ℝ) + ((d i).val:ℝ) + 1 = k := by exact_mod_cast hNat
    change w i * (((d i).rev).val:ℝ) + w i * ((d i).val:ℝ) = _
    nlinarith [congrArg (fun z : ℝ => z*w i) hh]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => hpoint d)
  simp only [Finset.sum_add_distrib, Equiv.sum_comp e f, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hs
  change (∑ d, f d) = _
  linarith only [hs]

/-- Threshold bound before removing the grid size. -/
private theorem grid_dual {I : Type*} [Fintype I] {m k : ℕ} (hk : 0 < k)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (a : I → Fin m → ℕ) (ha : Function.Injective a)
    (u : ℝ) :
    (Fintype.card I:ℝ)*(k:ℝ)^(m+1)*u -
      ((strictWeightedSimplex (Fin.cons (1:ℝ) w) (u*k)).card:ℝ) ≤
      (k:ℝ)^(m+1)*(∑ i, cost w (a i)) +
      (Fintype.card I:ℝ)*(k:ℝ)^m*((k:ℝ)-1)/2*(∑ i, w i) := by
  classical
  let J := I × Digits m k
  let A : J → Fin m → ℕ := fun p => refinePoint (a p.1) p.2
  let gap := fun p : J => u*k-cost w (A p)
  let S := (Finset.univ : Finset J).sigma (fun p => Finset.range ⌈gap p⌉₊)
  have hcard : S.card ≤ (strictWeightedSimplex (Fin.cons (1:ℝ) w) (u*k)).card := by
    apply Finset.card_le_card_of_injOn (fun p : Sigma (fun _ : J => ℕ) => Fin.cons p.2 (A p.1))
    · rintro ⟨p,t⟩ hp
      have ht := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2)
      have hpw : ∀ i, 0 < (Fin.cons (1:ℝ) w : Fin (m+1) → ℝ) i := Fin.cases zero_lt_one hw
      apply (mem_strictWeightedSimplex hpw).mpr
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
      change (t:ℝ) + cost w (A p) < u*k
      exact (lt_sub_iff_add_lt).mp ht
    · rintro ⟨p,t⟩ _ ⟨p',t'⟩ _ he
      have ht : t=t' := congrFun he 0
      have hA : A p=A p' := funext fun i => congrFun he i.succ
      have hh := refine_injective hk a ha hA
      subst p'
      subst t'
      rfl
  have bounds (p : J) : u*k ≤ cost w (A p) + (⌈gap p⌉₊:ℝ) := by
    dsimp [gap]
    linarith [Nat.le_ceil (u*k-cost w (A p))]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun p _ => bounds p)
  have hsc : (∑ p, (⌈gap p⌉₊:ℝ)) ≤
      ((strictWeightedSimplex (Fin.cons (1:ℝ) w) (u*k)).card:ℝ) := by
    simp only [S, Finset.card_sigma, Finset.card_range] at hcard
    exact_mod_cast hcard
  have hA (p : J) : cost w (A p) =
      (k:ℝ)*cost w (a p.1) + cost w (fun i => (p.2 i).val) := by
    unfold cost
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [A,refinePoint,Nat.cast_add,Nat.cast_mul]
    ring
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_add_distrib] at hs
  have he : (∑ p : J, cost w (A p)) =
      (k:ℝ)^(m+1)*(∑ i, cost w (a i)) +
      (Fintype.card I:ℝ)*(k:ℝ)^m*((k:ℝ)-1)/2*(∑ i, w i) := by
    simp_rw [hA]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,digit_sum, ← Finset.mul_sum, pow_succ]
    ring
  rw [he] at hs
  simp only [J,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at hs
  rw [pow_succ] at hs ⊢
  linarith only [hs,hsc]

/-- All finite rational-weight point sets satisfy the continuous box dual
inequality, including its exact half-box correction. -/
theorem finite_box_dual {I : Type*} [Fintype I] {m : ℕ} (w : Fin m → ℚ)
    (hw : ∀ i, 0 < w i) (a : I → Fin m → ℕ) (ha : Function.Injective a)
    {u : ℝ} (hu : 0 < u) :
    (Fintype.card I:ℝ)*u - u^(m+1)/(((m+1).factorial:ℝ)*∏ i, (w i:ℝ)) ≤
      (∑ i, cost (fun j => (w j:ℝ)) (a i)) +
        (Fintype.card I:ℝ)/2*(∑ i, (w i:ℝ)) := by
  let W : Fin (m+1) → ℚ := Fin.cons 1 w
  let wr := fun i => (w i:ℝ)
  have hW : ∀ i, 0 < W i := Fin.cases zero_lt_one hw
  have hwr : ∀ i, 0 < wr i := fun i => by dsimp [wr]; exact_mod_cast hw i
  have hc : (fun i => (W i:ℝ)) = Fin.cons (1:ℝ) wr := by
    funext i
    exact Fin.cases (by simp [W]) (fun j => by rfl) i
  have ht := (simplexCount_tendsto W hW hu).comp tendsto_natCast_atTop_atTop
  have hvol : simplexVolume W u = u^(m+1)/(((m+1).factorial:ℝ)*∏ i, (w i:ℝ)) := by
    simp [simplexVolume, W, Fin.prod_univ_succ]
  rw [hvol] at ht
  apply le_of_tendsto (tendsto_const_nhds.sub ht)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  let r : ℝ := Fintype.card I
  let kR := (k:ℝ)
  let total := ∑ i, cost wr (a i)
  let offset := ∑ i, wr i
  let cap : ℝ := ((strictWeightedSimplex (Fin.cons (1:ℝ) wr) (u*k)).card:ℝ)
  have hp : 0 < kR := by dsimp [kR]; exact_mod_cast hk
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hoff : 0 ≤ offset := Finset.sum_nonneg (fun i _ => (hwr i).le)
  have bound : r*kR^(m+1)*u - cap ≤
      kR^(m+1)*total + r*kR^m*(kR-1)/2*offset :=
    grid_dual hk wr hwr a ha u
  have hadj : r*kR^m*(kR-1)/2*offset ≤ kR^(m+1)*(r/2*offset) := by
    rw [pow_succ]
    nlinarith only [mul_nonneg (mul_nonneg hr (pow_nonneg hp.le m)) hoff]
  have he : r*u - cap/kR^(m+1) = (kR^(m+1)*(r*u)-cap)/kR^(m+1) := by
    field_simp
  change r*u - simplexCount W u k/kR^(m+1) ≤ total + r/2*offset
  have hc' : simplexCount W u k = cap := by simp only [simplexCount, hc, cap]
  rw [hc',he]
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  linarith only [bound,hadj]

/-- Equation (9) for arbitrary layers: `x` is the transverse radius at that
derivative order, and `hcard` states the exact number of rows in the layer. -/
theorem finite_layer_eq9 {I : Type*} [Fintype I] {m K : ℕ} (hm : 0 < m) (hK : 0 < K)
    (w : Fin m → ℚ) (hw : ∀ i, 0 < w i) (a : I → Fin m → ℕ) (ha : Function.Injective a)
    {x : ℝ} (hx : 0 < x)
    (hcard : Fintype.card I =
      K*(strictWeightedSimplex (fun i => (w i:ℝ)) x).card) :
    (m:ℝ)/((m:ℝ)+1)*(K:ℝ)^((m:ℝ)⁻¹)*x - (∑ i, (w i:ℝ))/2 ≤
      (∑ i, cost (fun j => (w j:ℝ)) (a i))/(Fintype.card I:ℝ) := by
  let r : ℝ := Fintype.card I
  let P : ℝ := ∏ i, (w i:ℝ)
  let c : ℝ := ((m.factorial:ℝ)*P)
  let u : ℝ := (K:ℝ)^((m:ℝ)⁻¹)*x
  have hu : 0 < u := by dsimp [u]; positivity
  have hP : 0 < P := Finset.prod_pos (fun i _ => by exact_mod_cast hw i)
  have hc : 0 < c := mul_pos (by positivity) hP
  have hr' : r = (K:ℝ)*(strictWeightedSimplex (fun i => (w i:ℝ)) x).card := by
    dsimp only [r]; exact_mod_cast hcard
  have hvol := strictWeightedSimplex_card_lower_rational w hw hx
  have hrpow : u^m ≤ r*c := by
    rw [show u = _ from rfl, mul_pow, Real.rpow_inv_natCast_pow (Nat.cast_nonneg K) hm.ne',hr']
    have hcnt : x^m ≤ ((strictWeightedSimplex (fun i => (w i:ℝ)) x).card:ℝ)*c :=
      (div_le_iff₀ hc).mp hvol
    nlinarith only [mul_le_mul_of_nonneg_left hcnt (Nat.cast_nonneg K : (0:ℝ)≤K)]
  have hr : 0 < r := pos_of_mul_pos_left ((pow_pos hu _).trans_le hrpow) hc.le
  have hfac : (((m+1).factorial:ℝ)*P) = ((m:ℝ)+1)*c := by
    simp [c,Nat.factorial_succ,mul_assoc]
  have hden : 0 < (m:ℝ)+1 := by positivity
  have hterm : u^(m+1)/(((m+1).factorial:ℝ)*P) ≤ r*u/((m:ℝ)+1) := by
    rw [hfac]
    apply (div_le_iff₀ (mul_pos hden hc)).mpr
    calc
      u^(m+1) = u^m*u := pow_succ _ _
      _ ≤ (r*c)*u := mul_le_mul_of_nonneg_right hrpow hu.le
      _ = r*u/((m:ℝ)+1)*(((m:ℝ)+1)*c) := by field_simp
  have hd := finite_box_dual w hw a ha hu
  change r*u - u^(m+1)/(((m+1).factorial:ℝ)*P) ≤ _ at hd
  let off := ∑ i, (w i:ℝ)
  change _ ≤ _ / r
  apply (le_div_iff₀ hr).mpr
  have he : ((m:ℝ)/((m:ℝ)+1)*(K:ℝ)^((m:ℝ)⁻¹)*x - off/2)*r =
      r*u-r*u/((m:ℝ)+1)-r/2*off := by
    dsimp [u]
    field_simp
    ring
  rw [he]
  change r*u-_ ≤ _ + r/2*off at hd
  linarith only [hd,hterm]

end
end FixedBase.BoxPacking

#print axioms FixedBase.BoxPacking.finite_layer_eq9
