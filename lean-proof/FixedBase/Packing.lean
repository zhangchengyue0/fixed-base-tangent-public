import OAI.NumberTheory.PiExponent.Polynomials.SimplexRational

/-!
# Packing distinct labels of arithmetic determinant rows

The grouped dual inequality is the discrete form of the packing step.  The
second, coarser bound counts all small labels simultaneously and uses only
ordinary weighted-simplex cardinalities.  Both bounds permit arbitrary positive
real coordinate weights.
-/

namespace FixedBase.Packing

open Filter Topology
open scoped BigOperators
noncomputable section

/-- A dual lower bound on the total cost of distinct labels.  The finite set
`box` may be any superset of the chosen labels. -/
theorem distinct_weight_lower {A : Type*} [DecidableEq A]
    (selected box : Finset A) (subset : selected ⊆ box) (w : A → ℝ) (u : ℝ) :
    (selected.card : ℝ) * u - ∑ a ∈ box, max (u - w a) 0 ≤
      ∑ a ∈ selected, w a := by
  classical
  have hpoint : ∀ a, u ≤ w a + max (u - w a) 0 := fun a => by
    have := le_max_left (u - w a) (0 : ℝ)
    linarith
  have h₁ := Finset.sum_le_sum (s := selected) (fun a _ => hpoint a)
  have h₂ : ∑ a ∈ selected, max (u - w a) 0 ≤ ∑ a ∈ box, max (u - w a) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg subset (fun a _ _ => le_max_right _ _)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h₁
  linarith

/-- Apply the dual estimate at a different cutoff in each derivative layer. -/
theorem grouped_weight_lower {I A : Type*} [DecidableEq A]
    (layers : Finset I) (selected box : I → Finset A)
    (subset : ∀ i ∈ layers, selected i ⊆ box i) (w : A → ℝ) (u : I → ℝ) :
    ∑ i ∈ layers, (((selected i).card : ℝ) * u i -
       ∑ a ∈ box i, max (u i - w a) 0) ≤
    ∑ i ∈ layers, ∑ a ∈ selected i, w a := by
  exact Finset.sum_le_sum fun i hi =>
    distinct_weight_lower _ _ (subset i hi) w (u i)

/-- At most `|orders| |small|` rows have small labels if (order,label) is
injective. This is stronger than requiring injectivity only inside a given
selected subset. -/
theorem count_small_rows {I S A : Type*} [Fintype I] [DecidableEq S] [DecidableEq A]
    (s : I → S) (a : I → A) (orders : Finset S) (small : Finset A)
    (hs : ∀ r, s r ∈ orders) (hinj : Function.Injective (fun r => (s r, a r))) :
    (Finset.univ.filter (fun r => a r ∈ small)).card ≤ orders.card * small.card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun r => (s r, a r))
  · intro r hr
    exact Finset.mem_product.mpr ⟨hs r, (Finset.mem_filter.mp hr).2⟩
  · intro r _ r' _ h
    exact hinj h

/-- A single-cutoff lower bound, including all layers simultaneously. -/
theorem batch_weight_lower {I S A : Type*} [Fintype I] [DecidableEq S] [DecidableEq A]
    (s : I → S) (a : I → A) (orders : Finset S) (small : Finset A)
    (hs : ∀ r, s r ∈ orders) (hinj : Function.Injective (fun r => (s r, a r)))
    (w : A → ℝ) (hw : ∀ r, 0 ≤ w (a r))
    (u : ℝ) (hu : 0 ≤ u) (hout : ∀ r, a r ∉ small → u ≤ w (a r)) :
    ((Fintype.card I : ℝ) - (orders.card : ℝ) * small.card) * u ≤ ∑ r, w (a r) := by
  classical
  let low : Finset I := Finset.univ.filter fun r => a r ∈ small
  have hc : (low.card : ℝ) ≤ (orders.card : ℝ) * small.card := by
    exact_mod_cast count_small_rows s a orders small hs hinj
  have hpoint (r : I) : u ≤ w (a r) + (if a r ∈ small then u else 0) := by
    split_ifs with h
    · linarith [hw r]
    · simpa using hout r h
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun r _ => hpoint r)
  have hlow : (∑ r, if a r ∈ small then u else 0) = (low.card : ℝ) * u := by
    rw [← Finset.sum_filter]
    simp [low]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    hlow] at hsum
  nlinarith [mul_le_mul_of_nonneg_right hc hu]

/-- The coordinatewise version of the rounding estimate below (8).  Both
`wᵢ ≤ log(qᵢ)+1` and `log(qᵢ) ≤ nᵢ log b` are retained. -/
theorem recovered_cost {m : ℕ} (w logq expCost : Fin m → ℝ)
    (a β : Fin m → ℕ) (hβ : ∀ i, β i ≤ a i)
    (hround : ∀ i, w i - 1 ≤ logq i) (hpower : ∀ i, logq i ≤ expCost i) :
    (∑ i, w i * a i) - (∑ i, (a i : ℝ)) ≤
      (∑ i, logq i * β i) + ∑ i, expCost i * ((a i : ℝ) - β i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hb : (β i : ℝ) ≤ a i := by exact_mod_cast hβ i
  nlinarith [mul_le_mul_of_nonneg_right (hround i) (Nat.cast_nonneg (a i) : (0:ℝ) ≤ a i),
    mul_le_mul_of_nonneg_right (hpower i) (sub_nonneg.mpr hb)]

/-- Convert (8) and a total packing estimate into the normalized arithmetic
lower bound, in a form independent of the particular Gaussian determinant. -/
theorem scale_arithmetic_lower {L M H den col row fac packed wmin E : ℝ}
    (hM : 0 < M) (hH : 0 < H) (hW : 0 < wmin)
    (hdet : -M*den-col+row+fac ≤ L) (hcol : col ≤ M*H)
    (hrow : packed - M*H/wmin ≤ row+fac) (hden : den ≤ H*E) :
    -1 + packed/(M*H) - E - 1/wmin ≤ L/(M*H) := by
  have h := mul_le_mul_of_nonneg_left hden hM.le
  apply (le_div_iff₀ (mul_pos hM hH)).mpr
  have heq : (-1 + packed/(M*H) - E - 1/wmin)*(M*H) =
      -(M*H)+packed-M*(H*E)-M*H/wmin := by
    field_simp
  rw [heq]
  linarith

/-- Passing a normalized finite lower estimate to an eventual lower bound with
arbitrarily small slack; this works along any chosen sequence of admissible
degrees. -/
theorem eventual_arithmetic_lower {ι : Type*} {f : Filter ι}
    (ell packed : ι → ℝ) {D E : ℝ}
    (hfinite : ∀ᶠ i in f, -1 + packed i - E ≤ ell i)
    (hpack : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in f, D - δ ≤ packed i) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in f, -1 + D - E - δ ≤ ell i := by
  intro δ hδ
  filter_upwards [hfinite, hpack δ hδ] with i hi hp
  linarith

section AugmentedSimplex

open OAI.PiExponent

def cost {m : ℕ} (w : Fin m → ℝ) (a : Fin m → ℕ) : ℝ := ∑ i, w i * a i

/-- The complete combined row-unscaling and guaranteed exponent estimate
following (8). The common exponent is an integer sum, and no coprimality of
the input fractions is used. -/
theorem power_rounding_sum {I : Type*} [Fintype I] {m : ℕ}
    (w logq : Fin m → ℝ) (n : Fin m → ℕ) (a β : I → Fin m → ℕ)
    {logb wmin H : ℝ} (hwmin : 0 < wmin) (hw : ∀ i, wmin ≤ w i)
    (hround : ∀ i, w i - 1 ≤ logq i) (hp : ∀ i, logq i ≤ (n i:ℝ)*logb)
    (hβ : ∀ r i, β r i ≤ a r i) (hsupport : ∀ r, cost w (a r) ≤ H) :
    (∑ r, cost w (a r)) - (Fintype.card I:ℝ)*H/wmin ≤
      (∑ r, ∑ i, logq i * β r i) +
        ((∑ r, ∑ i, n i*(a r i-β r i) : ℕ):ℝ)*logb := by
  have hdeg (r : I) : (∑ i, (a r i:ℝ)) ≤ H/wmin := by
    apply (le_div_iff₀ hwmin).mpr
    apply le_trans _ (hsupport r)
    unfold cost
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => by
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right (hw i) (Nat.cast_nonneg (a r i) : (0:ℝ) ≤ a r i))
  have hpoint (r : I) : cost w (a r) - H/wmin ≤
      (∑ i, logq i*β r i) + ∑ i, ((n i*(a r i-β r i):ℕ):ℝ)*logb := by
    have hh := recovered_cost w logq (fun i => (n i:ℝ)*logb) (a r) (β r)
      (hβ r) hround hp
    have heq : (∑ i, ((n i:ℝ)*logb)*((a r i:ℝ)-β r i)) =
        ∑ i, ((n i*(a r i-β r i):ℕ):ℝ)*logb := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.cast_mul,Nat.cast_sub (hβ r i)]
      ring
    rw [heq] at hh
    unfold cost
    linarith [hdeg r]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun r _ => hpoint r)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  simpa only [Nat.cast_sum, Finset.sum_mul, mul_div_assoc] using hs

/-- Coordinates are ordered as (extra slack, derivative order, label). -/
def prepend {m : ℕ} {A : Type*} (x y : A) (a : Fin m → A) : Fin (m+2) → A :=
  Fin.cons x (Fin.cons y a)

theorem cost_prepend {m : ℕ} (v u : ℝ) (w : Fin m → ℝ)
    (t s : ℕ) (a : Fin m → ℕ) :
    cost (prepend v u w) (prepend t s a) = v*t + u*s + cost w a := by
  simp [cost, prepend, Fin.sum_univ_succ, add_assoc]

private theorem prepend_weight_pos {m : ℕ} {v u : ℝ} {w : Fin m → ℝ}
    (hv : 0 < v) (hu : 0 < u) (hw : ∀ i, 0 < w i) : ∀ i, 0 < prepend v u w i :=
  Fin.cases hv (Fin.cases hu hw)

/-- Every integral slack below the cutoff of a selected label contributes a
distinct point to one augmented simplex.  Thus its cardinal majorizes the
sum of all deficits, with no sorting or numerical integration. -/
theorem sum_deficit_le_augmented_card {I : Type*} [Fintype I] {m : ℕ}
    (s : I → ℕ) (a : I → Fin m → ℕ)
    (hinj : Function.Injective (fun i => (s i, a i)))
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) {u v H : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    (∑ i, max (u*H-u*v*(s i)-cost w (a i)) 0) ≤
      ((strictWeightedSimplex (prepend 1 (u*v) w) (u*H)).card : ℝ) := by
  classical
  let gap := fun i => u*H-u*v*(s i)-cost w (a i)
  let F := (Finset.univ : Finset I).sigma fun i => Finset.range ⌈gap i⌉₊
  have hF : F.card = ∑ i, ⌈gap i⌉₊ := by simp [F]
  have hc : F.card ≤ (strictWeightedSimplex (prepend 1 (u*v) w) (u*H)).card := by
    apply Finset.card_le_card_of_injOn
      (fun p : Sigma (fun _ : I => ℕ) => prepend p.2 (s p.1) (a p.1))
    · rintro ⟨r,t⟩ h
      have ht : t < ⌈gap r⌉₊ := Finset.mem_range.mp (Finset.mem_sigma.mp h).2
      have hp := Nat.lt_ceil.mp ht
      apply (mem_strictWeightedSimplex (prepend_weight_pos zero_lt_one (mul_pos hu hv) hw)).mpr
      change cost _ _ < _
      rw [cost_prepend]
      dsimp [gap] at hp
      linarith
    · rintro ⟨r,t⟩ _ ⟨r',t'⟩ _ he
      have ht : t = t' := congrFun he 0
      have hs : s r = s r' := congrFun he (Fin.succ 0)
      have ha : a r = a r' := funext fun i => congrFun he i.succ.succ
      have hr : r = r' := hinj (Prod.ext hs ha)
      subst r'
      subst t'
      rfl
  have hgap : (∑ i, max (gap i) 0) ≤ ∑ i, (⌈gap i⌉₊ : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact max_le (Nat.le_ceil _) (Nat.cast_nonneg _)
  rw [hF] at hc
  have hcast : (∑ i, (⌈gap i⌉₊ : ℝ)) ≤
      ((strictWeightedSimplex (prepend 1 (u*v) w) (u*H)).card : ℝ) := by
    exact_mod_cast hc
  exact hgap.trans hcast

/-- Mark one of the first `s` positions. Splitting `s-1` at that mark
injects all marked points into the simplex with the derivative axis doubled. -/
theorem sum_order_le_augmented_card {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) {v H : ℝ} (hv : 0 < v) :
    (∑ p : ↥(strictWeightedSimplex (Fin.cons v w) H), p.val 0) ≤
      (strictWeightedSimplex (prepend v v w) H).card := by
  classical
  let P := strictWeightedSimplex (Fin.cons v w) H
  let F := (Finset.univ : Finset (↥P)).sigma fun p => Finset.range (p.val 0)
  have hF : F.card = ∑ p : ↥P, p.val 0 := by simp [F]
  rw [← hF]
  apply Finset.card_le_card_of_injOn (fun q : Sigma (fun _ : ↥P => ℕ) =>
    prepend q.2 (q.1.val 0 - 1 - q.2) (fun i => q.1.val i.succ))
  · rintro ⟨p,t⟩ hp
    have ht : t < p.val 0 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
    have hsplit : t + (p.val 0 - 1 - t) + 1 = p.val 0 := by omega
    have he : (t : ℝ) + ((p.val 0 - 1 - t : ℕ) : ℝ) + 1 = p.val 0 := by
      exact_mod_cast hsplit
    have horig := (mem_strictWeightedSimplex (w := Fin.cons v w)
      (Fin.cases hv hw)).mp p.property
    rw [Fin.sum_univ_succ] at horig
    simp only [Fin.cons_zero, Fin.cons_succ] at horig
    apply (mem_strictWeightedSimplex (prepend_weight_pos hv hv hw)).mpr
    change cost _ _ < _
    rw [cost_prepend]
    unfold cost
    nlinarith [congrArg (fun x : ℝ => v*x) he]
  · rintro ⟨p,t⟩ hp ⟨p',t'⟩ hp' he
    have ht : t < p.val 0 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
    have ht' : t' < p'.val 0 := Finset.mem_range.mp (Finset.mem_sigma.mp hp').2
    have ht₀ : t = t' := congrFun he 0
    have he₀ : p.val 0 - 1 - t = p'.val 0 - 1 - t' := congrFun he (Fin.succ 0)
    have he₁ : p.val 0 = p'.val 0 := by omega
    have hp₀ : p = p' := by
      apply Subtype.ext
      exact funext (Fin.cases he₁ (fun j => congrFun he j.succ.succ))
    subst p'
    subst t'
    rfl

/-- The discrete dual bound for the exact asymptotic coefficient in (10).
The two slack simplices give its two corrections. -/
theorem weighted_sum_le_deficit_comparison {I : Type*} [Fintype I] {m : ℕ}
    (s : I → ℕ) (a : I → Fin m → ℕ) (hinj : Function.Injective fun i => (s i, a i))
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) {u v H : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (Fintype.card I : ℝ)*(u*H) - u*v*(∑ i, (s i : ℝ))
      - ((strictWeightedSimplex (prepend 1 (u*v) w) (u*H)).card : ℝ) ≤
      ∑ i, cost w (a i) := by
  have h := sum_deficit_le_augmented_card s a hinj w hw (H := H) hu hv
  have hp : ∀ i, u*H - u*v * (s i) - cost w (a i) ≤
      max (u*H - u*v*(s i)-cost w (a i)) 0 := fun i => le_max_left _ _
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hp i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hs
  linarith

abbrev Packet {m : ℕ} (v θ : ℝ) (w : Fin m → ℝ) (H : ℝ) :=
  ↥(strictWeightedSimplex (Fin.cons v (fun i => w i / θ)) H)

/-- Exact finite-packet inequality before the weighted-simplex limits.
Only the injectivity forced by the nonzero arithmetic minor is required
of the assignment `a`. -/
theorem packet_weight_lower {m : ℕ} (K : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    {u v θ H : ℝ} (hu : 0 < u) (hv : 0 < v) (hθ : 0 < θ)
    (a : Fin K × Packet v θ w H → Fin m → ℕ)
    (hinj : Function.Injective (fun r => (r.2.val 0, a r))) :
    (Fintype.card (Fin K × Packet v θ w H) : ℝ) * (u*H) -
        u*v*((K : ℝ)*(strictWeightedSimplex
          (prepend v v (fun i => w i / θ)) H).card) -
        ((strictWeightedSimplex (prepend 1 (u*v) w) (u*H)).card : ℝ) ≤
      ∑ r, cost w (a r) := by
  have hc := weighted_sum_le_deficit_comparison (fun r : Fin K × Packet v θ w H => r.2.val 0)
    a hinj w hw (H := H) hu hv
  have h₀ := sum_order_le_augmented_card (fun i => w i / θ)
    (fun i => div_pos (hw i) hθ) (H := H) hv
  have h₁ : (∑ p : Packet v θ w H, (p.val 0 : ℝ)) ≤
      ((strictWeightedSimplex (prepend v v (fun i => w i / θ)) H).card : ℝ) := by
    exact_mod_cast h₀
  have h₂ : (∑ r : Fin K × Packet v θ w H, (r.2.val 0 : ℝ)) ≤
      (K : ℝ) * (strictWeightedSimplex (prepend v v (fun i => w i / θ)) H).card := by
    simpa [Fintype.sum_prod_type] using
      (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg K : (0:ℝ) ≤ K))
  linarith [mul_le_mul_of_nonneg_left h₂ (mul_pos hu hv).le]

def simplexVolume {d : ℕ} (W : Fin d → ℚ) (a : ℝ) : ℝ :=
  a^d / ((d.factorial : ℝ)*∏ i, (W i : ℝ))

noncomputable def simplexCount {d : ℕ} (W : Fin d → ℚ) (a H : ℝ) : ℝ :=
  ((strictWeightedSimplex (fun i => (W i : ℝ)) (a*H)).card : ℝ)

/-- The lattice inputs for the preceding inequality follow from the upstream
positive rational weight cardinality theorem, also at a scaled height. -/
theorem simplexCount_tendsto {d : ℕ} (W : Fin d → ℚ) (hW : ∀ i, 0 < W i)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun H : ℝ => simplexCount W a H / H^d) atTop (𝓝 (simplexVolume W a)) := by
  have ht : Tendsto (fun H : ℝ => a*H) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_id
  have h := ((tendsto_card_strictWeightedSimplex_rational W hW).comp ht).mul_const (a^d)
  have he : 1 / ((d.factorial : ℝ)*∏ i, (W i:ℝ)) * a^d = simplexVolume W a := by
    unfold simplexVolume
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  simp only [Function.comp_apply, simplexCount, mul_pow]
  field_simp

/-- Combine the three normalized counting limits.  A small loss in the
eventual bound absorbs the errors in all three simplex counts. -/
theorem eventual_raw_packing {m : ℕ} (mass order deficit : ℝ → ℝ)
    {V W T u v K B δ : ℝ} (hV : 0 < V) (hδ : 0 < δ)
    (hm : Tendsto (fun H => mass H/H^(m+1)) atTop (𝓝 V))
    (ho : Tendsto (fun H => order H/H^(m+2)) atTop (𝓝 W))
    (hd : Tendsto (fun H => deficit H/H^(m+2)) atTop (𝓝 T))
    (hB : V*(u-B) = u*v*K*W+T) :
    ∀ᶠ H in atTop, mass H * H * (B-δ) ≤
      mass H*(u*H) -u*v*(K*order H)-deficit H := by
  have ht := ((hm.mul_const (u-B+δ)).sub (ho.const_mul (u*v*K))).sub hd
  have hpos : 0 < V*(u-B+δ) - u*v*K*W - T := by nlinarith [mul_pos hV hδ]
  filter_upwards [ht.eventually_const_lt hpos, eventually_gt_atTop (0:ℝ)] with H hH hHpos
  have hmul := mul_nonneg (le_of_lt hH) (pow_nonneg hHpos.le (m+2))
  have heq : (mass H/H^(m+1)*(u-B+δ) - (u*v*K)*(order H/H^(m+2)) -
       deficit H/H^(m+2))*H^(m+2) =
      mass H*H*(u-B+δ) - u*v*K*order H - deficit H := by
    rw [show m+2=(m+1)+1 by omega, pow_succ (H:ℝ) (m+1)]
    field_simp
  rw [heq] at hmul
  linarith only [hmul]

def rowQ {m : ℕ} (v θ : ℚ) (w : Fin m → ℚ) : Fin (m+1) → ℚ :=
  Fin.cons v fun i => w i / θ

def orderQ {m : ℕ} (v θ : ℚ) (w : Fin m → ℚ) : Fin (m+2) → ℚ :=
  prepend v v fun i => w i / θ

def deficitQ {m : ℕ} (u v : ℚ) (w : Fin m → ℚ) : Fin (m+2) → ℚ :=
  prepend 1 (u*v) w

def dualBound (m K : ℕ) (θ u : ℝ) : ℝ :=
  (((m : ℝ)+1)*u-u^(m+1)/((K:ℝ)*θ^m))/((m:ℝ)+2)

private theorem volume_identity {m K : ℕ} (hK : 0 < K) (w : Fin m → ℚ)
    (hw : ∀ i, 0 < w i) {u v θ : ℚ} (hu : 0 < u) (hv : 0 < v) (hθ : 0 < θ) :
    ((K:ℝ)*simplexVolume (rowQ v θ w) 1) *
      (u-dualBound m K θ u) =
     (u:ℝ)*v*K*simplexVolume (orderQ v θ w) 1 +
        simplexVolume (deficitQ u v w) u := by
  have hP : (∏ i, (w i : ℝ)) ≠ 0 :=
    (Finset.prod_pos (fun i _ => by exact_mod_cast hw i)).ne'
  have hu' : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hθ' : (θ:ℝ) ≠ 0 := by exact_mod_cast hθ.ne'
  have hK' : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hf : ((m+1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+1)
  have hm' : (m:ℝ)+2 ≠ 0 := by positivity
  change _ = _ + _ ^ (m+2) / _
  simp only [simplexVolume, rowQ, orderQ, deficitQ, prepend, dualBound,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_pow,
    Rat.cast_one, Rat.cast_div, Rat.cast_mul, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_mul]
  rw [show (m+2).factorial = (m+2)*(m+1).factorial by rw [Nat.factorial_succ (m+1)]]
  push_cast
  field_simp [hm', hf, hu', hv', hK', hP, hθ']
  ring

private theorem cast_rowQ {m : ℕ} (v θ : ℚ) (w : Fin m → ℚ) :
    (fun i => (rowQ v θ w i : ℝ)) =
      Fin.cons (v:ℝ) (fun i => (w i : ℝ)/(θ:ℝ)) := by
  funext i
  exact Fin.cases (by rfl) (fun j => by simp [rowQ]) i

private theorem cast_orderQ {m : ℕ} (v θ : ℚ) (w : Fin m → ℚ) :
    (fun i => (orderQ v θ w i : ℝ)) =
      prepend (v:ℝ) (v:ℝ) (fun i => (w i : ℝ)/(θ:ℝ)) := by
  funext i
  exact Fin.cases (by rfl)
    (Fin.cases (by rfl) (fun j => by simp [orderQ, prepend])) i

private theorem cast_deficitQ {m : ℕ} (u v : ℚ) (w : Fin m → ℚ) :
    (fun i => (deficitQ u v w i : ℝ)) =
      prepend (1:ℝ) ((u:ℝ)*v) (fun i => (w i : ℝ)) := by
  funext i
  exact Fin.cases (by simp [deficitQ, prepend])
    (Fin.cases (by simp [deficitQ, prepend]) (fun j => by rfl)) i

/-- Uniform bound for arbitrary distinct-label assignments of every large
packet. It uses no external volume or barycentre hypothesis. -/
theorem eventual_packet_dual {m K : ℕ} (hK : 0 < K)
    (w : Fin m → ℚ) (hw : ∀ i, 0 < w i) {u v θ : ℚ}
    (hu : 0 < u) (hv : 0 < v) (hθ : 0 < θ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop,
      ∀ a : Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H → Fin m → ℕ,
      Function.Injective (fun r => (r.2.val 0, a r)) →
      (Fintype.card (Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H):ℝ) *
        H*(dualBound m K θ u-δ) ≤ ∑ r, cost (fun i => (w i:ℝ)) (a r) := by
  let R := rowQ v θ w
  let S := orderQ v θ w
  let T := deficitQ u v w
  have hR : ∀ i, 0 < R i := Fin.cases hv (fun i => div_pos (hw i) hθ)
  have hS : ∀ i, 0 < S i := Fin.cases hv (Fin.cases hv (fun i => div_pos (hw i) hθ))
  have hT : ∀ i, 0 < T i := Fin.cases zero_lt_one (Fin.cases (mul_pos hu hv) hw)
  have hM : Tendsto (fun H : ℝ => (K:ℝ)*simplexCount R 1 H / H^(m+1)) atTop
      (𝓝 ((K:ℝ)*simplexVolume R 1)) := by
    convert (simplexCount_tendsto R hR zero_lt_one).const_mul (K:ℝ) using 1
    ext H
    ring
  have hposR : 0 < simplexVolume R 1 := by
    unfold simplexVolume
    exact div_pos (pow_pos (zero_lt_one : (0:ℝ)<1) _)
      (mul_pos (by positivity) (Finset.prod_pos (fun i _ => by exact_mod_cast hR i)))
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hθ' : 0 < (θ:ℝ) := by exact_mod_cast hθ
  have h := eventual_raw_packing (fun H => (K:ℝ)*simplexCount R 1 H)
    (simplexCount S 1) (simplexCount T u)
    (mul_pos (by exact_mod_cast hK) hposR) hδ hM
    (simplexCount_tendsto S hS zero_lt_one) (simplexCount_tendsto T hT hu')
    (volume_identity hK w hw hu hv hθ)
  filter_upwards [h] with H hH
  intro a hi
  have hR' : (K:ℝ)*simplexCount R 1 H =
      (Fintype.card (Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H):ℝ) := by
    simp [simplexCount, R, cast_rowQ, Packet]
  rw [hR'] at hH
  apply hH.trans
  simpa only [S,T,simplexCount,one_mul,cast_orderQ,cast_deficitQ] using
    (packet_weight_lower K (fun i => (w i:ℝ)) (fun i => by exact_mod_cast hw i)
      (H:=H) hu' hv' hθ' a hi)

/-- Equation (10), with the positive optimizer specified by its m-th power.
In particular take `z = θ K^(1/m)` for any positive dimension `m`. -/
theorem eventual_packet_optimum {m K : ℕ} (hK : 0 < K)
    (w : Fin m → ℚ) (hw : ∀ i, 0 < w i) {v θ : ℚ} (hv : 0 < v) (hθ : 0 < θ)
    {z δ : ℝ} (hz : 0 < z) (hpow : z^m = (K:ℝ)*(θ:ℝ)^m) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop,
      ∀ a : Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H → Fin m → ℕ,
      Function.Injective (fun r => (r.2.val 0, a r)) →
      (Fintype.card (Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H):ℝ) *
        H*((m:ℝ)*z/((m:ℝ)+2)-δ) ≤ ∑ r, cost (fun i => (w i:ℝ)) (a r) := by
  have he : dualBound m K θ z = (m:ℝ)*z/((m:ℝ)+2) := by
    have hk : (K:ℝ)*(θ:ℝ)^m ≠ 0 := by positivity
    unfold dualBound
    rw [pow_succ, hpow]
    field_simp
    ring
  let U := {x : ℝ | 0 < x ∧ dualBound m K θ z - δ/2 < dualBound m K θ x}
  have hc : Continuous (fun x : ℝ => dualBound m K θ x) := by
    unfold dualBound
    fun_prop
  have hU : IsOpen U := isOpen_lt continuous_const continuous_id |>.inter
    (isOpen_lt continuous_const hc)
  have hzU : z ∈ U := ⟨hz, by linarith⟩
  obtain ⟨u, hu⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨z,hzU⟩
  obtain ⟨hu', huB⟩ := hu
  have huQ : 0 < u := by exact_mod_cast hu'
  have half : 0 < δ/2 := by linarith
  filter_upwards [eventual_packet_dual hK w hw huQ hv hθ half,
    eventually_ge_atTop (0:ℝ)] with H hh hH
  intro a ha
  apply le_trans _ (hh a ha)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) hH)
  linarith [he]

/-- The exact coefficient in (10), valid uniformly for every admissible
assignment of distinct labels and with ordinary positive rational weights. -/
theorem eventual_packing_eq10 {m K : ℕ} (hm : 0 < m) (hK : 0 < K)
    (w : Fin m → ℚ) (hw : ∀ i, 0 < w i) {v θ : ℚ} (hv : 0 < v) (hθ : 0 < θ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop,
      ∀ a : Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H → Fin m → ℕ,
      Function.Injective (fun r => (r.2.val 0, a r)) →
      (Fintype.card (Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H):ℝ) *
        H*((m:ℝ)/((m:ℝ)+2)*θ*(K:ℝ)^((m:ℝ)⁻¹)-δ) ≤
          ∑ r, cost (fun i => (w i:ℝ)) (a r) := by
  let z := (θ:ℝ)*(K:ℝ)^((m:ℝ)⁻¹)
  have hz : 0 < z := by dsimp [z]; positivity
  have hzpow : z^m = (K:ℝ)*(θ:ℝ)^m := by
    rw [show z = _ from rfl, mul_pow, Real.rpow_inv_natCast_pow (Nat.cast_nonneg K) hm.ne']
    ring
  have heq : (m:ℝ)*z/((m:ℝ)+2) =
      (m:ℝ)/((m:ℝ)+2)*θ*(K:ℝ)^((m:ℝ)⁻¹) := by dsimp [z]; ring
  simpa only [heq] using eventual_packet_optimum hK w hw hv hθ hz hzpow hδ

/-- From the nonzero-minor log bound (8), the finite costs and (10) to (11).
The log determinant and each cost are universally quantified so this statement
applies to every nonzero minor and every minimizing nonzero selection; it does
not assume a packing or limiting inequality.  Here `E` is the denominator
estimate `log D_H / H ≤ E`; the rounding contribution is `1/wmin`. -/
theorem eventual_minor_eq11 {m K : ℕ} (hm : 0 < m) (hK : 0 < K)
    (w : Fin m → ℚ) (hw : ∀ i, 0 < w i) {v θ : ℚ} (hv : 0 < v) (hθ : 0 < θ)
    {E wmin δ : ℝ} (hwmin : 0 < wmin) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop,
      ∀ a : Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H → Fin m → ℕ,
      Function.Injective (fun r => (r.2.val 0, a r)) →
      let M : ℝ := Fintype.card (Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H)
      ∀ ell den col row fac : ℝ,
      -M*den-col+row+fac ≤ ell → col ≤ M*H →
      (∑ r, cost (fun i => (w i:ℝ)) (a r)) - M*H/wmin ≤ row+fac →
      den ≤ H*E →
      -1+(m:ℝ)/((m:ℝ)+2)*θ*(K:ℝ)^((m:ℝ)⁻¹)-E-1/wmin-δ ≤ ell/(M*H) := by
  filter_upwards [eventual_packing_eq10 hm hK w hw hv hθ hδ,
    eventually_gt_atTop (0:ℝ)] with H hpack hp
  intro a ha
  dsimp only
  intro ell den col row fac hdet hcol hrow hden
  let M : ℝ := Fintype.card (Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H)
  let d := (m:ℝ)/((m:ℝ)+2)*θ*(K:ℝ)^((m:ℝ)⁻¹)
  let total := ∑ r, cost (fun i => (w i:ℝ)) (a r)
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hθ' : 0 < (θ:ℝ) := by exact_mod_cast hθ
  have hw' : ∀ i, 0 < (w i:ℝ) := fun i => by exact_mod_cast hw i
  have hwQ : ∀ i, 0 < rowQ v θ w i :=
    Fin.cases hv (fun i => div_pos (hw i) hθ)
  have hweights (i : Fin (m+1)) :
      0 < (Fin.cons (v:ℝ) (fun j => (w j:ℝ)/(θ:ℝ)) : Fin (m+1) → ℝ) i := by
    rw [← cast_rowQ]
    change (0:ℝ) < ((rowQ v θ w i : ℚ) : ℝ)
    exact_mod_cast hwQ i
  have hne : Nonempty (Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H) := by
    refine ⟨⟨fun _ => 0, (mem_strictWeightedSimplex hweights).mpr ?_⟩⟩
    simpa using hp
  have hM : 0 < M := by
    have hI : Nonempty (Fin K × Packet (v:ℝ) (θ:ℝ) (fun i => (w i:ℝ)) H) :=
      ⟨⟨⟨0,hK⟩, Classical.choice hne⟩⟩
    dsimp only [M]
    exact_mod_cast Fintype.card_pos_iff.mpr hI
  have he : -1+total/(M*H)-E-1/wmin ≤ ell/(M*H) :=
    scale_arithmetic_lower hM hp hwmin hdet hcol hrow hden
  have hb : d-δ ≤ total/(M*H) := by
    apply (le_div_iff₀ (mul_pos hM hp)).mpr
    rw [mul_comm (d-δ) (M*H)]
    exact hpack a ha
  change -1+d-E-1/wmin-δ ≤ ell/(M*H)
  linarith only [he,hb]

end AugmentedSimplex

end
end FixedBase.Packing

#print axioms FixedBase.Packing.power_rounding_sum
#print axioms FixedBase.Packing.eventual_packing_eq10
#print axioms FixedBase.Packing.eventual_minor_eq11
