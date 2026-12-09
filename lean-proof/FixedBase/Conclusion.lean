import FixedBase.Lower
import FixedBase.Upper

namespace FixedBase
open Filter
open scoped Topology

theorem Witness.not_cofinal {b : ℕ} (v : Witness b) (hb : 2 ≤ b) : ¬v.cofinal := by
  intro hcof
  let ε := (v.mainMin - (1 - v.D + (v.Ed + v.Ea))) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr v.gap_concrete) (by norm_num)
  have hboth := (v.lower hb hε).and (v.upper hε)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hboth
  obtain ⟨H, hH, sel, hn⟩ := hcof ⌈R⌉₊
  have hHR : R ≤ (H : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast hH)
  obtain ⟨lo, hi⟩ := hR (H : ℝ) hHR
  have bad := (lo sel hn).trans (hi sel hn)
  dsimp [ε] at bad
  linarith only [bad, v.gap_concrete]

/-- Closure of the non-geometric part of the proof. -/
theorem powerNumeratorBound_from_geometry {b : ℕ} (hb : 2 ≤ b)
    (geom : ¬PowerNumeratorBound b → ∃ v : Witness b, v.cofinal) :
    PowerNumeratorBound b := by
  by_contra h
  obtain ⟨v, hv⟩ := geom h
  exact v.not_cofinal hb hv

theorem vb_zero_from_geometry {b : ℕ} (hb : 2 ≤ b)
    (geom : ¬PowerNumeratorBound b → ∃ v : Witness b, v.cofinal) :
    vb b (2/Real.pi) = 0 :=
  vb_two_div_pi_of_powerNumeratorBound hb (powerNumeratorBound_from_geometry hb geom)

end FixedBase
