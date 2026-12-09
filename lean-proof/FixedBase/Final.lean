import FixedBase.Conclusion
import FixedBase.Geometry
import FixedBase.ExponentCriterion
import FixedBase.FinitePairs
import FixedBase.Tangent

namespace FixedBase
open Filter

theorem powerNumeratorBound (b : ℕ) (hb : 2 ≤ b) : PowerNumeratorBound b :=
  powerNumeratorBound_from_geometry hb (exists_cofinalWitness_of_not_bound hb)

theorem finite_power_approximation_pairs (b : ℕ) (hb : 2 ≤ b) (ν : ℝ) (hν : 1 < ν) :
    (powerApproximationPairs b ν).Finite :=
  finite_pairs_of_powerNumeratorBound hb (powerNumeratorBound b hb) ν hν

theorem eventually_distance_two_div_pi (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (b : ℝ)^(-(n : ℝ)*ε) ≤
      intDistance ((b : ℝ)^n*(2/Real.pi)) :=
  distance_of_powerNumeratorBound hb (powerNumeratorBound b hb) ε hε

theorem eventually_strict_distance_two_div_pi (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (b : ℝ)^(-(n : ℝ)*ε) <
      intDistance ((b : ℝ)^n*(2/Real.pi)) :=
  eventually_strict_of_distance hb (eventually_distance_two_div_pi b hb) ε hε

theorem exponentSpectrum_two_div_pi (b : ℕ) (hb : 2 ≤ b) :
    exponentSpectrum b (2 / Real.pi) = {0} :=
  exponentSpectrum_eq_singleton_of_distance (eventually_distance_two_div_pi b hb)

/-- For each fixed integer base (written as a natural number ≥ 2), the
restricted exponent of 2/π is exactly zero. -/
theorem vb_two_div_pi (b : ℕ) (hb : 2 ≤ b) : vb b (2 / Real.pi) = 0 :=
  vb_zero_from_geometry hb (exists_cofinalWitness_of_not_bound hb)

theorem vbExtended_two_div_pi (b : ℕ) (hb : 2 ≤ b) : vbExtended b (2 / Real.pi) = 0 :=
  (vbExtended_eq_zero_iff_distance b _).2 (eventually_distance_two_div_pi b hb)

theorem tangent_limit (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ => |Real.tan ((b : ℝ)^n)| / (b : ℝ)^n) atTop (nhds 0) :=
  tangent_limit_of_powerNumeratorBound hb (powerNumeratorBound b hb)

end FixedBase

#print FixedBase.vb
#print FixedBase.intDistance
#check @FixedBase.vb_two_div_pi
#print axioms FixedBase.vb_two_div_pi
