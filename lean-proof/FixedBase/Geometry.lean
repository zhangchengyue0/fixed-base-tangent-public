import FixedBase.GeometryStatement
import QuadraticPi.PAUniformInterpolation

namespace FixedBase

theorem exists_cofinalWitness_of_not_bound {b : ℕ} (hb : 2 ≤ b)
    (h : ¬ PowerNumeratorBound b) : ∃ v : Witness b, v.cofinal :=
  exists_cofinalWitness_of_not_bound_of_pa QuadraticPi.PAWeightGeometry.separatedWeightPA hb h

end FixedBase
