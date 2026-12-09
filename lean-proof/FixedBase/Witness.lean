import FixedBase.Selection
import OAI.NumberTheory.PiExponent.Approximation.MatrixArithmetic

namespace FixedBase
open OAI.PiExponent
noncomputable section

/-- All data refer to one fixed base, one exponent, and one finite list of fractions. -/
structure Witness (b : ℕ) where
  ν : ℝ
  hν : 1 < ν
  shape : Parameters.Shape ν
  F : ℝ
  hF : 0 < F
  hFθ : 2 / shape.theta < F
  m : ℕ
  hm : 1 ≤ m
  w₀ : ℚ
  v₀ : ℚ
  hw : (w₀ : ℝ) = dimensionW shape.B m
  hv : (v₀ : ℝ) = dimensionV shape.theta shape.B shape.C m
  hw₀ : 0 < (w₀ : ℝ)
  hv₀ : 0 < (v₀ : ℝ)
  f : Fin m → Selection.BadFraction b ν
  k : Fin m
  hk : ∀ i, (f k).weight ≤ (f i).weight
  hkpos : 0 < ((f k).weight : ℝ)
  gap : Selection.eqThirteen shape F f ((f k).weight : ℝ)

namespace Witness
variable {b : ℕ} (v : Witness b)
def K := dimensionK v.shape.C v.m
def q (i : Fin v.m) := (v.f i).q
def p (i : Fin v.m) : ℤ := 2*(b : ℤ)^(v.f i).n
def θ : ℚ := v.shape.t ^ 2
def D := Parameters.packing v.shape.theta v.shape.C v.m
def wmin : ℝ := ((v.f v.k).weight : ℝ)
def Ed : ℝ := (4 * Real.log 2) * v.F * (v.m : ℝ) / v.v₀ +
  (4 * Real.log 2) * (∑ i : Fin v.m, 1 / MatrixArithmetic.logWeights v.q i) +
  1 / v.wmin
abbrev Row (H : ℝ) := InterpolationMatrix.Row v.K v.v₀ v.θ (MatrixArithmetic.logWeights v.q) H
abbrev Col (H : ℝ) := InterpolationMatrix.Column v.w₀ (MatrixArithmetic.logWeights v.q) H
def minor (H : ℝ) (sel : v.Row H → v.Col H) :=
  MatrixArithmetic.selectedMinor v.K v.w₀ v.v₀ v.θ v.F H v.p v.q sel
def cofinal : Prop := ∀ N : ℕ, ∃ H : ℕ, N ≤ H ∧
  ∃ sel : v.Row H → v.Col H, (v.minor H sel).det ≠ 0
theorem cast_θ : (v.θ : ℝ) = v.shape.theta := by simp [θ, Parameters.Shape.theta]
end Witness
end
end FixedBase
