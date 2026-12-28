import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.StartComparison
/-! # Exact logarithmic derivative of the prescribed width

Before correction the logarithm is the sum of an affine ordinary
remainder and a linear combination of the real scales, with a
common minus sign. Differentiate on the current open real domain.
Source: `05-elimination.tex:103–135,138–155,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Promotion

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
  (p : Promotion n m k) (P : RealPacketField T F (n + 1) b)
  (base : Fin d → Space ((n + 1) + k) → ℝ)
  {x : Space ((n + 1) + k)} (hx : x ∈ P.core.realDomain)

include hx

theorem log_width :
    Real.log ((p.width.formula.eval base P.scale) x) =
      -(p.constant + ∑ j, p.remainder j * x (Fin.castAdd k j)) +
      -(∑ i, p.exponent i * P.core.realScaleFunction x i) := by
  simp only [width, Width.formula, PacketFormula.eval, FloorPlan.logUnit_value,
    RealPacketField.scale_eq_real P x hx, ← Real.exp_add, Real.log_exp]

theorem log_partial (v : Space ((n + 1) + k)) :
    fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale) x v =
      -(∑ j, p.remainder j * v (Fin.castAdd k j)) +
      -(∑ i, p.exponent i * Target.scalePartial P.core x v i) := by
  have eq : Real.log ∘ p.width.formula.eval base P.scale =ᶠ[𝓝 x]
      fun y => -(p.constant + ∑ j, p.remainder j * y (Fin.castAdd k j)) +
        -(∑ i, p.exponent i * P.core.realScaleFunction y i) := by
    filter_upwards [P.core.realDomain_open.mem_nhds hx] with y hy
    exact p.log_width P base hy
  have small := weighted_partial p.remainder
    (fun j (y : Space ((n + 1) + k)) => y (Fin.castAdd k j))
    (fun j => differentiableAt_apply _ x)
  have scales := weighted_partial p.exponent (fun j y => P.core.realScaleFunction y j)
    (differentiableAt_pi.mp (P.core.realScale_analytic x hx).differentiableAt)
  have diff := ((small.const_add p.constant).neg.add scales.neg).congr_of_eventuallyEq eq
  rw [diff.fderiv]
  simp only [Target.scalePartial, add_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul,
    (hasFDerivAt_apply (𝕜 := ℝ) _ x).fderiv, ContinuousLinearMap.proj_apply]

theorem log_ordinary (j : Fin (n + 1)) :
    fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale) x (Pi.single (Fin.castAdd k j) 1) =
      -p.remainder j + -(∑ i, p.exponent i *
        Target.scalePartial P.core x (Pi.single (Fin.castAdd k j) 1) i) := by
  rw [p.log_partial P base hx, Finset.sum_eq_single j]
  · simp
  · intro l _ ne
    rw [Pi.single_eq_of_ne (by simpa using ne), mul_zero]
  · simp

theorem log_free (j : Fin k) :
    fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale) x (Pi.single (Fin.natAdd (n + 1) j) 1) =
      -(∑ i, p.exponent i *
        Target.scalePartial P.core x (Pi.single (Fin.natAdd (n + 1) j) 1) i) := by
  rw [p.log_partial P base hx]
  have zero (i : Fin (n + 1)) :
      (Pi.single (Fin.natAdd (n + 1) j) 1 : Space ((n + 1) + k)) (Fin.castAdd k i) = 0 :=
    Pi.single_eq_of_ne (by simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega) _
  simp only [zero, mul_zero, Finset.sum_const_zero, neg_zero, zero_add]

#print axioms log_width
#print axioms log_partial
#print axioms log_ordinary
#print axioms log_free

end Hilbert16.CleanRoom.Promotion
