import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The width derivative before consuming the residual

At each admitted point the width is the exponential of a linear
combination of actual logarithmic scales and an affine ordinary
remainder. Its derivative is the width multiplied by the derivative
of that logarithm. Source: `05-elimination.tex:103–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W : Endpoint source} (R : FloorPlan W)
  {Y : Fin (W.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

set_option backward.isDefEq.respectTransparency false in
/-- Differentiate the actual smooth width in any independent direction. -/
theorem width_partial {c : ℝ} {a : Space R.extension.ordinaryCount}
    (rem : R.remainder = some (c,a)) {x : Space (R.extension.ordinaryCount+R.extension.freeCount)}
    (inside : x ∈ (Y 0).core.realDomain) (v : Space (R.extension.ordinaryCount+R.extension.freeCount)) :
    0 < R.width.current H.endpoint x ∧
      |fderiv ℝ (R.width.current H.endpoint) x v| = R.width.current H.endpoint x *
        |(∑ j, a j * v (Fin.castAdd R.extension.freeCount j)) +
          ∑ i, R.exponent i * Target.scalePartial (Y 0).core x v i| := by
  let logWidth (y : Space (R.extension.ordinaryCount+R.extension.freeCount)) :=
    -(c+∑ j, a j * y (Fin.castAdd R.extension.freeCount j)) -
      ∑ i, R.exponent i * (Y 0).core.realScaleFunction y i
  have eq : R.width.current H.endpoint =ᶠ[𝓝 x] fun y => Real.exp (logWidth y) := by
    filter_upwards [(Y 0).core.realDomain_open.mem_nhds inside] with y hy
    change R.width.formula.eval (fun j => (Y j).value) (Y 0).scale y = _
    simp only [FloorPlan.width,rem,Width.formula,PacketFormula.eval,logUnit_value,
      RealPacketField.scale_eq_real (Y 0) y hy,← Real.exp_add,logWidth,sub_eq_add_neg]
  have ordinary := weighted_partial a
    (fun j (y : Space (R.extension.ordinaryCount+R.extension.freeCount)) => y (Fin.castAdd R.extension.freeCount j))
    (fun j => differentiableAt_apply _ x)
  have scales := weighted_partial R.exponent (fun j y => (Y 0).core.realScaleFunction y j)
    (differentiableAt_pi.mp ((Y 0).core.realScale_analytic x inside).differentiableAt)
  let a' : Space (R.extension.ordinaryCount+R.extension.freeCount) →L[ℝ] ℝ :=
    ∑ j, a j • fderiv ℝ (fun y : Space (R.extension.ordinaryCount+R.extension.freeCount) =>
      y (Fin.castAdd R.extension.freeCount j)) x
  let β : Space (R.extension.ordinaryCount+R.extension.freeCount) →L[ℝ] ℝ :=
    ∑ i, R.exponent i • fderiv ℝ (fun y => (Y 0).core.realScaleFunction y i) x
  let D := Real.exp (logWidth x) • (-a' - β)
  have der : HasFDerivAt (R.width.current H.endpoint) D x :=
    (((ordinary.const_add c).neg.sub scales).exp).congr_of_eventuallyEq eq
  have value : R.width.current H.endpoint x = Real.exp (logWidth x) := eq.eq_of_nhds
  refine ⟨?_,?_⟩
  · exact value.symm ▸ Real.exp_pos _
  · calc
      |fderiv ℝ (R.width.current H.endpoint) x v| = |D v| :=
        congrArg abs (DFunLike.congr_fun der.fderiv v)
      _ = Real.exp (logWidth x) * |(∑ j, a j * v (Fin.castAdd R.extension.freeCount j)) +
          ∑ i, R.exponent i * Target.scalePartial (Y 0).core x v i| := by
        simp only [D,a',β,Target.scalePartial, ContinuousLinearMap.smul_apply, smul_eq_mul, sub_apply, neg_apply,
          sum_apply, (hasFDerivAt_apply (𝕜 := ℝ) _ x).fderiv, ContinuousLinearMap.proj_apply,
          abs_mul,abs_of_pos (Real.exp_pos _)]
        rw [sub_eq_add_neg,← neg_add,abs_neg]
      _ = _ := congrArg (· * _) value.symm

#print axioms width_partial

end Hilbert16.CleanRoom.FloorPlan
