import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.TangentProjection
import Hilbert16.CleanRoom.ThicknessAssembly
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessPermutation
import Hilbert16.CleanRoom.ThicknessReference
/-! # The transverse derivative on the completed layout

Differentiate the thickness equation with every dependence through
the actual map to the start chart. The derivative of the strict
width power acts on that full tangent. Once multiplied by the
bounded parameter, its contribution is at most the tangent norm.
Source: `05-elimination.tex:120–135,319–352,378–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r} {p : CommonInputs D E R.mode.fresh}
  {time : ℕ → ℕ} {u : ℝ} {fresh : Fin E.n} {i : ℕ} {x : Space (X.n + e)}

def widthPower (R : LiftRequest X I L) (y : Space (I.n + I.k)) :=
  R.width.current I y ^ R.mode.power

theorem ThicknessEquation.on_layout (eq : R.ThicknessEquation V.earlier u time fresh)
    (thick : R.mode.fresh = 1) (perm : M.perm = thicknessOrder thick p)
    (inside : x ∈ M.domain i) :
    V.atStart (M.assemble i x) R.augmented.transverseIndex =
      R.widthPower (V.atStart (M.assemble i x)) * R.parameter x := by
  have read := eq.2.2 (M.assemble i x) inside
  have value : M.assemble i x (Fin.castAdd E.k fresh) = R.parameter x := by
    have h := thickness_assemble_parameter thick perm eq.1 i
      (R.lowerVariables x) (R.parameter x) (unknownBlock x)
    rwa [R.withParameter_recovers] at h
  rw [value] at read
  exact read

theorem ThicknessEquation.tangent (eq : R.ThicknessEquation V.earlier u time fresh)
    (thick : R.mode.fresh = 1) (perm : M.perm = thicknessOrder thick p)
    (inside : x ∈ M.domain i)
    (smooth : DifferentiableAt ℝ R.widthPower (V.atStart (M.assemble i x)))
    (v : Space (X.n + e)) :
    M.tangent i x v R.augmented.transverseIndex =
      R.widthPower (V.atStart (M.assemble i x)) * R.parameter v +
      R.parameter x * fderiv ℝ R.widthPower (V.atStart (M.assemble i x)) (M.tangent i x v) := by
  let slot : Space (I.n + I.k) →L[ℝ] ℝ := ContinuousLinearMap.proj R.augmented.transverseIndex
  let param : Space (X.n + e) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (Fin.castAdd e (Fin.cast R.center.1.symm (Fin.last Y.n)))
  have left := slot.hasFDerivAt.comp x (M.has_tangent inside)
  have right := (smooth.hasFDerivAt.comp x (M.has_tangent inside)).mul param.hasFDerivAt
  have same : slot ∘ V.atStart ∘ M.assemble i =ᶠ[𝓝 x]
      (R.widthPower ∘ V.atStart ∘ M.assemble i) * ⇑param := by
    filter_upwards [(M.domain_open i).mem_nhds inside] with y hy
    exact eq.on_layout thick perm hy
  exact DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq same)) v

theorem ThicknessEquation.response (eq : R.ThicknessEquation V.earlier u time fresh)
    (thick : R.mode.fresh = 1) (perm : M.perm = thicknessOrder thick p)
    (retain : V.retention = R.retention) (inside : x ∈ M.domain i)
    (smooth : DifferentiableAt ℝ R.widthPower (V.atStart (M.assemble i x)))
    (feedback : |R.parameter x| * ‖fderiv ℝ R.widthPower (V.atStart (M.assemble i x))‖ ≤ 1)
    {s : ℝ} (width : s ≤ 2 * |R.widthPower (V.atStart (M.assemble i x))|)
    (v : Space (X.n + e)) :
    s * |R.parameter v| ≤ 2 * (‖fderiv ℝ (M.square i) x v‖ + ‖M.tangent i x v‖) := by
  let w := R.widthPower (V.atStart (M.assemble i x))
  let D := fderiv ℝ R.widthPower (V.atStart (M.assemble i x))
  let h := M.tangent i x v
  have small : |R.parameter x * D h| ≤ ‖h‖ := by
    rw [abs_mul, ← Real.norm_eq_abs (D h)]
    exact (mul_le_mul_of_nonneg_left (D.le_opNorm h) (abs_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) feedback)
  have main : |h R.augmented.transverseIndex| ≤ ‖fderiv ℝ (M.square i) x v‖ := by
    unfold h
    rw [square_tangent_transverse retain inside, ← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  have identity : w * R.parameter v = h R.augmented.transverseIndex - R.parameter x * D h :=
    eq_sub_of_add_eq (eq.tangent thick perm inside smooth v).symm
  refine (mul_le_mul_of_nonneg_right width (abs_nonneg _)).trans ?_
  rw [mul_assoc, ← abs_mul, identity]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add main small)) (by norm_num)

#print axioms ThicknessEquation.on_layout
#print axioms ThicknessEquation.tangent
#print axioms ThicknessEquation.response

end Hilbert16.CleanRoom.LiftRequest
