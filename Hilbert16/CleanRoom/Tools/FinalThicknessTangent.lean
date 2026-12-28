import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparedTangent
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.ThicknessDrop
/-! # The tangent comparison on the final corrected layout

The comparison at the last chronological position is stated on a
ball after freezing the original free inputs. The layout assembly
already holds exactly those inputs fixed. Thus the differentiated
comparison restricts directly to the independent source variables.
Source: `05-elimination.tex:319–352,425–435,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r}
  {p : CommonInputs D E R.mode.fresh} {proj : CommonInputs J I 1}
  {i t : ℕ} {z : Space (X.n + e)} {δ : ℝ}

/-- The layout assembly already lies in the frozen slice of its
actual completed input. -/
theorem assembly_freeze (hits : V.Hits) (a : ℕ) (u : Space (X.n+e)) :
    V.freezeAt E (E.anchors.point a) (M.assemble a u) = M.assemble a u := by
  let self : E.Earlier E := Or.inl rfl
  have center : V.hitAt E self a = E.anchors.point a := by
    rw [Segment.hitAt,Endpoint.inputAt_refl self]
    rfl
  have fixed : M.assemble a u ∈ frozenSlice (fun j => Fin.cast V.sameFree (V.retention.free j)) (V.hitAt E self) a := by
    intro j
    have read := M.assemble_free a u (M.anchor a) j
    change M.assemble a u (Fin.natAdd E.n (V.oldFree j)) = V.hitAt E self a (Fin.natAdd E.n (V.oldFree j))
    rw [center,← M.assemble_anchor hits a]
    exact read
  rw [← V.hitSlice_eq self V.sameFree a] at fixed
  rw [← center]
  exact fixed

/-- The derivative of the final vector comparison is a bound for
all the actual layout tangent readings, even after moving within
the fixed power ball. -/
theorem tangent_of_final_comparison (hits : V.Hits) (low : ∀ i, (proj.ordinary i).val = i.val)
    (assemble : ∀ u, p.project (M.assemble i u) = L.assemble t (R.dropParameter u))
    (inside : z ∈ M.domain i) (there : R.dropParameter z ∈ L.domain t)
    (bound : let f := fun u => proj.project (V.atStart (V.freezeAt E (E.anchors.point i) u)) -
      C.atStart (p.project (V.freezeAt E (E.anchors.point i) u))
      ‖iteratedFDeriv ℝ 1 f (M.assemble i z)‖ ≤ δ) :
    ∀ v j, |M.tangent i z v (R.ambientSlot j) -
      L.tangent t (R.dropParameter z) (R.dropParameter v) j| ≤ δ * ‖v‖ := by
  let fr := V.freezeAt E (E.anchors.point i)
  let f := fun u => proj.project (V.atStart (fr u)) - C.atStart (p.project (fr u))
  let Q := select proj.ordinary (Fin.cast proj.free.symm)
  let P := select p.ordinary (Fin.cast p.free.symm)
  have fix := assembly_freeze (M := M) hits i z
  have pRead : p.project = P := funext p.project_eq_select
  have qRead : proj.project = Q := funext proj.project_eq_select
  have diffFreeze : DifferentiableAt ℝ fr (M.assemble i z) := by
    rw [show fr = fun u => V.freezeAt E (E.anchors.point i) 0 + V.freezeLinear E u from funext (V.freezeAt_affine E (E.anchors.point i))]
    exact ((V.freezeLinear E).hasFDerivAt.const_add _).differentiableAt
  have vDiff : DifferentiableAt ℝ V.atStart (fr (M.assemble i z)) := by
    rw [show fr (M.assemble i z) = M.assemble i z from fix]
    exact (V.earlier.analytic_input _ inside).differentiableAt
  have cDiff : DifferentiableAt ℝ C.atStart (p.project (fr (M.assemble i z))) := by
    rw [show fr (M.assemble i z) = M.assemble i z from fix,assemble]
    exact (C.earlier.analytic_input _ there).differentiableAt
  have fDiff : DifferentiableAt ℝ f (M.assemble i z) := by
    change DifferentiableAt ℝ (fun u => proj.project (V.atStart (fr u)) - C.atStart (p.project (fr u))) _
    rw [pRead] at cDiff
    rw [qRead,pRead]
    have pDiff : DifferentiableAt ℝ P (fr (M.assemble i z)) := P.differentiableAt
    have pComp := pDiff.comp (M.assemble i z) diffFreeze
    exact (Q.differentiableAt.comp _ (vDiff.comp _ diffFreeze)).sub
      (cDiff.comp (M.assemble i z) pComp)
  have asmDer : HasFDerivAt (M.assemble i) M.assembleLinear z := by
    rw [funext (M.assemble_affine i)]
    exact M.assembleLinear.hasFDerivAt.const_add _
  have comparison : f ∘ M.assemble i = fun u => Q (V.atStart (M.assemble i u)) -
      C.atStart (L.assemble t (R.dropParameter u)) := by
    funext u
    change proj.project (V.atStart (fr (M.assemble i u))) - C.atStart (p.project (fr (M.assemble i u))) = _
    rw [show fr (M.assemble i u) = M.assemble i u from assembly_freeze (M := M) hits i u,assemble,qRead]
  have derivative := (Q.hasFDerivAt.comp z (M.has_tangent inside)).sub
    ((L.has_tangent there).comp z R.dropParameter.hasFDerivAt)
  change HasFDerivAt (fun u => Q (V.atStart (M.assemble i u)) - C.atStart (L.assemble t (R.dropParameter u))) _ z at derivative
  have all : ‖fderiv ℝ (f ∘ M.assemble i) z‖ ≤ δ := by
    have norm := (fDiff.hasFDerivAt.comp z asmDer).fderiv
    rw [norm]
    refine (opNorm_comp_le _ _).trans ?_
    have hb : ‖fderiv ℝ f (M.assemble i z)‖ ≤ δ := by
      rw [← norm_iteratedFDeriv_one]
      exact bound
    exact (mul_le_of_le_one_right (norm_nonneg _) M.assembleLinear_norm).trans hb
  intro v j
  have est := (norm_le_pi_norm ((fderiv ℝ (f ∘ M.assemble i) z) v) j).trans
    (((fderiv ℝ (f ∘ M.assemble i) z).le_opNorm v).trans (mul_le_mul_of_nonneg_right all (norm_nonneg _)))
  rw [comparison,derivative.fderiv,Real.norm_eq_abs] at est
  change |Q (M.tangent i z v) j - L.tangent t (R.dropParameter z) (R.dropParameter v) j| ≤ _ at est
  rw [← show proj.project (M.tangent i z v) j = Q (M.tangent i z v) j from congrFun (congrFun qRead _) _,R.project_ambientSlot low] at est
  exact est

#print axioms assembly_freeze
#print axioms tangent_of_final_comparison

end Hilbert16.CleanRoom.LiftRequest
