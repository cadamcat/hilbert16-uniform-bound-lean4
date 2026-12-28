import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseEndpointOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerSourceEndpointLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Ordinary endpoint composition on the original open layer domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)
  {η : Space S.ordinaryDimension} {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η W V)
  (Q : LayerRectifiedSource R)

def layerRectifiedEndpointArguments (v A : ℝ) (x : Space a) : Space (S.ordinaryDimension + 2) :=
  Fin.cons (Q.room.kernel.transfer (layerRectifiedArguments C R v A x))
    (layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1))

def layerRectifiedOrdinaryMiddle (v A : ℝ)
    (L : BoundedAnalyticOperation (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (B : BoundedAnalyticOperation (S.ordinaryDimension + 2)) (x : Space a) : ℝ :=
  B.value (Fin.cons (Q.room.kernel.transfer (layerRectifiedCompositeArguments C R v A L x))
    (layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1)))

def layerRectifiedOrdinaryTransfer (v A : ℝ)
    (op : Bool → BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (B : BoundedAnalyticOperation (S.ordinaryDimension + 2)) (x : Space a) : ℝ :=
  (op false).value (layerStripStateArguments C A false x
    (layerRectifiedOrdinaryMiddle C R Q v A (op true) B x))

def layerRectifiedOrdinaryDomain (v A : ℝ)
    (op : Bool → BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (B : BoundedAnalyticOperation (S.ordinaryDimension + 2)) : Set (Space a) :=
  layerRectifiedCompositeDomain C R Q v A op ∩
    (layerRectifiedEndpointArguments C R Q v A) ⁻¹' ball B.center B.radius

theorem layer_rectified_endpoint_arguments_analytic (v A : ℝ) (hA : 0 < A) :
    AnalyticOnNhd ℝ (layerRectifiedEndpointArguments C R Q v A)
      (layerRectifiedCommonDomain C R Q v A) := by
  intro x hx
  have hargs := layer_rectified_arguments_analytic C R v A hA x hx.1
  have hz := (Q.room.kernel.transfer_analytic _ hx.2).comp hargs
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have hη := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hqp := C.threshold_positive.trans ((C.admitted x).mp hx.1.1).1
  have hδ : AnalyticAt ℝ (fun x => A / (C.layout x).1) x := analyticAt_const.div hq hqp.ne'
  apply AnalyticAt.pi
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact hz
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact hδ
    · exact ((ContinuousLinearMap.proj j : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp hη

theorem layerRectifiedOrdinaryDomain_open (v A : ℝ) (hA : 0 < A)
    (op : Bool → BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (B : BoundedAnalyticOperation (S.ordinaryDimension + 2)) :
    IsOpen (layerRectifiedOrdinaryDomain C R Q v A op B) := by
  have ha := (layer_rectified_endpoint_arguments_analytic C R Q v A hA).mono
    (show layerRectifiedCompositeDomain C R Q v A op ⊆ layerRectifiedCommonDomain C R Q v A
      from fun _ hx => hx.1.1)
  exact ha.continuousOn.isOpen_inter_preimage
    (layerRectifiedCompositeDomain_open C R Q v A hA op) isOpen_ball

/-- On the actual left-operation room, its constructed source arguments
are the original middle arguments. Source: 10-terminal.tex:890–945. -/
theorem layer_rectified_composite_arguments_original (v A : ℝ)
    (L : BoundedAnalyticOperation (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (x : Space a) (hx : x ∈ K.domain)
    (hleft : L.value (layerStripOrdinaryArguments C A true x) =
      K.solution x (layerStripTime A true (C.layout x).1⁻¹ 1)) :
    layerRectifiedCompositeArguments C R v A L x = layerRectifiedArguments C R v A x := by
  have hL : L.value (layerLeftOperationArguments C A x) = K.solution x (A / (C.layout x).1) := by
    rw [layerLeftOperationArguments_original C A x hx, hleft]
    simp only [layerStripTime, ite_true, mul_one, div_eq_mul_inv]
  unfold layerRectifiedCompositeArguments layerRectifiedArguments
  rw [hL]

/-- The ordinary base endpoint and both actual strip operations give the
same full transfer, retaining exact identities for their argument tuples.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–945. -/
theorem layer_rectified_ordinary_composition (v A : ℝ)
    (op : Bool → BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (B : BoundedAnalyticOperation (S.ordinaryDimension + 2))
    (Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ)
    (hB : ∀ x, B.value x = Φ (layerBaseEndpointPoint S v x) + S.base.stateCenter)
    (x : Space a) (hx : x ∈ K.domain)
    (hleft : (op true).value (layerStripOrdinaryArguments C A true x) =
      K.solution x (layerStripTime A true (C.layout x).1⁻¹ 1))
    (hright : (op false).value (layerStripOrdinaryArguments C A false x) =
      K.solution x (layerStripTime A false (C.layout x).1⁻¹ 1))
    (hmiddle : Φ ((((C.layout x).2.2.2.2, A / (C.layout x).1),
      v + Q.room.kernel.transfer (layerRectifiedArguments C R v A x)), 1) + S.base.stateCenter =
        K.solution x (1 - A / (C.layout x).1)) :
    layerRectifiedCompositeArguments C R v A (op true) x = layerRectifiedArguments C R v A x ∧
      layerRectifiedOrdinaryMiddle C R Q v A (op true) B x =
        B.value (layerRectifiedEndpointArguments C R Q v A x) ∧
      layerStripStateArguments C A false x
        (layerRectifiedOrdinaryMiddle C R Q v A (op true) B x) =
          layerStripOrdinaryArguments C A false x ∧
      K.transfer x = layerRectifiedOrdinaryTransfer C R Q v A op B x := by
  have hargs := layer_rectified_composite_arguments_original C R v A (op true) x hx hleft
  have hbase : layerRectifiedOrdinaryMiddle C R Q v A (op true) B x =
      B.value (layerRectifiedEndpointArguments C R Q v A x) := by
    unfold layerRectifiedOrdinaryMiddle layerRectifiedEndpointArguments
    rw [hargs]
  have hm : layerRectifiedOrdinaryMiddle C R Q v A (op true) B x =
      K.solution x (1 - A / (C.layout x).1) := by
    rw [hbase, hB]
    exact hmiddle
  have hrightargs : layerStripStateArguments C A false x
      (layerRectifiedOrdinaryMiddle C R Q v A (op true) B x) =
        layerStripOrdinaryArguments C A false x := by
    unfold layerStripStateArguments layerStripOrdinaryArguments layerStripOriginalParameters
    rw [hm]
    simp only [layerStripTime, Bool.false_eq_true, ite_false, sub_zero, mul_one, div_eq_mul_inv]
  refine ⟨hargs, hbase, hrightargs, ?_⟩
  rw [K.transfer_identity x hx]
  unfold layerRectifiedOrdinaryTransfer
  rw [hrightargs, hright]
  simp only [layerStripTime, Bool.false_eq_true, ite_false, sub_self, mul_zero, sub_zero]

end Hilbert16.RawPackets
