import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedNormalizedCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Exact full transfer composition with the actual fixed endpoint operations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)

def layerStripStateArguments (A : ℝ) (left : Bool) (x : Space a) (z : ℝ) : LayerPoint S :=
  (layerEquiv S.left.count S.right.count S.ordinaryDimension).symm (layerStripParameters C A left x z)

def layerLeftOperationArguments (A : ℝ) (x : Space a) : LayerPoint S :=
  layerStripStateArguments C A true x (C.layout x).2.2.2.1

theorem layerLeftOperationArguments_original (A : ℝ) (x : Space a) (hx : x ∈ K.domain) :
    layerLeftOperationArguments C A x = layerStripOrdinaryArguments C A true x := by
  have hi : K.solution x 0 = (C.layout x).2.2.2.1 :=
    (K.solution_initial x hx).trans (C.input_identity x hx)
  change _ = (layerEquiv S.left.count S.right.count S.ordinaryDimension).symm
    (layerStripParameters C A true x (K.solution x (layerStripTime A true (C.layout x).1⁻¹ 0)))
  simp only [layerStripTime, ite_true, mul_zero, hi]
  rfl

variable {η : Space S.ordinaryDimension} {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η W V)
  (Q : LayerRectifiedSource R)

def layerRectifiedCompositeArguments (v A : ℝ) (L : BoundedAnalyticOperation
    (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) (x : Space a) : LayerPoint R.spec :=
  (layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)).symm
    ((C.layout x).1 - 2 * A, layerProfiles S.left A 1 (C.layout x).2.1,
      layerProfiles S.right A 1 (C.layout x).2.2.1,
      L.value (layerLeftOperationArguments C A x) - S.base.stateCenter - v,
      layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1))

def layerRectifiedCompositeMiddle (Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ)
    (v A : ℝ) (L : BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) (x : Space a) : ℝ :=
  Φ ((((C.layout x).2.2.2.2, A / (C.layout x).1),
    v + Q.room.kernel.transfer (layerRectifiedCompositeArguments C R v A L x)), 1) + S.base.stateCenter

def layerRectifiedCompositeTransfer (Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ)
    (v A : ℝ) (op : Bool → BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) (x : Space a) : ℝ :=
  (op false).value (layerStripStateArguments C A false x
    (layerRectifiedCompositeMiddle C R Q Φ v A (op true) x))

/-- Both ordinary endpoint operations and the transfer of the same middle
source reconstruct the original full transfer. The intermediate source
input is the actual left operation, and its output enters the forward
right operation. Source: 10-terminal.tex:846–945; 11-counting.tex:724–778. -/
theorem layer_rectified_endpoint_composition (Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ)
    (v A : ℝ) (op : Bool → BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (x : Space a) (hx : x ∈ K.domain)
    (hleft : (op true).value (layerStripOrdinaryArguments C A true x) =
      K.solution x (layerStripTime A true (C.layout x).1⁻¹ 1))
    (hright : (op false).value (layerStripOrdinaryArguments C A false x) =
      K.solution x (layerStripTime A false (C.layout x).1⁻¹ 1))
    (hmiddle : Φ ((((C.layout x).2.2.2.2, A / (C.layout x).1),
      v + Q.room.kernel.transfer (layerRectifiedArguments C R v A x)), 1) + S.base.stateCenter =
        K.solution x (1 - A / (C.layout x).1)) :
    K.transfer x = layerRectifiedCompositeTransfer C R Q Φ v A op x := by
  have hL : (op true).value (layerLeftOperationArguments C A x) = K.solution x (A / (C.layout x).1) := by
    rw [layerLeftOperationArguments_original C A x hx, hleft]
    simp only [layerStripTime, ite_true, mul_one, div_eq_mul_inv]
  have hargs : layerRectifiedCompositeArguments C R v A (op true) x = layerRectifiedArguments C R v A x := by
    unfold layerRectifiedCompositeArguments layerRectifiedArguments
    rw [hL]
  have hm : layerRectifiedCompositeMiddle C R Q Φ v A (op true) x = K.solution x (1 - A / (C.layout x).1) := by
    unfold layerRectifiedCompositeMiddle
    rw [hargs]
    exact hmiddle
  have hR : layerStripStateArguments C A false x (layerRectifiedCompositeMiddle C R Q Φ v A (op true) x) =
      layerStripOrdinaryArguments C A false x := by
    unfold layerStripStateArguments layerStripOrdinaryArguments layerStripOriginalParameters
    rw [hm]
    simp only [layerStripTime, Bool.false_eq_true, ite_false, sub_zero, mul_one, div_eq_mul_inv]
  rw [K.transfer_identity x hx]
  unfold layerRectifiedCompositeTransfer
  rw [hR, hright]
  simp only [layerStripTime, Bool.false_eq_true, ite_false, sub_self, mul_zero, sub_zero]

end Hilbert16.RawPackets
