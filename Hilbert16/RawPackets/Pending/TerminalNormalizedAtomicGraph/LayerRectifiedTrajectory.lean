import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedFieldIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # The actual middle arguments in the rectified trajectory coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ComplexExtension

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)
  {η₀ : Space S.ordinaryDimension} {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η₀ W V)
  (v A : ℝ) (x : Space a)

theorem layerRectifiedArguments_coordinates :
    let u : Space (1 + (S.left.count + (S.right.count + (1 + (S.ordinaryDimension + 1))))) := layerRectifiedArguments C R v A x
    layerRate S.left.count S.right.count (S.ordinaryDimension + 1) u = (C.layout x).1 - 2 * A ∧
    layerLeft S.left.count S.right.count (S.ordinaryDimension + 1) u = layerProfiles S.left A 1 (C.layout x).2.1 ∧
    layerRight S.left.count S.right.count (S.ordinaryDimension + 1) u = layerProfiles S.right A 1 (C.layout x).2.2.1 ∧
    layerInput S.left.count S.right.count (S.ordinaryDimension + 1) u = K.solution x (A / (C.layout x).1) - S.base.stateCenter - v ∧
    layerParam S.left.count S.right.count (S.ordinaryDimension + 1) u = layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1) := by
  have h := (layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)).apply_symm_apply
    ((C.layout x).1 - 2 * A, layerProfiles S.left A 1 (C.layout x).2.1,
      layerProfiles S.right A 1 (C.layout x).2.2.1,
      K.solution x (A / (C.layout x).1) - S.base.stateCenter - v,
      layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1))
  exact ⟨congrArg Prod.fst h, congrArg (fun w => w.2.1) h,
    congrArg (fun w => w.2.2.1) h, congrArg (fun w => w.2.2.2.1) h,
    congrArg (fun w => w.2.2.2.2) h⟩

theorem layerRectifiedArguments_slow (s z : ℝ) :
    LayerRectified.toSlow S (layerArgs R.spec (layerRectifiedArguments C R v A x) s z) =
      layerRectifiedPack S s z
        (layerProfiles S.left ((C.layout x).1 - 2 * A) s (layerProfiles S.left A 1 (C.layout x).2.1))
        (layerProfiles S.right ((C.layout x).1 - 2 * A) (1 - s)
          (layerProfiles S.right A 1 (C.layout x).2.2.1))
        (layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1)) := by
  obtain ⟨hq, he, hd, _, hη⟩ := layerRectifiedArguments_coordinates C R v A x
  change LayerRectified.toSlow S (LayerRectified.layerPack S s
    (layerProfiles S.left (layerRate S.left.count S.right.count (S.ordinaryDimension + 1) _)
      s (layerLeft S.left.count S.right.count (S.ordinaryDimension + 1) _))
    (layerProfiles S.right (layerRate S.left.count S.right.count (S.ordinaryDimension + 1) _)
      (1 - s) (layerRight S.left.count S.right.count (S.ordinaryDimension + 1) _)) z
    (layerParam S.left.count S.right.count (S.ordinaryDimension + 1) _)) = _
  rw [LayerRectified.toSlow_layerPack]
  change layerRectifiedPack S s z _ _ _ = _
  rw [hq, he, hd, hη]

/-- The actual new trajectory stays in the same real base-flow chart
at every slow time; both endpoint amplitudes remain independent.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layerRectifiedArguments_flow_mem (Q : LayerRectifiedSource R)
    (hx : layerRectifiedArguments C R v A x ∈ Q.room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    realIntoComplex (Fin.cons s
      (Fin.cons (Q.room.kernel.solution (layerRectifiedArguments C R v A x) s)
        (Fin.cons (A / (C.layout x).1) (C.layout x).2.2.2.2))) ∈ W := by
  have hm := (Q.trajectory_domain _ hx s hs).1
  rw [layerRectifiedFlowPoint_real, layerRectifiedArguments_slow,
    layerRectifiedFlowPoint_pack] at hm
  exact hm

end Hilbert16.RawPackets
