import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedReconstruction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedTrajectory
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Original middle trajectories equal the retained rectified reconstruction -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ComplexExtension

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)
  {η₀ : Space S.ordinaryDimension} {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η₀ W V)
  (Q : LayerRectifiedSource R) {v : ℝ}
  {U : Set (LayerBaseParameters S × ℝ)} {ε : ℝ}
  {Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ}
  (hΦ : AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)))
  (hinit : ∀ w ∈ U, Φ (w, 0) = w.2)
  (hode : ∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
    (w.1, s, Φ (w, s)) ∈ layerBaseDomain S ∧
    HasDerivAt (fun t => Φ (w, t)) (layerBaseField S (w.1, s, Φ (w, s))) s)
  (hW : IsOpen W) (hV : AnalyticOnNhd ℂ V W)
  (hreal : ∀ x : Space (S.ordinaryDimension + 3), realIntoComplex x ∈ W →
    layerBaseFlowCoordinates S v x ∈ U ×ˢ Ioo (-ε) (1 + ε) ∧
    V (realIntoComplex x) = (Φ (layerBaseFlowCoordinates S v x) : ℂ))
  (hregular : ∀ x ∈ W,
    fderiv ℂ V x (realIntoComplex (layerBaseFlowStateDirection S)) ≠ 0)

include hΦ hinit hode hW hV hreal hregular in
/-- The actual rectified source reconstructs the whole original middle
trajectory at every common admitted old argument. No sequence tie is
used to differentiate the independent middle field.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–945,973–1029. -/
theorem layer_rectified_flow_identity (A : ℝ) (hA : 0 ≤ A)
    (x : Space a) (hx : x ∈ K.domain) (hAq : 2 * A ≤ (C.layout x).1)
    (hnew : layerRectifiedArguments C R v A x ∈ Q.room.kernel.domain) :
    EqOn (layerRectifiedReconstruction C R Q Φ v A x)
      (layerMiddleOriginalTrajectory C A x) (Icc (0 : ℝ) 1) := by
  have hsol := layer_rectified_reconstruction_solution C R Q hΦ hode hW hV hreal hregular A x hnew
  apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (Hilbert16.Flows.analyticOnNhd_slice (layerMiddleField_analytic S) (layerMiddleOriginalParameters C A x))
  · exact HasDerivAt.continuousOn fun t ht => (hsol t ht).2
  · exact fun t ht => (hsol t ht).1
  · exact fun t ht => ((hsol t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
  · exact HasDerivAt.continuousOn (layerMiddle_original_derivative C A hA x hx hAq)
  · exact fun t ht => (layerMiddle_original_derivative C A hA x hx hAq t
      (Ico_subset_Icc_self ht)).hasDerivWithinAt
  · let u := layerRectifiedArguments C R v A x
    have hy₀ : Q.room.kernel.solution u 0 =
        K.solution x (A / (C.layout x).1) - S.base.stateCenter - v := by
      rw [Q.room.kernel.solution_initial u hnew]
      exact (layerRectifiedArguments_coordinates C R v A x).2.2.2.1
    have hW₀ := layerRectifiedArguments_flow_mem C R v A x Q hnew 0 (by norm_num)
    have hu := (hreal _ hW₀).1.1
    change (((C.layout x).2.2.2.2, A / (C.layout x).1), v + Q.room.kernel.solution u 0) ∈ U at hu
    change Φ ((((C.layout x).2.2.2.2, A / (C.layout x).1), v + Q.room.kernel.solution u 0), 0) = _
    rw [hinit _ hu, hy₀, (layerMiddleOriginal_endpoints C A x).1]
    ring

include hΦ hinit hode hW hV hreal hregular in
/-- The endpoint identity uses the transfer of the very same selected
source kernel and its independent ordinary arguments.
Source: 07-regular.tex:68–81; 10-terminal.tex:890–945. -/
theorem layer_rectified_middle_transfer (A : ℝ) (hA : 0 ≤ A)
    (x : Space a) (hx : x ∈ K.domain) (hAq : 2 * A ≤ (C.layout x).1)
    (hnew : layerRectifiedArguments C R v A x ∈ Q.room.kernel.domain) :
    Φ ((((C.layout x).2.2.2.2, A / (C.layout x).1),
        v + Q.room.kernel.transfer (layerRectifiedArguments C R v A x)), 1) + S.base.stateCenter =
      K.solution x (1 - A / (C.layout x).1) := by
  have h := layer_rectified_flow_identity C R Q hΦ hinit hode hW hV hreal hregular A hA x hx hAq hnew
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  rw [Q.room.kernel.transfer_identity _ hnew]
  change layerRectifiedReconstruction C R Q Φ v A x 1 + S.base.stateCenter = _
  rw [h, (layerMiddleOriginal_endpoints C A x).2, sub_add_cancel]

end Hilbert16.RawPackets
