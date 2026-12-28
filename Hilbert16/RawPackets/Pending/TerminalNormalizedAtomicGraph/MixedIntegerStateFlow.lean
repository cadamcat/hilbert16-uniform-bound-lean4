import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerBroadMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerFinitePath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Whole integer-source flow identity for a broad finite mixed path -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
  (N : MixedChargeNormalization S) (Q : MixedIntegerSource R N)

theorem MixedIntegerSource.state_trajectory_domain (A : ℝ) (x : Space a) (z : ℝ)
    (hnew : mixedIntegerStateArguments C R N A x z ∈ Q.room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (s,Q.room.kernel.solution (mixedIntegerStateArguments C R N A x z) s) ∈
      mixedIntegerMiddleODEDomain C N A v x := by
  have hm := layerArgs_mem (R.integerSpec N) Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack
    Q.room.pSlack_small (_,s,Q.room.kernel.solution _ s) (Q.room.kernel.solution_room _ hnew s hs)
  rw [mixedIntegerStateArguments_layerArgs] at hm
  exact R.integerField_source_domain N hm

theorem MixedIntegerSource.state_derivative (A : ℝ) (x : Space a) (z : ℝ)
    (hnew : mixedIntegerStateArguments C R N A x z ∈ Q.room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (Q.room.kernel.solution (mixedIntegerStateArguments C R N A x z))
      (mixedIntegerMiddleODEField C N A v x
        (s,Q.room.kernel.solution (mixedIntegerStateArguments C R N A x z) s)) s := by
  let u := mixedIntegerStateArguments C R N A x z
  have hd := Q.room.kernel.solution_derivative u hnew s hs
  have hf := (Q.room.certificate Q.positive).field_identity u s (Q.room.kernel.solution u s)
    (Q.room.kernel.solution_room u hnew s hs) hnew
  change Q.room.kernel.field (u,s,Q.room.kernel.solution u s) =
    (R.integerSpec N).base.field.realValue
      (Fin.append (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => Q.room.kernel.solution u s))
        (layerParam _ _ _ u)) + layerRate _ _ _ u *
          (R.integerSpec N).field.realValue (layerArgs (R.integerSpec N) u s (Q.room.kernel.solution u s)) at hf
  rw [R.integerSpec_base_zero,zero_add,mixedIntegerStateArguments_layerArgs] at hf
  have hq := congrArg Prod.fst (mixedIntegerStateArguments_layout C R N A x z)
  change layerRate N.left.count N.right.count (mixedIntegerOrdinaryCount S) u = _ at hq
  change Q.room.kernel.field (u,s,Q.room.kernel.solution u s) =
    layerRate N.left.count N.right.count (mixedIntegerOrdinaryCount S) u *
      (R.integerSpec N).field.realValue _ at hf
  rw [hq,R.middle_broad_field] at hf
  rw [hf] at hd
  exact hd

/-- The same admitted integer source equals the whole middle of an
independent finite-field path. No old endpoint input admission is used.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_integer_state_flow_identity (rates : MixedBoundedWRateData S)
    (hdamp : S.damped = false) (A : ℝ) (hA : 0 ≤ A) (x : Space a)
    (hL : 0 < (C.layout x).1) (hW : 0 ≤ (C.layout x).2.1)
    (he : ‖(C.layout x).2.2.1‖ < S.profileRadius)
    (hh : ‖(C.layout x).2.2.2.1‖ < S.profileRadius)
    (hη : ‖(C.layout x).2.2.2.2.2-S.parameterCenter‖ < S.parameterRadius)
    (hcut : 2*A ≤ N.clock (C.layout x).1) (z : ℝ → ℝ)
    (derivative : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => z u-S.stateCenter) (mixedFiniteField S (C.layout x,t,z t-S.stateCenter)) t)
    (state : ∀ t ∈ Icc (0 : ℝ) 1, |z t-S.stateCenter| < S.stateRadius)
    (hnew : mixedIntegerStateArguments C R N A x (z (A/N.clock (C.layout x).1)) ∈ Q.room.kernel.domain) :
    EqOn (Q.room.kernel.solution (mixedIntegerStateArguments C R N A x (z (A/N.clock (C.layout x).1))))
      (fun s => z (layerMiddleTime (A/N.clock (C.layout x).1) s)-v) (Icc (0 : ℝ) 1) := by
  have hnewder := Q.state_derivative C R N A x (z (A/N.clock (C.layout x).1)) hnew
  have holdder := mixed_integer_finite_path_middle_derivative C rates hdamp R N A hA x
    hL hW he hh hη hcut z derivative state
  apply Hilbert16.Flows.eqOn_Icc_of_analytic_right (mixedIntegerMiddleODEField_analytic C N A v x)
    (HasDerivAt.continuousOn hnewder)
    (Q.state_trajectory_domain C R N A x (z (A/N.clock (C.layout x).1)) hnew)
    (fun s hs => (hnewder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (HasDerivAt.continuousOn holdder)
    (fun s hs => (holdder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  rw [Q.room.kernel.solution_initial _ hnew,(Q.room.certificate Q.positive).input_identity _ hnew]
  have hi := congrArg (fun u => u.2.2.2.1)
    (mixedIntegerStateArguments_layout C R N A x (z (A/N.clock (C.layout x).1)))
  simpa only [layerMiddleTime,mul_zero,add_zero] using! hi

end Hilbert16.RawPackets
