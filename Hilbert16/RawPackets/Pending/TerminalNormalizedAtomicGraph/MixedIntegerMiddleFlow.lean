import Hilbert16.AdditiveA.Pending.TransformCurve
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerBroadMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Equality of actual source solutions and whole original mixed middle gauges -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
  (N : MixedChargeNormalization S) (Q : MixedIntegerSource R N)

/-- Every actual source trajectory lies in the BROAD original gauge
domain through the same field-room source link.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem MixedIntegerSource.middle_trajectory_domain (A : ℝ) (x : Space a)
    (hnew : mixedIntegerArguments C R N A x ∈ Q.room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (s,Q.room.kernel.solution (mixedIntegerArguments C R N A x) s) ∈
      mixedIntegerMiddleODEDomain C N A v x := by
  have hm := layerArgs_mem (R.integerSpec N) Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack
    Q.room.pSlack_small (_,s,Q.room.kernel.solution _ s) (Q.room.kernel.solution_room _ hnew s hs)
  rw [mixedIntegerArguments_layerArgs] at hm
  exact R.integerField_source_domain N hm

/-- The SAME source kernel solves the broad middle ODE on its full
normalized interval. No identity between independent ordinary copies
is imposed in its source admission.
Source: 10-terminal.tex:846–945,973–1029. -/
theorem MixedIntegerSource.middle_derivative (A : ℝ) (x : Space a)
    (hnew : mixedIntegerArguments C R N A x ∈ Q.room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (Q.room.kernel.solution (mixedIntegerArguments C R N A x))
      (mixedIntegerMiddleODEField C N A v x
        (s,Q.room.kernel.solution (mixedIntegerArguments C R N A x) s)) s := by
  let u := mixedIntegerArguments C R N A x
  have hd := Q.room.kernel.solution_derivative u hnew s hs
  have hf := (Q.room.certificate Q.positive).field_identity u s (Q.room.kernel.solution u s)
    (Q.room.kernel.solution_room u hnew s hs) hnew
  change Q.room.kernel.field (u,s,Q.room.kernel.solution u s) =
    (R.integerSpec N).base.field.realValue
      (Fin.append (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => Q.room.kernel.solution u s))
        (layerParam _ _ _ u)) + layerRate _ _ _ u *
          (R.integerSpec N).field.realValue (layerArgs (R.integerSpec N) u s (Q.room.kernel.solution u s)) at hf
  rw [R.integerSpec_base_zero,zero_add,mixedIntegerArguments_layerArgs] at hf
  have hq : layerRate N.left.count N.right.count (mixedIntegerOrdinaryCount S) u =
      N.clock (C.layout x).1-2*A :=
    congrArg Prod.fst ((layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S)).apply_symm_apply _)
  change Q.room.kernel.field (u,s,Q.room.kernel.solution u s) =
    layerRate N.left.count N.right.count (mixedIntegerOrdinaryCount S) u *
      (R.integerSpec N).field.realValue (mixedIntegerMiddleArguments C N A x s (Q.room.kernel.solution u s)) at hf
  rw [hq,R.middle_broad_field] at hf
  rw [hf] at hd
  exact hd

/-- The actual source flow equals the ENTIRE original middle gauge on
its independent common old domain. Uniqueness uses the broad analytic
gauge field; only the NEW source trajectory uses its small numerical room.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_integer_middle_flow_identity (rates : MixedBoundedWRateData S)
    (A : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain)
    (hcut : 2*A ≤ N.clock (C.layout x).1)
    (hnew : mixedIntegerArguments C R N A x ∈ Q.room.kernel.domain) :
    EqOn (Q.room.kernel.solution (mixedIntegerArguments C R N A x))
      (fun s => mixedIntegerGaugeTrajectory C v x (layerMiddleTime (A/N.clock (C.layout x).1) s))
      (Icc (0 : ℝ) 1) := by
  have hnewder := Q.middle_derivative C R N A x hnew
  have hold (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    mixedIntegerMiddleTrajectory_derivative C rates R N A hA x hx hcut s hs
  have holdder (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => mixedIntegerGaugeTrajectory C v x (layerMiddleTime (A/N.clock (C.layout x).1) u))
        (mixedIntegerMiddleODEField C N A v x
          (s,mixedIntegerGaugeTrajectory C v x (layerMiddleTime (A/N.clock (C.layout x).1) s))) s := by
    simpa only [R.middle_broad_field C N A x] using hold s hs
  apply Hilbert16.Flows.eqOn_Icc_of_analytic_right (mixedIntegerMiddleODEField_analytic C N A v x)
    (HasDerivAt.continuousOn hnewder) (Q.middle_trajectory_domain C R N A x hnew)
    (fun s hs => (hnewder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (HasDerivAt.continuousOn holdder)
    (fun s hs => (holdder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  rw [Q.room.kernel.solution_initial _ hnew,(Q.room.certificate Q.positive).input_identity _ hnew]
  have hi := congrArg (fun u => u.2.2.2.1)
    ((layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S)).apply_symm_apply
      (N.clock (C.layout x).1-2*A,
        layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1),
        layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1),
        mixedIntegerGaugeTrajectory C v x (A/N.clock (C.layout x).1),
        mixedIntegerParameter (A/N.clock (C.layout x).1) (mixedBoundedWParameters C x)))
  simpa only [layerMiddleTime,mul_zero,add_zero] using! hi

end Hilbert16.RawPackets
