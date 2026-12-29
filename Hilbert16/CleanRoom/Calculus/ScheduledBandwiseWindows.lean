import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledWordProbes
import Hilbert16.CleanRoom.Calculus.ScheduledChildList
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.ScheduledLiteralReserve
/-! # The angular cost of an analytic request, band by band

Take the common word probes and the fixed negative children through
the requested order. Each new transition costs only the angle of its
own band. Its budget does not affect the required neighborhood, the
number of jets or the reserve of the analytic comparison.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Route
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order N : ℕ}

def bandwiseCap (cap : Fin m → ℝ) (cost : TransitionRequest m → ℝ)
    (Q : PacketRequest m n k b) (j : Fin m) : ℝ := min (cap j) (analyticBandCeiling cost Q j)

theorem bandwiseCap_positive {cap : Fin m → ℝ} {cost : TransitionRequest m → ℝ}
    (cap0 : ∀ j, 0 < cap j) (cost0 : ∀ t, 0 < cost t) (Q : PacketRequest m n k b) (j : Fin m) :
    0 < bandwiseCap cap cost Q j := lt_min (cap0 j) (analyticBandCeiling_positive cost cost0 Q j)

def BandwiseWindowsAt (H : RegularOperation T coeff) (V : ServedChart C) (N : ℕ)
    (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) (cost : TransitionRequest m → ℝ) : Prop :=
  ∃ (bound : ℕ) (reserve : ℝ) (reserve0 : 0 ≤ reserve),
    IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧ (∀ t, 0 < cost t) ∧
    ∀ O Q : PacketRequest m n k b, Q.derivatives.sup List.length ≤ N →
      (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ bandwiseCap cap cost Q j) →
      bound ≤ O.jetOrder → bound ≤ O.taylorOrder →
      ∃ settled : PacketRequest m n k b, O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧
        settled.backstep = O.backstep ∧ (∀ j, settled.maximumJoinEpsilon j ≤ bandwiseCap cap cost Q j) ∧
        ∀ W : PacketRequest m n k b, ControlsIn settled W → W.backstep ≤ O.backstep →
          closure W.ordinary.larger ⊆ zone →
          AnalyticOperandReadsOnReference V H W Q W.ordinary.larger reserve reserve0

set_option maxHeartbeats 2800000 in
theorem bandwiseWindowsAt (H : RegularOperation T coeff)
    {area room : Set (ComplexSpace n)} {first second : Fin m → ℝ} (windows : WordProbesAt H V N area first)
    {r : ℝ} (pos : 0 < r) (negative : ChildListWindowAt H V N r room second) :
    BandwiseWindowsAt H V N (area ∩ room) (fun j => min (first j) (second j)) (cleanupCeiling T (fun _ => r)) := by
  obtain ⟨jets, credit, credit0, openArea, inArea, first0, window⟩ := windows
  obtain ⟨need, minimum, openRoom, inRoom, second0, minimum0, children⟩ := negative
  let reserve := max credit minimum
  have reserve0 : 0 ≤ reserve := credit0.trans (le_max_left _ _)
  let cap j := min (first j) (second j)
  let cost := cleanupCeiling T (fun _ => r)
  have cap0 j : 0 < cap j := lt_min (first0 j) (second0 j)
  have cost0 : ∀ t, 0 < cost t := cleanupCeiling_positive T (fun _ => pos)
  refine ⟨max jets need, reserve, reserve0,
    openArea.inter openRoom, ⟨inArea, inRoom⟩, cap0, cost0, ?_⟩
  intro O Q length held jet taylor
  let upper := bandwiseCap cap cost Q
  have upper0 := bandwiseCap_positive cap0 cost0 Q
  obtain ⟨W, before, later, back, serve⟩ := window O Q length
    (fun j hj => (held j hj).trans ((min_le_left _ _).trans (min_le_left _ _)))
    ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor)
  obtain ⟨side, read⟩ := children reserve reserve0 (le_max_right _ _) O.backstep
  let chosen := settledControls W side upper upper0
  have enlarged := settledContour_later W side upper upper0
  have advance := laterExtension_trans later enlarged
  have small (j : Fin m) : chosen.maximumJoinEpsilon j ≤ upper j := by
    by_cases hj : j ∈ O.retainedJoins
    · exact ((refines_iff.mp advance.1).1.angle j).trans (held j hj)
    · apply capAngles_free
      change j ∉ W.retainedJoins
      rwa [before.retainedJoins]
  refine ⟨chosen, before.trans (capAngles_before _ _ _ _), advance, back, small, ?_⟩
  intro R controls short fit ι fam subset angular carried P
  have old := serve R (((refines_iff.mp enlarged.1).1).trans controls) short (fit.trans inter_subset_left)
    fam subset angular carried (P.smallerReserve credit0 (le_max_left _ _))
  have final := ((refines_iff.mp advance.1).1).trans controls
  have below (j : Fin m) : R.maximumJoinEpsilon j ≤ upper j := (controls.angle j).trans (small j)
  refine analyticOperandReads_of_fixedChildren H fam old (rate := fun _ => r) (fun _ => pos)
    (fun j => (below j).trans (min_le_right _ _)) ?_
  exact read R Q short length (((le_max_right _ _).trans jet).trans final.jet)
    (((le_max_right _ _).trans taylor).trans final.taylor) ((le_max_right _ _).trans controls.side)
    (fun j => (below j).trans ((min_le_left _ _).trans (min_le_right _ _)))
    (fit.trans inter_subset_right) fam angular carried P

end Hilbert16.CleanRoom.PositiveAnalytic
