import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ScheduledCalibratedSeeds
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffSuccessors
import Hilbert16.CleanRoom.Calculus.ScheduledNegativeLabelValues
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.ScheduledWindowSampler
import Hilbert16.CleanRoom.Calculus.ScheduledWordStores
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
/-! # One datum for all recorded answers of the finite schedule

At the seed use the fitted column family. At each later occurrence
continue its exact state along the prescribed contours.
Source: `03-separation.tex:91–112,142–147,1211–1255,1335–1354`;
`04-calculus.tex:42–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The record uses the same member histories when the rate bound is
written with an equal constant. -/
private theorem ScheduledWindowRecording.castRate {chart : ServedChart C}
    {P : ScheduledScalarData chart.carrier C growth} {a : P.Answer}
    {near : Set (ComplexSpace n)} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {availability : PacketAvailability C plan} {r s : ℝ} (eq : s = r)
    {record : SelectedHistoryFamily availability r (P.working a) → Prop}
    (registered : ScheduledWindowRecording P near a record) :
    ScheduledWindowRecording P near a
      (fun S : SelectedHistoryFamily availability s (P.working a) => record (S.castRate eq)) := by
  cases eq
  exact registered

/-- Record each measured family in the selected datum. The same
registration serves the marked samples and the reached continuation. -/
theorem ScheduledHistoryStore.of_windowRecordings
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : ScheduledScalarData V.carrier C growth) (seed : P.Answer)
    {ell : Space m} {p : Fin m} {a : ℝ} (schedule : ScheduledNegativeLabel P seed ell p a)
    (regime : PacketRegimeWitness C) (room : RealNeighbourhood V.chart near)
    (roomWithin : (P.admission seed).ordinary.larger ⊆ near) (ten : 10 ≤ (P.admission seed).taylorOrder)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    {depth : RayDepth V.chart} {jets : ℕ}
    (windows : ∀ h ∈ schedule.answers,
      WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets (P.admission h))
    (tails : TrackedCertificatesOnTails V near D growth) (rate : D.uniform_forward_anchors.rateConstant = 2)
    (register : ∀ h ∈ schedule.answers, ScheduledWindowRecording P near h
      (D.uniform_forward_anchors.certified (P.working h))) :
    ScheduledHistoryStore V near P seed schedule depth jets := by
  let R := P.admission seed
  obtain ⟨lead, lead0, service⟩ := windows seed schedule.seed_mem
  obtain ⟨side, serves⟩ := service R (PacketRequest.SameBeforeCeiling.refl _) (fun _ => le_rfl)
  let seedRecord := D.uniform_forward_anchors.certified (P.working seed)
  obtain ⟨need, lag, points⟩ := ScheduledWindowRecording.calibrated P seed regime serves
    lead0 backgrounds roomWithin room ten (fun T => seedRecord (T.castRate rate.symm))
    (ScheduledWindowRecording.castRate rate.symm (register seed schedule.seed_mem))
  refine ⟨D, tails, ?_, side, lead, need, lag, lead0, serves, ?_⟩
  · intro h present word
    exact ScheduledWindowRecording.continuation V near D P h word room regime backgrounds
      (windows h present) (register h present)
  · intro W ι A carried s s0 reference fit weight angles jet taylor buffer explicit marks lifts
    exact CofinalWindowSeedsWithControls.ofRateEq rate
      (points reference fit weight angles jet taylor buffer explicit marks lifts).cofinal

#print axioms ScheduledHistoryStore.of_windowRecordings

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
