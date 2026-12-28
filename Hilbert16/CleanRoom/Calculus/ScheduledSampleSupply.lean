import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CarriedOnInputs
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorReceipts
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledGuardedAdvance
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
/-! # The histories of marked samples on the fitted chart

Each lifted sample comes with the native supply on which it is
recorded. The supply of the new member includes these samples along
with all its original anchors. Every retained history keeps the
background, explicit path rules and power bound of its source.
Source: `03-separation.tex:91–112,142–147,1211–1299,1335–1354`;
`04-calculus.tex:34–77,223–241,704–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier Out}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth}

def ScheduledSampleState.Recorded (ctx : PacketData C) (P : ScheduledScalarData carrier Out growth)
    (s : PacketPathState Out) : Prop :=
  ∃ (V : PacketPathSupply C ctx) (_ : CarriedHistories ctx V) (h : ScheduledSampleState V P), h.state = s

namespace ScheduledNativePlan

variable (B : ScheduledNativePlan ctx P near) (advance : ScheduledNativeState.Continues ctx P)
  (regime : PacketRegimeWitness Out) (prepare : B.Rebases advance)
  (order : ℕ) (coherence : PacketCoherence Out order B.fitted)
  (samples : PacketAvailability.ContinuesStates (ScheduledSampleState.Recorded ctx P))

local notation "D" => B.datum advance regime prepare order coherence

theorem recordedCarried (supply : PacketPathSupply Out D)
    (stored : ∀ i, ScheduledSampleState.Recorded ctx P (supply.state i)) :
    CarriedHistories D supply := by
  intro i
  obtain ⟨V, carried, h, state⟩ := stored i
  rw [← state, show (D).carrier = carrier from rfl, ← B.power, ← B.room, ← B.background]
  let T := (V.state h.native).family.test ()
  let U := h.state.family.test ()
  have later : T.workingAnchor - (V.state h.native).request.backstep ≤ U.workingAnchor - h.state.request.backstep := by
    rw [← T.geometry_backstep, ← U.geometry_backstep]
    exact h.origin.start
  obtain ⟨tuned, power, references⟩ := carried h.native
  have path : SamePacketPath ((V.state h.native).family.test ()) (h.state.family.test ()) := h.origin.path
  have rules := (tuned.mono later).of_sameRaised path.1.symm path.2.2.2.2.1.symm
    path.2.2.2.1.symm path.2.1.symm
    (fun l => Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog _ tuned.tuned.follows l)
    (T.path_backstep.trans later)
  refine ⟨rules, h.power.trans power, fun t past => ?_⟩
  have before := later.trans_lt past
  rw [path.reference_eq before past, ← path.1, ← path.2.2.1]
  exact references t before

theorem datumCarried : CarriedHistories D (D).pathSupply := by
  apply B.recordedCarried advance regime prepare order coherence
  intro h
  change ScheduledNativeState ctx P at h
  exact ⟨ctx.availability, B.carried, h.sample, rfl⟩

abbrev sampleSupply : PacketAvailability Out B.fitted :=
  (B.supply advance).withContinuedStates (ScheduledSampleState.Recorded ctx P) samples

theorem sampleGrowth : AvailabilityLabelGrowth (B.sampleSupply advance samples) growth := by
  refine PacketAvailability.withContinuedStates_growth (B.supply advance) samples
    (B.states advance).availability_growth ?_
  rintro _ ⟨V, _, h, rfl⟩
  exact h.measured

theorem sampleCarried : CarriedHistories D (B.sampleSupply advance samples) := by
  apply B.recordedCarried advance regime prepare order coherence
  intro i
  change ScheduledNativeState ctx P ⊕ {s // ScheduledSampleState.Recorded ctx P s} at i
  rcases i with h | ⟨s, recorded⟩
  · exact ⟨ctx.availability, B.carried, h.sample, rfl⟩
  · exact recorded

#print axioms datumCarried
#print axioms sampleGrowth
#print axioms sampleCarried

end ScheduledNativePlan
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
