import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-! # Prepared carried histories for complex samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  (V : PacketPathSupply C Ctx) (carried : CarriedHistories Ctx V)

private def preparedSampleStates (s : PacketPathState Out) : Prop :=
  ∃ h : PreparedAnsweredHistory V P, h.state = s ∧ h.NativeBounds

include S carried in
private theorem preparedSampleStates_continues :
    PacketAvailability.ContinuesStates (preparedSampleStates (P := P) V) := by
  rintro _ ⟨h, rfl, inside⟩ R later _
  obtain ⟨reached, base, collars, window, bounds⟩ := h.continues_with_nativeBounds S.same carried inside R later
  exact ⟨reached.state, ⟨reached, rfl, bounds⟩, base,
    fun sign j held adjacent z present _ => collars sign j held adjacent present, window⟩

/-- Add answered complex samples to the carried anchor histories, using the native supply of the samples.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:223–241,663–694,795–817`. -/
def nativeBoundedLiftedSupply : PacketAvailability Out S.plan :=
  S.nativeBoundedStates.availability.withContinuedStates (preparedSampleStates (P := P) V)
    (preparedSampleStates_continues S V carried)

/-- The occurrence of a bounded sample state in the lifted supply. -/
def nativeBoundedLiftedHistory (h : PreparedAnsweredHistory V P) (bounds : h.NativeBounds) :
    (S.nativeBoundedLiftedSupply V carried).History :=
  Sum.inr ⟨h.state, h, rfl, bounds⟩

theorem nativeBoundedLiftedHistory_state (h : PreparedAnsweredHistory V P) (bounds : h.NativeBounds) :
    (S.nativeBoundedLiftedSupply V carried).state (S.nativeBoundedLiftedHistory V carried h bounds) = h.state := rfl

theorem nativeBoundedLiftedSupply_growth : AvailabilityLabelGrowth (S.nativeBoundedLiftedSupply V carried) growth := by
  refine PacketAvailability.withContinuedStates_growth S.nativeBoundedStates.availability
    (preparedSampleStates_continues S V carried) S.nativeBoundedStates.availability_growth ?_
  rintro _ ⟨h, rfl, _⟩ L fits
  exact h.measured L fits

/-- The selected anchors, sample states, and their native successors lie in the same chart. -/
theorem nativeBoundedLiftedSupply_carried
    (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases) (order : ℕ)
    (coherence : PacketCoherence Out order S.plan) :
    CarriedHistories (S.datum regime prepare order coherence) (S.nativeBoundedLiftedSupply V carried) := by
  refine carriedHistories_of_answeredNativeBounds (data := S.datum regime prepare order coherence)
    (P := P) S.same rfl (S.nativeBoundedLiftedSupply V carried) ?_
  intro i
  change S.nativeBoundedStates.availability.History ⊕ {s // preparedSampleStates (P := P) V s} at i
  rcases i with h | ⟨s, h, state, bounds⟩
  · change {h : PreparedAnsweredHistory Ctx.availability P // h.NativeBounds} at h
    exact ⟨Ctx.availability, S.carried, h.1, rfl, h.2⟩
  · exact ⟨V, carried, h, state, bounds⟩

#print axioms nativeBoundedLiftedSupply
#print axioms nativeBoundedLiftedHistory_state
#print axioms nativeBoundedLiftedSupply_growth
#print axioms nativeBoundedLiftedSupply_carried

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup
