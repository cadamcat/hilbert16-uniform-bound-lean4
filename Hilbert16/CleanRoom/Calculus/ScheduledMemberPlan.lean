import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWordStores
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
/-! # The fitted plans of the retained word occurrences

Each occurrence inherits its frame from the same head. At a fixed
finite cap the selected scalar can be reboxed without changing its
reserve, so the profiled anchors use that very occurrence.
Source: `03-separation.tex:91–112,142–147,1335–1354`;
`04-calculus.tex:34–77,223–241,356–402,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ} {ctx : PacketData K}

theorem PreparedListAnswerData.nativePlan (S : PreparedListAnswerData V L G)
    (initial : ∀ R, Nonempty (ScheduledInitialClass S R))
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (power : chart.carrier.sidePower = V.carrier.sidePower)
    (carrier : ctx.carrier = V.carrier) (carried : CarriedHistories ctx ctx.availability)
    {near : Set (ComplexSpace n)} (area : RealNeighbourhood chart.chart near)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    let original := S.scheduledScalar shape e
    let scalar := original.withCarrier chart.carrier room background power
    let P := scalar.withAngularCap (shape e) cap positive
    ∃ B : ScheduledNativePlan ctx P near, ∀ R j, (B.fitted R).working.maximumJoinEpsilon j ≤ cap j := by
  obtain ⟨B, below⟩ := S.cappedAnchorPlan initial shape e chart room background power area cap positive
  have rebox : ∀ a : (S.scheduledScalar shape e).Answer, ∀ O : OrdinaryRoom n b,
      O.smaller ⊆ ((S.scheduledScalar shape e).working a).ordinary.smaller →
      O.larger ⊆ ((S.scheduledScalar shape e).working a).ordinary.larger →
      ∃ a', (S.scheduledScalar shape e).working a' = ((S.scheduledScalar shape e).working a).withRoom O ∧
        (S.scheduledScalar shape e).reserve a' = (S.scheduledScalar shape e).reserve a := by
    rintro ⟨⟨a, R⟩, on, small, large⟩ O first second
    exact ⟨⟨⟨a, O⟩, on, first.trans small, second.trans large⟩, rfl, rfl⟩
  refine ⟨⟨B, sameFrame_of_atom (L e), carried, ?_, ?_, ?_, ?_⟩, below⟩
  · rw [carrier, room]
  · rw [carrier, background]
  · rw [carrier, power]
  · intro a O small large
    obtain ⟨a', work, reserve⟩ := rebox a O small large
    refine ⟨a', ?_, reserve⟩
    exact congrArg (fun R : PacketRequest m n k b => R.lowerAngles cap positive) work

theorem ordinaryDomain_of_realRestriction {C : PacketCore Tag F n b} (regime : PacketRegimeWitness C)
    (inside : C.realDomain ⊆ K.realDomain) : C.ordinaryDomain ⊆ K.ordinaryDomain := by
  let f := fun j => regime.point 0 (Fin.natAdd n j)
  have free : f ∈ C.freeDomain := ((C.real_domain_product _).mp (regime.admissible 0)).2
  intro t ht
  have real : Fin.append t f ∈ C.realDomain := by
    rw [C.real_domain_product]
    simpa only [Fin.append_left, Fin.append_right] using And.intro ht free
  simpa only [Fin.append_left] using ((K.real_domain_product _).mp (inside real)).1

#print axioms PreparedListAnswerData.nativePlan
#print axioms ordinaryDomain_of_realRestriction

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
