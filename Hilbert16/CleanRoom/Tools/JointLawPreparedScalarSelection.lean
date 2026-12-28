import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.PacketCalculus.CertifiedBackground
import Hilbert16.RequestRooms.AngularRooms
/-! # Reserved scalar answers of one list member -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {X : FamilyCarrier C} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- Read a singleton list answer on the literal tests of its selected scalar admission. -/
def PreparedListAnswers.scalar (S : PreparedListAnswers V L G) (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (carrier : X = V.carrier) (e : Fin v) : PreparedScalarAnswers X (L e).core (G e) where
  Answer := { p : S.Answer × OrdinaryRoom n b // S.On p.1 {e} ∧ p.2.smaller ⊆ (S.working p.1).controls.ordinary.smaller ∧
    p.2.larger ⊆ (S.working p.1).controls.ordinary.larger }
  working p := ((S.working p.1.1).member e).withRoom p.1.2
  cuts p := (S.cuts p.1.1 e p.2.1).onRoom p.1.2
  ordinary p t here := S.ordinary p.1.1 e p.2.1 t (p.2.2.2 here)
  background p := backgroundRoomFits_empty_of_reads (S.fits p.1.1 e p.2.1).2.1 p.2.2.2 (fun _ h => h) (fun _ h => h)
  later := by
    rintro ⟨⟨a, O⟩, on, small, large⟩ R later
    have original : LaterRequestExtension ((S.working a).member e) R := laterRequest_of_smallerRoom small large later
    have asked (e' : Fin v) (here : e' ∈ ({e} : Set (Fin v))) :
        (ListRequest.common v R).member e' = R ∧ e' = e := ⟨rfl, here⟩
    obtain ⟨a', on', each, joins, fits⟩ := S.later a {e} (ListRequest.common v R) ⟨e, rfl⟩ on
      (fun e' here => by obtain ⟨_, rfl⟩ := asked e' here; exact original)
    obtain ⟨paid, extension⟩ := each e rfl
    have before := later.1
    have after := paid.refines
    refine ⟨⟨⟨a', (S.working a').controls.ordinary⟩, on', Subset.rfl, Subset.rfl⟩, paid,
      laterRequest_to_smallerRoom extension (after.2.2.2.2.2.2.2.2.2.2.2.1.trans before.2.2.2.2.2.2.2.2.2.2.2.1)
        (after.2.2.2.2.2.2.2.2.2.2.2.2.1.trans before.2.2.2.2.2.2.2.2.2.2.2.2.1), joins, fun fit => ?_⟩
    obtain ⟨room, member⟩ := fits fun e' here => by obtain ⟨_, rfl⟩ := asked e' here; exact fit
    exact ⟨room, member e rfl⟩
  reserve p := S.reserve p.1.1
  reserve_nonnegative p := S.reserve_nonnegative p.1.1
  reply := by
    rintro ⟨⟨a, O⟩, on, small, large⟩ ι B angular carried
    dsimp only
    intro seed
    let controls := (S.working a).controls
    let W := (S.working a).member e
    let A := B.weaken (refines_replyReference (W.withRoom O) (S.reserve_nonnegative a)) rfl
    let within := PacketFamilyOrdinaryRange.of_box_subset B controls.ordinary large
    let full := packetFamilyOnOrdinaryRoom B controls.ordinary within
    let wide : ControlledPacketTests F b (S.admission a) ι := full.withItems controls
    have held : V.carrier.Carries wide :=
      carrier ▸ (show X.Carries wide from ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩)
    have single : S.On a (range fun _ : Fin 1 => e) :=
      S.on_subset a _ _ (range_subset_iff.mpr fun _ => mem_singleton e) on
    let readWide := (wide.weaken (refines_replyReference controls (S.reserve_nonnegative a)) rfl).withItems W
    let flags (i : ι) : PacketFlagEvaluation (L e).core (readWide.test i) := { seed i with }
    have reply := (S.reply a (fun _ : Fin 1 => e) single ι wide angular held
      (fun _ => flags) (fun _ _ _ => rfl) 1 one_pos).member 0
    have back : PacketFamilyOrdinaryRange readWide O := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
    exact reply.onOrdinaryRoom (shape e) back

#print axioms PreparedListAnswers.scalar

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
