import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RetainedPacketStates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

private theorem packetRequest_withBackstep_self {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) (hle : R.backstep ≤ R.backstep) :
    R = R.withBackstep R.backstep hle := by
  cases R
  rfl

private theorem laterRequestExtension_refl {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) : LaterRequestExtension R R := by
  refine ⟨⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => h,
    le_rfl, fun _ => le_rfl, fun t h => h, Finset.Subset.rfl, le_rfl,
    le_rfl, le_rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩, fun _ _ => le_rfl,
    fun _ h => h, le_rfl, le_rfl, ?_, fun _ ht _ => ht⟩
  intro r h1 h2
  exact (h2 h1).elim

private theorem samePacketPath_refl {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    SamePacketPath T T :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Keep the original state and its backstep. withBackstep at the same
value is the original request (proof irrelevance); LaterRequestExtension
is reflexive componentwise, including the impossible new-normalization
case. Every retained function, lift and join equality is reflexive.
Source: 03-separation.tex:91–112;04-calculus.tex:34–42. -/
theorem identity_retained_packet_state
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    (V : PacketPathSupply C D) (h : V.History) :
    ∃ S : RetainedPacketState V h, S.state = V.state h := by
  refine ⟨{
    backstep := (V.state h).request.backstep
    backstep_increases := le_rfl
    state := V.state h
    request := packetRequest_withBackstep_self (V.state h).request le_rfl
    extension := laterRequestExtension_refl (V.state h).request
    same_path := samePacketPath_refl _
    anchor := le_rfl
    lifts := rfl
    epsilon := rfl
    good := fun _ _ => rfl
    collars := fun _ _ _ hz _ => hz
  }, rfl⟩

end Hilbert16.Blueprint
