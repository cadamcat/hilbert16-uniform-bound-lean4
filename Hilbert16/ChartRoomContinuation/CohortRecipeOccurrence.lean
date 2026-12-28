import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The angular region of an occurrence of a nonterminal recipe -/

set_option autoImplicit false

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

/-- A nonterminal occurrence lies in its own band or in the room of its
entering fringe. Source: `04-calculus.tex:101–109,141–158,795–817`. -/
theorem rawSampleOccurrence_nonterminal_owner_room {T : PacketTest F n b R} {sign : Bool}
    {j : Fin m} {z : ℂ} (occurrence : T.RawSampleOccurrence sign j.castSucc z) :
    ∃ owner : Fin m, (owner = j ∨ owner.val + 1 = j.val) ∧
      z ∈ (T.geometry.room sign owner).domain := by
  rcases occurrence with terminal | ⟨owner, own | entering⟩
  · exact (j.isLt.ne terminal).elim
  · exact ⟨owner, Or.inl (Fin.ext own.1), own.2⟩
  · exact ⟨owner, Or.inr entering.1, T.ownerRegion_subset_domain sign owner .fringe entering.2⟩

/-- A nonterminal main demand identifies a band or a registered entering
fringe for the label. Source: `04-calculus.tex:95–109,128–158`. -/
theorem rawSampleOccurrence_of_nonterminal_mainDemand {T : PacketTest F n b R} {sign : Bool}
    {j : Fin m} {α : Space j.val} {z : ℂ}
    (demand : T.MainDemandAt R sign ⟨j.castSucc, α⟩ z) :
    T.RawSampleOccurrence sign j.castSucc z := by
  rcases demand with ⟨owner, β, label, _, own⟩ | ⟨u, _, _, side, label, owns, inside⟩
  · exact Or.inr ⟨owner, Or.inl ⟨congrArg (fun a : PacketLabel m => a.1.val) label.symm,
      T.ownerRegion_subset_domain sign owner .band own⟩⟩
  · have band : u.label.1.val = j.val := congrArg (fun a : PacketLabel m => a.1.val) label
    rcases owns with own | ⟨prev, fringe⟩ | leaf
    · refine Or.inr ⟨u.owner, Or.inl ⟨own.trans band, ?_⟩⟩
      exact side ▸ T.ownerRegion_subset_domain u.sign u.owner u.region inside
    · exact Or.inr ⟨u.owner, Or.inr ⟨prev.trans band, side ▸ fringe ▸ inside⟩⟩
    · exact (j.isLt.ne (band.symm.trans leaf)).elim

#print axioms rawSampleOccurrence_nonterminal_owner_room
#print axioms rawSampleOccurrence_of_nonterminal_mainDemand

end Hilbert16.FramePolynomial.ChartRoomAssembly
