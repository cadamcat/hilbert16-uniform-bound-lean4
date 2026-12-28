import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CanonicalRoom
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Choose floor O as canonicalRoom (O.smaller ∩ U). Its larger box lies in a
compact subset of that open set, which also contains its closure. Use the
existing norm bound and componentwise canonicalRoom monotonicity. The floor
reads only O; no item-dependent canonical operation is repeated.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
/-- A monotone source floor has its closed larger box inside the original smaller box.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem initialSourceFloor_exists (U : Set (ComplexSpace n)) :
  IsOpen U → (fun j => (b j : ℂ)) ∈ U →
  ∃ floor : OrdinaryRoom n b → OrdinaryRoom n b,
    (∀ O : OrdinaryRoom n b,
      closure (floor O).larger ⊆ O.smaller ∩ U ∧
      ∀ z ∈ (floor O).larger, ‖z‖ ≤ ‖(fun j => (b j : ℂ))‖ + 1) ∧
    ∀ O O' : OrdinaryRoom n b, O'.smaller ⊆ O.smaller →
      (floor O').smaller ⊆ (floor O).smaller ∧
      (floor O').larger ⊆ (floor O).larger := by
  intro hU hb
  refine ⟨fun O => PacketCalculus.canonicalRoom (O.smaller ∩ U) (O.smaller_open.inter hU) ⟨O.contains_germ, hb⟩, ?_, ?_⟩
  · intro O
    refine ⟨?_, fun z hz => PacketCalculus.canonicalRoom_larger_bounded _ _ _ z hz⟩
    obtain ⟨K, hK_compact, hKU, hsub⟩ :=
      PacketCalculus.canonicalRoom_larger_subset_compact (O.smaller ∩ U) (O.smaller_open.inter hU) ⟨O.contains_germ, hb⟩
    exact (closure_minimal hsub hK_compact.isClosed).trans hKU
  · intro O O' hsub
    have hmono : O'.smaller ∩ U ⊆ O.smaller ∩ U := inter_subset_inter_left U hsub
    exact ⟨PacketCalculus.canonicalRoom_smaller_mono (O'.smaller_open.inter hU) ⟨O'.contains_germ, hb⟩
             (O.smaller_open.inter hU) ⟨O.contains_germ, hb⟩ hmono,
           PacketCalculus.canonicalRoom_larger_mono (O'.smaller_open.inter hU) ⟨O'.contains_germ, hb⟩
             (O.smaller_open.inter hU) ⟨O.contains_germ, hb⟩ hmono⟩

end Hilbert16.OrdinaryPacketPackages
