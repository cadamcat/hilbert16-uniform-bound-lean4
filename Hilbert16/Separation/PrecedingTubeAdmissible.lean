import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Separation.FreeTubeGeometry
/-!
# Members whose preceding node admits the wide tube

The rectangle argument needs the preceding logarithm on the tube
`|Im z| ≤ 2W/Λ_{p-1}`: a dependent preceding node has it from the band
estimates, a free one from its continuation rule.
Source: 03-separation.tex:959–1058; 02-flags.tex:288–336,389–392.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The preceding node of member `i` is dependent, or it is free and the member's
path follows its continuation rule. -/
def PrecedingTubeAdmissible (A : ControlledPacketTests F b R ι) (p : Fin m) (i : ι)
    (hp : 0 < p.val) : Prop :=
  previousLevel p hp ∉ Set.range F.freeNode ∨
    ∃ (t : Fin k) (seq : FlagSequence F) (q : ℕ) (backstep : ℝ) (tuning : Fin k → ℝ),
      F.freeNode t = previousLevel p hp ∧ FreeNodeRule seq q (A.test i).path backstep tuning t

/-- With the free continuation rules every member admits the wide tube. -/
theorem ControlledPacketTests.PrecedingFreeRules.admissible {A : ControlledPacketTests F b R ι}
    {p : Fin m} (hrule : A.PrecedingFreeRules p) (i : ι) (hp : 0 < p.val) :
    PrecedingTubeAdmissible A p i hp := by
  by_cases hfree : previousLevel p hp ∈ Set.range F.freeNode
  · obtain ⟨t, ht⟩ := hfree
    obtain ⟨seq, q, backstep, tuning, hnode⟩ := hrule i hp t ht
    exact Or.inr ⟨t, seq, q, backstep, tuning, ht, hnode⟩
  · exact Or.inl hfree

end Hilbert16.Separation
