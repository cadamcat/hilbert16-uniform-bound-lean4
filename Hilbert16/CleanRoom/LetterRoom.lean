import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticDemand
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.SampleLetter
/-! # The open input domains of the selected Taylor letters -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
  {sign : Bool} {α : PacketLabel m} {z : ℂ}

theorem Paid.extend (ref : R'.Refines R) (h : Paid (T.weaken ref) sign α z) :
    Paid T sign α z := by
  exact (paid_iff_mainDemandAt _).mpr
    (PacketTest.mainDemandAt_of_weaken ref ((paid_iff_mainDemandAt _).mp h))

theorem Paid.letter_weaken (ref : R'.Refines R)
    (h : Paid (T.weaken ref) sign α z) (E : PacketEvaluation C T) :
    letter (E.weaken ref) sign α z = letter E sign α z := by
  by_cases mem : z ∈ E.domain sign α
  · have old : z ∈ (E.weaken ref).domain sign α := mem
    rw [letter, dite_eq_left (And.intro h old), letter, dite_eq_left (And.intro (h.extend ref) mem)] <;> rfl
  · have old : z ∉ (E.weaken ref).domain sign α := mem
    simp only [letter, old, mem, and_false, dite_false]

theorem Paid.letter_room (h : Paid T sign α z) (E : PacketEvaluation C T) :
    ∃ V : Set (ComplexSpace (n+k)), IsOpen V ∧ T.input z ∈ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (letter E sign α z) V := by
  by_cases mem : z ∈ E.domain sign α
  · rw [letter, dite_eq_left (And.intro h mem)]
    let r := ((E.raw sign α).sample_representative mem).choose
    exact ⟨(C.raw sign α).domain r.representative,(C.raw sign α).domain_open _,
      r.contains,(C.raw sign α).smooth _⟩
  · rw [letter, dite_eq_right (fun a => mem a.2)]
    exact ⟨univ,isOpen_univ,mem_univ _,contDiffOn_const⟩

#print axioms Paid.extend
#print axioms Paid.letter_weaken
#print axioms Paid.letter_room

end Hilbert16.CleanRoom.Refinement
