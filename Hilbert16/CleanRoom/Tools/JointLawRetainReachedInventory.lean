import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawRestorePreparedInventory
/-! # The exposed inventory of the reached native request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}
  {native visible demand reached : PacketRequest m n k b}

/-- Reveal a reached item if it was visible, is expressly requested,
or is new even to the native history. Keep the reached derivative
words, which add no coefficient-domain demand.
Source: 03-separation.tex:91–112,191–205,1107–1115;
04-calculus.tex:34–77. -/
def retainReachedInventory (native visible demand reached : PacketRequest m n k b) :
    PacketRequest m n k b := by
  classical
  exact {
    reached with
    labels := reached.labels.filter (fun x => x ∈ visible.labels ∨ x ∈ demand.labels ∨ x ∉ native.labels)
    domainUses := reached.domainUses.filter
      (fun x => decide (x ∈ visible.domainUses ∨ x ∈ demand.domainUses ∨ x ∉ native.domainUses))
    transitions := reached.transitions.filter
      (fun x => decide (x ∈ visible.transitions ∨ x ∈ demand.transitions ∨ x ∉ native.transitions))
    normalizations := reached.normalizations.filter
      (fun x => x ∈ visible.normalizations ∨ x ∈ demand.normalizations ∨ x ∉ native.normalizations) }

local notation "result" => retainReachedInventory native visible demand reached

theorem mem_retainedReachedLabel {x : Bool × PacketLabel m} :
    x ∈ (result).labels ↔ x ∈ reached.labels ∧
      (x ∈ visible.labels ∨ x ∈ demand.labels ∨ x ∉ native.labels) := by
  classical
  simp [retainReachedInventory]

theorem mem_retainedReachedUse {x : PacketDomainUse m} :
    x ∈ (result).domainUses ↔ x ∈ reached.domainUses ∧
      (x ∈ visible.domainUses ∨ x ∈ demand.domainUses ∨ x ∉ native.domainUses) := by
  classical
  simp [retainReachedInventory]

theorem mem_retainedReachedTransition {x : TransitionRequest m} :
    x ∈ (result).transitions ↔ x ∈ reached.transitions ∧
      (x ∈ visible.transitions ∨ x ∈ demand.transitions ∨ x ∉ native.transitions) := by
  classical
  simp [retainReachedInventory]

theorem mem_retainedReachedNormalization {x : NormalizationRequest m} :
    x ∈ (result).normalizations ↔ x ∈ reached.normalizations ∧
      (x ∈ visible.normalizations ∨ x ∈ demand.normalizations ∨ x ∉ native.normalizations) := by
  classical
  simp [retainReachedInventory]

theorem retainReachedInventory_refines : (result).Refines reached :=
  ⟨fun _ h => (mem_retainedReachedLabel.mp h).1, Subset.rfl, Subset.rfl,
    fun _ h => (mem_retainedReachedUse.mp h).1, le_rfl, fun _ => le_rfl,
    fun _ h => (mem_retainedReachedTransition.mp h).1, fun _ h => (mem_retainedReachedNormalization.mp h).1,
    le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩

#print axioms retainReachedInventory
#print axioms retainReachedInventory_refines
end Hilbert16.CleanRoom.JointGrowth
