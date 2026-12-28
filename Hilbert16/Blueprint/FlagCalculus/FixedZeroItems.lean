import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Fixed zero items of the packet core

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,315–354.
-/

set_option autoImplicit false

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The signed zero uses on the main bands. -/
def fixedZeroMainUses (m : ℕ) : List (PacketDomainUse m) :=
  [true, false].flatMap fun sign => (List.finRange m).map fun j =>
    ⟨sign, ⟨j.castSucc, 0⟩, none, j, .band⟩

/-- The signed zero uses on the bands of every background. -/
def fixedZeroBackgroundBandUses (m : ℕ) : List (PacketDomainUse m) :=
  (List.finRange m).flatMap fun l => (List.finRange m).flatMap fun j =>
    [true, false].map fun sign => ⟨sign, ⟨j.castSucc, 0⟩, some l, j, .band⟩

/-- The signed terminal zero uses of the backgrounds, with the original
first band as owner. -/
def fixedZeroTerminalBackgroundUses (C : PacketCore Tag F n b) : List (PacketDomainUse m) :=
  (List.finRange m).flatMap fun l => [true, false].map fun sign =>
    ⟨sign, PacketLabel.leaf m 0, some l, C.firstBand, .band⟩

/-- The fixed uses chosen with the core before a later request. -/
def fixedZeroUses (C : PacketCore Tag F n b) : List (PacketDomainUse m) :=
  fixedZeroMainUses m ++ fixedZeroBackgroundBandUses m ++ fixedZeroTerminalBackgroundUses C

theorem mem_fixedZeroUses (C : PacketCore Tag F n b) (u : PacketDomainUse m) :
    u ∈ fixedZeroUses C ↔ u ∈ fixedZeroMainUses m ∨
      (∃ (l j : Fin m) (sign : Bool), (⟨sign, ⟨j.castSucc, 0⟩, some l, j, .band⟩ : PacketDomainUse m) = u) ∨
      ∃ (l : Fin m) (sign : Bool), (⟨sign, PacketLabel.leaf m 0, some l, C.firstBand, .band⟩ : PacketDomainUse m) = u := by
  have both (sign : Bool) : sign ∈ [true, false] := by cases sign <;> simp
  simp only [fixedZeroUses, fixedZeroBackgroundBandUses, fixedZeroTerminalBackgroundUses,
    List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map, both, true_and, or_assoc]

open Classical in
/-- The signed zero labels of the bands. The terminal zero background
coefficients occur through their fixed uses. -/
noncomputable def fixedZeroLabels (m : ℕ) : Finset (Bool × PacketLabel m) :=
  ((fixedZeroMainUses m).map fun u => (u.sign, u.label)).toFinset

/-- Announce the core's fixed zero items at the same finite request. -/
noncomputable def withZeros (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    PacketRequest m n k b := by
  classical
  exact { R with
    labels := R.labels ∪ fixedZeroLabels m
    domainUses := R.domainUses ++ fixedZeroUses C }

/-- The fixed announcement retains every original request item and control. -/
theorem withZeros_refines (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    R.Refines (withZeros C R) := by
  classical
  exact ⟨Finset.subset_union_left, subset_rfl, subset_rfl, fun _ mem => List.mem_append_left _ mem,
    le_rfl, fun _ => le_rfl, fun _ mem => mem, subset_rfl, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl, fun _ mem => mem⟩

/-- An old answer that already carries the fixed zero items pays the
augmented request on the same core. -/
theorem withZeros_refines_of_paid (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (labels : fixedZeroLabels m ⊆ R.labels)
    (uses : ∀ u ∈ fixedZeroUses C, u ∈ R.domainUses) : (withZeros C R).Refines R := by
  classical
  exact ⟨Finset.union_subset subset_rfl labels, subset_rfl, subset_rfl,
    fun u mem => (List.mem_append.mp mem).elim id (uses u), le_rfl, fun _ => le_rfl,
    fun _ mem => mem, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ mem => mem⟩

#print axioms mem_fixedZeroUses
#print axioms withZeros_refines
#print axioms withZeros_refines_of_paid

end Hilbert16.Blueprint
