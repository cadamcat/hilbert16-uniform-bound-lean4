import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.Retest.PrefixSupport
/-! # The zero prefixes used by a solved member

A background use can enter through the zero prefix. The fixed
reservations include both signs of that prefix at every depth.
Only actual owned uses require a nonzero prefix.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,141–158,280–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint

variable {m n k N : ℕ} {b : Space n} {c : Space N}
  {W : PacketRequest m n k b} {Q : PacketRequest m N k c} {r : ℕ} {y : Bool × PacketLabel m}

open Classical in
def zeroLabels (m : ℕ) : Finset (Bool × PacketLabel m) :=
  Finset.univ.image fun z : Bool × Fin (m + 1) => (z.1, (⟨z.2, 0⟩ : PacketLabel m))

theorem mem_zeroLabels : y ∈ zeroLabels m ↔ y.2.2 = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
    rfl
  · obtain ⟨s, p, a⟩ := y
    intro eq
    change a = 0 at eq
    subst a
    exact Finset.mem_image.mpr ⟨(s, p), Finset.mem_univ _, rfl⟩

open Classical in
def withZeroLabels (W : PacketRequest m n k b) : PacketRequest m n k b :=
  { W with labels := W.labels ∪ zeroLabels m }

theorem mem_withZeroLabels :
    y ∈ (withZeroLabels W).labels ↔ y ∈ W.labels ∨ y.2.2 = 0 := by
  classical
  exact Finset.mem_union.trans (or_congr Iff.rfl mem_zeroLabels)

theorem ListedPrefix.mono (h : ListedPrefix W r y) (sub : W.labels ⊆ Q.labels) :
    ListedPrefix Q r y := by
  obtain ⟨z, mem, depth, ext⟩ := h
  exact ⟨z, sub mem, depth, ext⟩

theorem ListedPrefix.zeroed (h : ListedPrefix W r y) : ListedPrefix (withZeroLabels W) r y :=
  h.mono (fun _ mem => mem_withZeroLabels.mpr (Or.inl mem))

theorem listed_zero_prefix (W : PacketRequest m n k b) (y : Bool × PacketLabel m)
    (le : r ≤ y.2.1.val) (zero : y.2.2 = 0) : ListedPrefix (withZeroLabels W) r y := by
  let p : Fin (m + 1) := ⟨r, le.trans_lt y.2.1.isLt⟩
  refine ⟨(y.1, ⟨p, 0⟩), mem_withZeroLabels.mpr (Or.inr rfl), rfl, rfl, le, ?_⟩
  simp only [zero, ofPrefix_zero, cut_zero]

theorem use_prefix_or_zero {w : PacketDomainUse m}
    (own : w.Owned → ListedPrefix (withZeroLabels W) (min w.label.1.val r) (w.sign, w.label)) :
    ListedPrefix (withZeroLabels W) (min (memberUseLabel w).1.val r) (w.sign, memberUseLabel w) := by
  classical
  by_cases h : w.Owned
  · rw [memberUseLabel, ite_eq_left h]
    exact own h
  · rw [memberUseLabel, ite_eq_right h]
    exact listed_zero_prefix _ _ (min_le_left _ _) rfl

#print axioms listed_zero_prefix
#print axioms use_prefix_or_zero

end Hilbert16.CleanRoom.Series
