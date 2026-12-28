import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierFactors
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledParentReservations
import Hilbert16.CleanRoom.Calculus.ScheduledRawAnnouncements
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.Retest.PrefixSupport
/-! # Earlier labels and background uses in the old request

The entering band has reservations for both signs of each projected
factor. On earlier bands, an actual raw term is unchanged by the
projection. The remaining items are those of the owning symbols.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,141–158,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {C : PacketCore Tag F (n + q) (Fin.append b u)}
  {clean : Bool} {e x ctx : Fin v} {equation : Fin q → Fin v}
  {symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m}
  {β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ}
  {T T₀ T₁ : Finset (OldItem m q)} {r : ℕ} {bands : List (Bool × Fin m)}
  {N : ℕ} {c : Space N} {Q : PacketRequest m N k c}

theorem ProjectsInto.background (h : ProjectsInto T r T₀ T₁)
    (later : ∀ a ∈ bands, r ≤ a.2.val)
    {w : PacketDomainUse m} (mem : w ∈ backgroundUses symbols C T bands)
    (le : w.owner.val ≤ r) :
    w ∈ backgroundUses symbols C T₀ (allBands m) ∨ w ∈ backgroundUses symbols C T₁ [] ∨
    w ∈ parentUses T₀ univ ∨ w ∈ parentUses T₁ {r} := by
  classical
  obtain ⟨l, _, item⟩ := List.mem_flatMap.mp mem
  obtain ⟨o, ho, active⟩ := List.mem_flatMap.mp item
  have raw := Finset.mem_toList.mp ho
  cases o with
  | raw s ν =>
    simp only at active
    split_ifs at active with same
    · subst s
      obtain ⟨⟨sign, j⟩, seen, rfl⟩ := List.mem_map.mp active
      have read := (Finset.mem_filter.mp (Finset.mem_toList.mp seen)).2
      rcases h.raw le read raw with before | parent
      · exact Or.inl (mem_backgroundUses before read)
      · exact Or.inr (Or.inl (mem_backgroundUses parent read))
    · exact (List.not_mem_nil active).elim
  | transition s ν B =>
    simp only at active
    split_ifs at active with same
    · subst s
      obtain ⟨⟨sign, j⟩, seen, rfl⟩ := List.mem_map.mp active
      have eq : j.val = r := le_antisymm le (later _ seen)
      right; right
      rcases h _ raw with before | parent
      · exact Or.inl (mem_parentUses_iff.mpr ⟨cut r ν, before, l, sign, j,
          mem_univ _, by rw [prefixOf_cut_later j eq.le]⟩)
      · exact Or.inr (mem_parentUses_iff.mpr ⟨cut r ν, parent, l, sign, j,
          mem_singleton_iff.mpr eq, by rw [prefixOf_cut_later j eq.le]⟩)
    · exact (List.not_mem_nil active).elim

local notation "old" => oldItemSet symbols C clean e equation ctx symbolSet β

structure ReservedFactors (symbols : OwningDerivativeSymbols S.context)
    (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool) (e : Fin v)
    (equation : Fin q → Fin v) (ctx : Fin v)
    (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m)
    (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ)
    (x : Fin v) (Q : PacketRequest m N k c) (r : ℕ) (T₀ T₁ : Finset (OldItem m q)) : Prop where
  base : ((oldItemSet symbols C clean e equation ctx symbolSet β T₀ (allBands m) x).reserveParents
    T₀ univ e equation x).In Q
  parent : ((oldItemSet symbols C clean e equation ctx symbolSet β T₁ [] x).reserveParents
    T₁ {r} e equation x).In Q

namespace ReservedFactors

variable (R : ReservedFactors symbols C clean e equation ctx symbolSet β x Q r T₀ T₁)
  (h : ProjectsInto T r T₀ T₁)

include R h

theorem labels (tails : x = ctx → ∀ y ∈ (symbolSet T bands).labels,
    y.2.1.val ≤ r ∨ y.2.1.val = m → y ∈ Q.labels)
    (y : Bool × PacketLabel m) (mem : y ∈ (old T bands x).labels)
    (le : y.2.1.val ≤ r ∨ y.2.1.val = m) : y ∈ Q.labels := by
  classical
  rcases Finset.mem_union.mp mem with direct | symbol
  · rcases Finset.mem_union.mp direct with main | eq
    · split_ifs at main with same
      · rcases h.label main le with base | parent
        · exact R.base.of_parents.labels (labels_main_of_eq symbols C clean e equation ctx symbolSet β same base)
        · exact R.parent.of_parents.labels (labels_main_of_eq symbols C clean e equation ctx symbolSet β same parent)
      · exact (Finset.notMem_empty _ main).elim
    · obtain ⟨i, hi, used⟩ := Finset.mem_biUnion.mp eq
      obtain ⟨σ, _, used⟩ := Finset.mem_biUnion.mp used
      have same := (Finset.mem_filter.mp hi).2
      rcases h.label used le with base | parent
      · exact R.base.of_parents.labels (labels_equation_of_eq symbols C clean e equation ctx symbolSet β same σ base)
      · exact R.parent.of_parents.labels (labels_equation_of_eq symbols C clean e equation ctx symbolSet β same σ parent)
  · split_ifs at symbol with same
    · exact tails same y symbol le
    · exact (Finset.notMem_empty _ symbol).elim

theorem uses (later : ∀ a ∈ bands, r ≤ a.2.val)
    (tails : x = ctx → ∀ w ∈ (symbolSet T bands).uses,
      w.owner.val < r ∨ (w.owner.val = r ∧ w.region = .band) → w ∈ Q.domainUses)
    (w : PacketDomainUse m) (mem : w ∈ (old T bands x).uses)
    (le : w.owner.val < r ∨ (w.owner.val = r ∧ w.region = .band)) : w ∈ Q.domainUses := by
  classical
  rcases List.mem_append.mp mem with direct | symbol
  · split_ifs at direct with same
    · rcases h.background later direct (le.elim Nat.le_of_lt fun eq => eq.1.le) with base | parent | base | parent
      · exact R.base.of_parents.uses _ (uses_background_of_eq symbols C clean e equation ctx symbolSet β same w base)
      · exact R.parent.of_parents.uses _ (uses_background_of_eq symbols C clean e equation ctx symbolSet β same w parent)
      · exact R.base.uses _ (List.mem_append_right _ (by rw [if_pos same]; exact base))
      · exact R.parent.uses _ (List.mem_append_right _ (by rw [if_pos same]; exact parent))
    · exact (List.not_mem_nil direct).elim
  · split_ifs at symbol with same
    · exact tails same w symbol le
    · exact (List.not_mem_nil symbol).elim

#print axioms labels
#print axioms uses

end ReservedFactors

end Hilbert16.CleanRoom.Series
