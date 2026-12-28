import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierFactors
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledReservationUnion
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolReserve
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedSymbolRadius
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
/-! # The common entry of the finite symbol family

The one-slot payment passes to the finite union over bands, slots
and the two independent derivative directions. The added coefficient
radius has no effect on the labels, uses or transitions.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:95–109,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {m q n k N : ℕ} {c : Space N} {Q : PacketRequest m N k c} {r : ℕ}

theorem ItemSet.AtEntry.of_family {ι : Type} {n₀ : ℕ} {b₀ : Space n₀}
    {D : ι → PacketRequest m n₀ k b₀} {I : ItemSet m}
    (paid : ∀ a, (entryItems (D a)).AtEntry Q r)
    (label : ∀ y ∈ I.labels, ∃ a, y ∈ (D a).labels)
    (use : ∀ w ∈ I.uses, ∃ a, w ∈ (D a).domainUses)
    (step : ∀ t ∈ I.transitions, ∃ a, t ∈ (D a).transitions) :
    I.AtEntry Q r where
  labels y mem := by
    obtain ⟨a, h⟩ := label y mem
    exact (paid a).labels _ h
  uses w mem := by
    obtain ⟨a, h⟩ := use w mem
    exact (paid a).uses _ h
  laterLabels y mem := by
    obtain ⟨a, h⟩ := label y mem
    exact (paid a).laterLabels _ h
  laterUses w mem := by
    obtain ⟨a, h⟩ := use w mem
    exact (paid a).laterUses _ h
  transitions t mem := by
    obtain ⟨a, h⟩ := step t mem
    exact (paid a).transitions _ h

variable {Tag : Type} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {C : PacketCore Tag F (n + q) (Fin.append b u)}
  {clean : Bool} {T T₀ T₁ : Finset (OldItem m q)} {d : ℕ}
  {bands : List (Bool × Fin m)}

theorem tailSymbolSet_payment (keeps : SymbolKeepsEntry symbols)
    (root : (symbolRootSet symbols C clean).In Q) (held : (symbolParentSet symbols C clean (T₀ ∪ T₁) r).In Q)
    (pos : 0 < r) (small : r < m) (h : ProjectsInto T r T₀ T₁)
    (later : ∀ a ∈ bands, r ≤ a.2.val) (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ) :
    (withSymbolRadius symbols C β (tailSymbolSet symbols C clean β) T bands).AtEntry Q r := by
  classical
  refine ItemSet.AtEntry.of_family (symbolTail_payment keeps root held pos small h later β) ?_ ?_ ?_
  · intro l mem
    obtain ⟨a, _, used⟩ := Finset.mem_biUnion.mp mem
    exact ⟨a, used⟩
  · intro w mem
    obtain ⟨a, _, used⟩ := List.mem_flatMap.mp mem
    exact ⟨a, used⟩
  · intro t mem
    obtain ⟨a, _, used⟩ := List.mem_flatMap.mp mem
    exact ⟨a, used⟩

theorem symbolParentSet_payment (keeps : SymbolKeepsEntry symbols)
    (root : (symbolRootSet symbols C clean).In Q) (held : (symbolParentSet symbols C clean (T₀ ∪ T₁) r).In Q)
    (pos : 0 < r) (small : r < m) (h : ProjectsInto T r T₀ T₁) (lt : r < d) :
    (symbolParentSet symbols C clean (T₀ ∪ T) d).AtEntry Q r := by
  classical
  refine ItemSet.AtEntry.of_family (symbolAncestor_payment keeps root held pos small h lt) ?_ ?_ ?_
  · intro l mem
    obtain ⟨a, _, used⟩ := Finset.mem_biUnion.mp mem
    exact ⟨a, used⟩
  · intro w mem
    obtain ⟨a, _, used⟩ := List.mem_flatMap.mp mem
    exact ⟨a, used⟩
  · intro t mem
    exact (List.not_mem_nil mem).elim

#print axioms tailSymbolSet_payment
#print axioms symbolParentSet_payment

end Hilbert16.CleanRoom.Series
