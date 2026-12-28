import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.WordsItemsKept
/-!
# Working requests of owning-band symbols

A tail request of an owning symbol keeps its own finite demands (labels,
transitions, domain uses and derivative words), all at or beyond the owning
band. Its numerical controls and ordinary room are those of the packet's
planned working request, so that the packet's planned response applies to the
same tests. Source: 04-calculus.tex:34–77,101–127,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The finite demands `S` on the numerical controls of the planned working
request of `S`. Source: 04-calculus.tex:34–77,101–109. -/
def owningWorking {C : PacketCore Tag F n b} (D : PacketData C)
    (S : PacketRequest m n k b) : PacketRequest m n k b :=
  S.overlay (D.plan S).working

theorem owningWorking_refines_plan {C : PacketCore Tag F n b} (D : PacketData C)
    (S : PacketRequest m n k b) : (owningWorking D S).Refines (D.plan S).working :=
  PacketRequest.overlay_refines_right (D.plan S).refines

theorem owningWorking_refines {C : PacketCore Tag F n b} (D : PacketData C)
    {R S : PacketRequest m n k b} (h : R.Refines S) : R.Refines (owningWorking D S) :=
  PacketRequest.overlay_refines_left h (D.plan S).refines

theorem owningWorking_labels {C : PacketCore Tag F n b} (D : PacketData C)
    (S : PacketRequest m n k b) : (owningWorking D S).labels = S.labels := rfl

theorem owningWorking_domainUses {C : PacketCore Tag F n b} (D : PacketData C)
    (S : PacketRequest m n k b) : (owningWorking D S).domainUses = S.domainUses := rfl

/-- Overlaying keeps the labels and transitions, hence a tail request. -/
theorem owningWorking_tail {C : PacketCore Tag F n b} (D : PacketData C)
    {i : Fin m} {S : PacketRequest m n k b} (h : TailRequest i S) :
    TailRequest i (owningWorking D S) := h

/-- The guarded part of a request: its domain uses of background labels and the
guarded uses of packet labels, everything else unchanged.
Source: 03-separation.tex:106–109; 04-calculus.tex:93–109. -/
def guardedPart (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    domainUses := R.domainUses.filter fun u =>
      decide (u.backgroundNode ≠ none ∨ u.owner.val = u.label.1.val ∨
        (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m) }

/-- Filtering the uses by a fixed owner predicate preserves coverage at the held joins.
Source: 03-separation.tex:132–147; 04-calculus.tex:93–109. -/
theorem guardedPart_heldDemandsKept {R Q : PacketRequest m n k b}
    (kept : WordsItemsKept R Q) : WordsItemsKept (guardedPart R) (guardedPart Q) := by
  refine ⟨kept.1, kept.2.labels, ?_, kept.2.normalizations,
    kept.2.transitions, kept.2.earlierTransitions⟩
  intro j hj u mem touches
  obtain ⟨asked, owned⟩ := List.mem_filter.mp mem
  exact List.mem_filter.mpr ⟨kept.2.uses j hj u asked touches, owned⟩

theorem guardedPart_guarded (R : PacketRequest m n k b) :
    TailUsesGuarded (guardedPart R) := by
  intro u hu hnone
  have h := (List.mem_filter.mp hu).2
  simp only [decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd hnone h
  · exact h

theorem guardedPart_refines (R : PacketRequest m n k b) :
    (guardedPart R).Refines R :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ hu => (List.mem_filter.mp hu).1, le_rfl,
    fun _ => le_rfl, fun _ ht => ht, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl,
    fun _ h => h⟩

theorem guardedPart_of_guarded {R : PacketRequest m n k b}
    (h : TailUsesGuarded R) : (guardedPart R) = R := by
  cases R
  simp only [guardedPart, PacketRequest.mk.injEq, and_true, true_and]
  apply List.filter_eq_self.mpr
  intro u hu
  simp only [decide_eq_true_eq]
  by_cases hn : u.backgroundNode = none
  · exact Or.inr (h u hu hn)
  · exact Or.inl hn

theorem Covers.append_left {ι : Type} {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ι} {l₁ l₂ : List (RateExpression m)}
    (h : A.Covers (l₁ ++ l₂)) : A.Covers l₁ :=
  fun e he => h e (List.mem_append_left l₂ he)

theorem Covers.append_right {ι : Type} {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ι} {l₁ l₂ : List (RateExpression m)}
    (h : A.Covers (l₁ ++ l₂)) : A.Covers l₂ :=
  fun e he => h e (List.mem_append_right l₁ he)

#print axioms guardedPart_heldDemandsKept

end Hilbert16.OwningSymbols
