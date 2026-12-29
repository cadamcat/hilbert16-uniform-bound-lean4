import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.OwningSymbols.FiniteRequestHeld
/-! # Held items of the guarded root preparation

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:95–127,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Filtering the original use list by the same owner test preserves the
coverage of those uses at every held join. -/
theorem guardedPart_heldItems {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (guardedPart R) (guardedPart Q) := by
  classical
  refine ⟨?_, ?_, kept.normalizations, fun j joined t used near fresh =>
    guardedPart_label (kept.transitions j joined t used near fresh), kept.earlierTransitions⟩
  · intro j joined x listed near
    exact (guardedPart_label_cases listed).elim (fun old => guardedPart_label (kept.labels j joined x old near))
      (fun zero => guardedPart_zeros R zero)
  · intro j joined u used touches
    simp only [guardedPart, List.mem_filter] at used ⊢
    exact ⟨kept.uses j joined u used.1 touches, used.2⟩

end Hilbert16.IndependentDerivatives
