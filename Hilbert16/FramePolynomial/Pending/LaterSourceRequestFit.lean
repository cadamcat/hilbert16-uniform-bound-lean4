import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.LaterSourceRequest
/-! # Domain fits for later source unions

Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127.
-/

noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Set
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem union_new_mem {α : Type} [DecidableEq α]
    {A B C : Finset α} (hBC : B ⊆ C) {x : α}
    (hx : x ∈ A ∪ (B ∪ C)) (hn : x ∉ A) : x ∈ C := by
  rcases Finset.mem_union.mp hx with hA | hBC'
  · exact False.elim (hn hA)
  · exact (Finset.mem_union.mp hBC').elim (fun h => hBC h) id

private theorem append_new_mem {α : Type} {A B C : List α}
    (hBC : ∀ x ∈ B, x ∈ C) {x : α}
    (hx : x ∈ A ++ (B ++ C)) (hn : x ∉ A) : x ∈ C := by
  rcases List.mem_append.mp hx with hA | hBC'
  · exact False.elim (hn hA)
  · exact (List.mem_append.mp hBC').elim (hBC x) id

/-- If the prepared demands cover the later finite request after a room
replacement, their full fit also fits the union with the old source. This
uses no containment of either later box in the preparation's boxes.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127. -/
theorem frameLaterSourceRequest_fit (C : PacketCore Tag F n b)
    (O R' B : PacketRequest m n k b) (room : OrdinaryRoom n b)
    (hRB : (R'.withRoom room).Refines B)
    (hfit : OrdinaryRoomFits C (O.withRoom R'.ordinary) B) :
    OrdinaryRoomFits C (O.withRoom R'.ordinary) (frameLaterSourceRequest O R' B) := by
  rcases hRB with ⟨hl, _, _, hu, _, _, ht, _, _, _, _, _, _, hr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    apply hfit.1 sign α hα
    rcases hnew with ⟨hx, hn⟩ | ⟨u, hx, hn, hs, ha⟩ | ⟨t, hx, hn, a, ha, hc⟩
    · exact Or.inl ⟨union_new_mem hl hx hn, hn⟩
    · exact Or.inr (Or.inl ⟨u, append_new_mem hu hx hn, hn, hs, ha⟩)
    · exact Or.inr (Or.inr ⟨t, append_new_mem ht hx hn, hn, a, ha, hc⟩)
  · intro U hU hn
    exact hfit.2.1 U (append_new_mem hr hU hn) hn
  · intro U hnew
    apply hfit.2.2 U
    rcases hnew with ⟨t, hx, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hx, hn, hU⟩
    · exact Or.inl ⟨t, append_new_mem ht hx hn, hn, hU⟩
    · exact Or.inr (Or.inl ⟨x, union_new_mem hl hx hn, hn, hU⟩)
    · exact Or.inr (Or.inr ⟨u, append_new_mem hu hx hn, hn, hU⟩)

end Hilbert16.FramePolynomial
