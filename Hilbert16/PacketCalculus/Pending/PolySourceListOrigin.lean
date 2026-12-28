import Hilbert16.PacketCalculus.PolySourceLists
/-! # Recovering an input slot from a finite source list -/

set_option autoImplicit false

namespace Hilbert16.PacketCalculus

/- An entry of `finList N g` is `g q` for the slot `q` that produced it. -/
private theorem finList_mem {α : Type*} :
    ∀ (N : ℕ) (g : Fin N → α) {y : α}, y ∈ finList N g → ∃ q : Fin N, g q = y
  | 0, _, _, hy => by
    simp only [finList] at hy
    cases hy
  | N + 1, g, _, hy => by
    simp only [finList, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨0, rfl⟩
    · rcases finList_mem N (fun q => g q.succ) hy with ⟨q, hq⟩
      exact ⟨q.succ, hq⟩

/- Induct on the outer list. In the cons case membership is in the head's
finite list or in the recursive tail. Recover the head slot by induction on
its finite count, using `0` or `Fin.succ`. The tail reuses the same membership
proof in the dependent count, so that count does not need a cast.
This recovers the input source before applying its common numerical event. -/
/-- An element of the concatenated finite source lists retains an original
term and source slot, including lists with dependent source counts.
Source: 04-calculus.tex:305–310,407–452. -/
theorem listFlatMapMem_finList_origin {α β : Type*}
    (L : List α) (N : ∀ x ∈ L, ℕ)
    (f : ∀ x hx, Fin (N x hx) → β) {y : β}
    (hy : y ∈ listFlatMapMem L (fun x hx => finList (N x hx) (f x hx))) :
    ∃ (x : α) (hx : x ∈ L) (q : Fin (N x hx)), f x hx q = y := by
  induction L with
  | nil =>
    simp only [listFlatMapMem] at hy
    cases hy
  | cons a tl ih =>
    simp only [listFlatMapMem] at hy
    rcases List.mem_append.mp hy with hy | hy
    · rcases finList_mem (N a List.mem_cons_self) (f a List.mem_cons_self) hy with ⟨q, hq⟩
      exact ⟨a, List.mem_cons_self, q, hq⟩
    · rcases ih (fun x hx => N x (List.mem_cons_of_mem a hx))
        (fun x hx => f x (List.mem_cons_of_mem a hx)) hy with ⟨x, hx, q, hq⟩
      exact ⟨x, List.mem_cons_of_mem a hx, q, hq⟩

end Hilbert16.PacketCalculus
