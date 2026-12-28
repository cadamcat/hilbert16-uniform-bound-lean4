import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Lean.Elab.Tactic.Omega
/-! # Finite lists in polynomial source decompositions -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.PacketCalculus

open scoped BigOperators

def listFlatMapMem {α β : Type*} :
    (L : List α) → (∀ x ∈ L, List β) → List β
  | [], _ => []
  | a :: tl, f => f a List.mem_cons_self ++
      listFlatMapMem tl (fun x hx => f x (List.mem_cons_of_mem a hx))

theorem listFlatMapMem_length_le {α β : Type*}
    (L : List α) (f : ∀ x ∈ L, List β) (B : ℕ)
    (hB : ∀ x hx, (f x hx).length ≤ B) :
    (listFlatMapMem L f).length ≤ L.length * B := by
  induction L with
  | nil => simp [listFlatMapMem]
  | cons a tl ih =>
    simp only [listFlatMapMem, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hB a List.mem_cons_self
    have h2 := ih (fun x hx => f x (List.mem_cons_of_mem a hx))
      (fun x hx => hB x (List.mem_cons_of_mem a hx))
    omega

theorem listFlatMapMem_map_sum {α β : Type*}
    (L : List α) (f : ∀ x ∈ L, List β) (g : β → ℂ) (h : α → ℂ)
    (hgh : ∀ x hx, ((f x hx).map g).sum = h x) :
    ((listFlatMapMem L f).map g).sum = (L.map h).sum := by
  induction L with
  | nil => simp [listFlatMapMem]
  | cons a tl ih =>
    simp only [listFlatMapMem, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [hgh a List.mem_cons_self,
      ih (fun x hx => f x (List.mem_cons_of_mem a hx))
        (fun x hx => hgh x (List.mem_cons_of_mem a hx))]

theorem fin_sum_get_eq_list_sum {β : Type*} (L : List β) (g : β → ℂ) :
    (∑ q : Fin L.length, g (L.get q)) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    change (∑ q : Fin (tl.length + 1), g ((a :: tl).get q)) = ((a :: tl).map g).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

def finList {α : Type*} : (N : ℕ) → (Fin N → α) → List α
  | 0, _ => []
  | N + 1, f => f 0 :: finList N (fun q => f q.succ)

theorem finList_length {α : Type*} : ∀ (N : ℕ) (f : Fin N → α),
    (finList N f).length = N
  | 0, _ => rfl
  | N + 1, f => congrArg (· + 1) (finList_length N (fun q => f q.succ))

theorem finList_map_sum {α : Type*} : ∀ (N : ℕ) (f : Fin N → α) (g : α → ℂ),
    ((finList N f).map g).sum = ∑ q : Fin N, g (f q)
  | 0, _, _ => by simp [finList]
  | N + 1, f, g => by
    simp only [finList, List.map_cons, List.sum_cons]
    rw [Fin.sum_univ_succ, finList_map_sum N (fun q => f q.succ) g]

end Hilbert16.PacketCalculus
