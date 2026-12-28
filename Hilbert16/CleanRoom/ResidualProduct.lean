import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.ResidualRows
/-! # Product formula for the explicit residual derivative

A nonzero differential along the chain passes from one node to
its immediate predecessor. Each step multiplies its absolute value
by the current scale, since the connecting coefficients have modulus
one. The other summands have derivative zero.
Source: `02-flags.tex:159–188`, `05-elimination.tex:138–175,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k l n N : ℕ} {F : FlagSignature m k} {p : Promotion l m k}
  {a : ℕ → Space N} {U : Set (Space N)} {ξ : Fin N}
  {b : Fin m → Space N → ℝ} {z g d : Space m}

namespace soleChain

section
variable {node : Fin n ↪o Fin m}
  (h : soleChain F p node a U ξ b True) (eq : FlagDifferential F z g d)
  (last : ∀ i, Factors.used F p.exponent i → g i ≠ 0 →
    ∃ last, i = node last ∧ last.val + 1 = n)

include h eq last

theorem entry {i : Fin m} (active : p.exponent i ≠ 0) (moves : d i ≠ 0) :
    ∃ j, i = node j ∧ j.val = 0 := by
  have used : Factors.used F p.exponent i :=
    ⟨eq.dependent_of_ne moves, i, active, .refl⟩
  have mem : i ∈ range node := by
    by_contra off
    exact moves (h.off_chain eq last i used off)
  obtain ⟨j, rfl⟩ := mem
  exact ⟨j, rfl, h.1 j active⟩

theorem successor {u : Fin n} (used : Factors.used F p.exponent (node u))
    {i : Fin m} (edge : F.coefficient (node u) i ≠ 0) (moves : d i ≠ 0) :
    ∃ j, i = node j ∧ u.val + 1 = j.val := by
  have mem : i ∈ range node := by
    by_contra off
    exact moves (h.off_chain eq last i (used.next edge (eq.dependent_of_ne moves)) off)
  obtain ⟨j, rfl⟩ := mem
  obtain ⟨v, e, r⟩ := h.2.1 _ used j edge
  exact ⟨j, rfl, (congrArg (fun t : Fin n => t.val + 1) (node.injective e)).trans r⟩

end

theorem empty_sum {node : Fin 0 ↪o Fin m} (h : soleChain F p node a U ξ b True)
    (eq : FlagDifferential F z g d)
    (last : ∀ i, Factors.used F p.exponent i → g i ≠ 0 →
      ∃ last, i = node last ∧ last.val + 1 = 0) :
    (∑ i, p.exponent i * d i) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra ne
  obtain ⟨active, moves⟩ := mul_ne_zero_iff.mp ne
  obtain ⟨j, _⟩ := h.entry eq last active moves
  exact Fin.elim0 j

section
variable {node : Fin (n + 1) ↪o Fin m}
  (dep : ∀ i, node i ∉ range F.freeNode) (first : |p.exponent (node 0)| = 1)
  (adj : ∀ i j, j.val = i.val + 1 → |F.coefficient (node i) (node j)| = 1)

include dep first adj in
theorem node_used (i : Fin (n + 1)) : Factors.used F p.exponent (node i) := by
  induction i using Fin.induction with
  | zero =>
    exact ⟨dep _, _, (abs_pos.mp (by rw [first]; exact zero_lt_one)), .refl⟩
  | succ i ih =>
    exact ih.next (abs_pos.mp (by rw [adj _ _ rfl]; exact zero_lt_one)) (dep _)

variable (h : soleChain F p node a U ξ b True) (eq : FlagDifferential F z g d)
  (last : ∀ i, Factors.used F p.exponent i → g i ≠ 0 →
    ∃ last, i = node last ∧ last.val + 1 = n + 1)

include h eq last dep first adj

theorem last_value :
    d (node (Fin.last n)) = z (node (Fin.last n)) * g (node (Fin.last n)) := by
  rw [eq.2 _ (dep _)]
  have sum : (∑ i, F.coefficient (node (Fin.last n)) i * d i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra ne
    obtain ⟨edge, moves⟩ := mul_ne_zero_iff.mp ne
    obtain ⟨j, _, step⟩ := h.successor eq last (node_used dep first adj _) edge moves
    simp only [Fin.val_last] at step
    omega
  rw [sum, zero_add]

theorem next_value (u : Fin n) :
    d (node u.castSucc) =
      z (node u.castSucc) * (F.coefficient (node u.castSucc) (node u.succ) * d (node u.succ)) := by
  have used := node_used dep first adj u.castSucc
  have zero : g (node u.castSucc) = 0 := by
    by_contra ne
    obtain ⟨v, e, pos⟩ := last _ used ne
    obtain rfl := node.injective e
    rw [Fin.val_castSucc] at pos
    omega
  rw [eq.2 _ (dep _), zero, add_zero, Finset.sum_eq_single (node u.succ)]
  · intro i _ ne
    by_contra nz
    obtain ⟨edge, moves⟩ := mul_ne_zero_iff.mp nz
    obtain ⟨j, rfl, step⟩ := h.successor eq last used edge moves
    exact ne (congrArg node (Fin.ext step.symm))
  · simp

theorem product (pos : ∀ i, 0 < z i) :
    |∑ i, p.exponent i * d i| = (∏ j, z (node j)) * |g (node (Fin.last n))| := by
  have tail : ∀ i, |d (node i)| =
      (∏ j ∈ Finset.Ici i, z (node j)) * |g (node (Fin.last n))| := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      have top : Finset.Ici (Fin.last n) = {Fin.last n} := Finset.Ici_top
      rw [top, Finset.prod_singleton, last_value dep first adj h eq last,
        abs_mul, abs_of_pos (pos _)]
    | cast i ih =>
      have cut : Finset.Ici i.castSucc = insert i.castSucc (Finset.Ici i.succ) := by
        ext j
        simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff,
          Fin.val_succ, Fin.val_castSucc]
        omega
      have out : i.castSucc ∉ Finset.Ici i.succ := by
        rw [Finset.mem_Ici, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [cut, Finset.prod_insert out, next_value dep first adj h eq last, abs_mul,
        abs_of_pos (pos _), abs_mul, adj _ _ rfl, one_mul, ih, mul_assoc]
  rw [Finset.sum_eq_single (node 0)]
  · have all : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := Finset.Ici_bot
    rw [abs_mul, first, one_mul, tail, all]
  · intro i _ ne
    by_contra nz
    obtain ⟨active, moves⟩ := mul_ne_zero_iff.mp nz
    obtain ⟨j, rfl, zero⟩ := h.entry eq last active moves
    exact ne (congrArg node (Fin.ext zero))
  · simp

end
end soleChain

#print axioms soleChain.empty_sum
#print axioms soleChain.node_used
#print axioms soleChain.product

end Hilbert16.CleanRoom
