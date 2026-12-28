import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FlagInsertion
/-! # Exponent insertion at prescribed retained nodes

A strictly ordered embedding of the retained nodes gives a zero
extension of the successive-prefix exponent vector.
Source: `02-flags.tex:94–130`, `04-calculus.tex:1107–1136`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Set

private def withoutFirst {m M : ℕ} (node : Fin m ↪o Fin (M + 1))
    (positive : ∀ i, 0 < (node i).val) : Fin m ↪o Fin M :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨(node i).val - 1, by
      have lower := positive i
      have upper := (node i).isLt
      omega⟩)
    (fun i j order => by
      change (node i).val - 1 < (node j).val - 1
      have strict : (node i).val < (node j).val := node.strictMono order
      have hi := positive i
      omega)

private theorem withoutFirst_succ {m M : ℕ} (node : Fin m ↪o Fin (M + 1))
    (positive : ∀ i, 0 < (node i).val) (i : Fin m) :
    (withoutFirst node positive i).succ = node i := by
  apply Fin.ext
  change (node i).val - 1 + 1 = (node i).val
  have := positive i
  omega

/-- Fill the inserted levels with zero and retain every prescribed old
exponent coordinate. -/
theorem exists_flagInsertion_on (m M : ℕ) (node : Fin m ↪o Fin M) :
    ∃ e : Retest.FlagInsertion m M,
      (∀ ν i, exponentCoordinates M (e.map (exponentOfCoordinates m ν)) (node i) = ν i) ∧
      ∀ ν j, j ∉ range node → exponentCoordinates M (e.map (exponentOfCoordinates m ν)) j = 0 := by
  induction M generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨.empty,fun _ i => i.elim0,fun _ j => j.elim0⟩
    | succ m => exact (node 0).elim0
  | succ M ih =>
    by_cases first : ∃ i, node i = 0
    · cases m with
      | zero => obtain ⟨i,_⟩ := first; exact i.elim0
      | succ m =>
        obtain ⟨j,hj⟩ := first
        have head : node 0 = 0 :=
          le_antisymm (hj ▸ node.monotone (Fin.zero_le j)) (Fin.zero_le _)
        let rest : Fin m ↪o Fin (M + 1) :=
          OrderEmbedding.ofStrictMono (fun i => node i.succ)
            (fun _ _ h => node.strictMono (Fin.succ_lt_succ_iff.mpr h))
        have positive (i : Fin m) : 0 < (rest i).val := by
          change (0 : Fin (M + 1)) < node i.succ
          rw [← head]
          exact node.strictMono (Fin.succ_pos i)
        let suffix := withoutFirst rest positive
        have hit (i) : (suffix i).succ = node i.succ := withoutFirst_succ rest positive i
        obtain ⟨e,keep,new⟩ := ih m suffix
        refine ⟨.keep e,?_,?_⟩
        · intro ν i
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [head]
            rfl
          · rw [← hit j]
            exact keep (Fin.tail ν) j
        · intro ν j
          refine Fin.cases (fun absent => ?_) (fun l absent => ?_) j
          · exact (absent ⟨0,head⟩).elim
          · apply new (Fin.tail ν) l
            rintro ⟨i,rfl⟩
            exact absent ⟨i.succ,(hit i).symm⟩
    · have positive (i : Fin m) : 0 < (node i).val :=
        Nat.pos_of_ne_zero (fun h => first ⟨i,Fin.ext h⟩)
      let suffix := withoutFirst node positive
      have hit (i) : (suffix i).succ = node i := withoutFirst_succ node positive i
      obtain ⟨e,keep,new⟩ := ih m suffix
      refine ⟨.skip e,?_,?_⟩
      · intro ν i
        rw [← hit i]
        exact keep ν i
      · intro ν j
        refine Fin.cases (fun _ => rfl) (fun l absent => ?_) j
        apply new ν l
        rintro ⟨i,rfl⟩
        exact absent ⟨i,(hit i).symm⟩

#print axioms exists_flagInsertion_on

end Hilbert16.CleanRoom
