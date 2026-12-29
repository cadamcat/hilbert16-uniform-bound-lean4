import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Retest.ArrayAlgebra
/-!
# Product of packet coefficient trees

The coefficient array of a product is the product of the two arrays. A
child is kept only when a nonzero product coefficient uses that child
after the given prefix.
Source: `04-calculus.tex:184–196`.
-/

noncomputable section

namespace Hilbert16.PacketDesign

open Hilbert16.Blueprint Hilbert16.Retest Set

variable {m n : ℕ} {b : Space n}

/-- Next coordinates that a prefix-left-finite support uses after one prefix. -/
def supportNext {m : ℕ} (A : Set (FlagExponent m)) (j : Fin m) (α : Space j.val) :
    Set ℝ :=
  {a | ∃ ν : Space m, exponentOfCoordinates m ν ∈ A ∧
    PacketLabel.takePrefix ν j = α ∧ ν j = a}

theorem supportNext_finite :
    ∀ {m : ℕ} (A : Set (FlagExponent m)), PrefixLeftFinite A →
      ∀ (j : Fin m) (α : Space j.val) (M : ℝ), (supportNext A j α ∩ Iic M).Finite := by
  intro m
  induction m with
  | zero =>
      intro A hA j
      exact Fin.elim0 j
  | succ m ih =>
      intro A hA j
      refine Fin.cases ?_ ?_ j
      · intro α M
        refine Finite.subset (hA.1 M) ?_
        intro a ha
        rcases ha with ⟨⟨ν, hν, _, rfl⟩, hle⟩
        refine ⟨⟨exponentOfCoordinates (m + 1) ν, hν, ?_⟩, hle⟩
        simp only [exponentOfCoordinates, ofLex_toLex]
      · intro j α M
        let i0 : Fin j.succ.val := ⟨0, by rw [Fin.val_succ]; exact Nat.succ_pos _⟩
        let tailα : Space j.val := fun i =>
          α ⟨i.val + 1, by rw [Fin.val_succ]; exact Nat.succ_lt_succ i.isLt⟩
        refine Finite.subset (ih (tailSupport A (α i0)) (hA.2 (α i0)) j tailα M) ?_
        intro a ha
        rcases ha with ⟨⟨ν, hν, hpref, rfl⟩, hle⟩
        refine ⟨⟨Fin.tail ν, ?_, ?_, ?_⟩, hle⟩
        · have hhead : ν 0 = α i0 := by
            have hzero := congrFun hpref i0
            simpa [PacketLabel.takePrefix, i0] using hzero
          unfold tailSupport
          rw [← hhead]
          exact hν
        · ext i
          have hi := congrFun hpref
            ⟨i.val + 1, by rw [Fin.val_succ]; exact Nat.succ_lt_succ i.isLt⟩
          simpa [PacketLabel.takePrefix, Fin.tail, tailα] using hi
        · simp [Fin.tail]

end Hilbert16.PacketDesign
