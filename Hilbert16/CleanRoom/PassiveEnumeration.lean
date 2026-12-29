import Hilbert16.Blueprint.Dynamics
import Hilbert16.CleanRoom.PassiveCapacity
/-! # Ordering the added positions of a prefix

Choose the independent positions using only the structural list,
the retained positions and the number of exogenous inputs. The
complement among the added positions gives the ordered records.
Source: `05-elimination.tex:84–98,408–418,649–673`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set
open scoped Classical
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k b e f x d : ℕ}

namespace Shape

variable (old : Fin b → Fin (n + k)) (ss : List (Shape m k))
    (le : e ≤ (passiveInputs old ss).card)

end Shape

theorem positions_permutation (extra : Fin e ↪ Fin d) (old : Fin f ↪ Fin d)
    (apart : ∀ i j, extra i ≠ old j) (size : x + e + f = d) :
    ∃ π : Fin (x + e + f) ≃ Fin d,
      (∀ j, π (Fin.natAdd (x + e) j) = old j) ∧
        ∀ i, π (Fin.castAdd f (Fin.natAdd x i)) = extra i := by
  let assign : Fin e ⊕ Fin f → Fin d := Sum.elim extra old
  have inj : Function.Injective assign := by
    rintro (i | j) (p | q) eq
    · exact congrArg Sum.inl (extra.injective eq)
    · exact (apart i q eq).elim
    · exact (apart p j eq.symm).elim
    · exact congrArg Sum.inr (old.injective eq)
  let split : Fin (x + e + f) ≃ (Fin x ⊕ Fin e) ⊕ Fin f :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let known := Equiv.ofInjective assign inj
  let others := {i : Fin d // i ∉ range assign}
  have card : Fintype.card others = x := by
    have A := Fintype.card_congr (Equiv.sumCompl (fun i => i ∈ range assign))
    have B := Fintype.card_congr known
    simp only [Fintype.card_sum, Fintype.card_fin] at A B
    change Fintype.card {i // i ∈ range assign} + Fintype.card others = d at A
    have eq : e + f = Fintype.card {i // i ∈ range assign} := B
    omega
  let fill : Fin x ≃ others := (Fintype.equivFinOfCardEq card).symm
  let rotate := (Equiv.sumAssoc (Fin x) (Fin e) (Fin f)).trans (Equiv.sumComm _ _)
  let join := (Equiv.sumCongr known fill).trans (Equiv.sumCompl (fun i => i ∈ range assign))
  refine ⟨(split.trans rotate).trans join, fun j => ?_, fun i => ?_⟩
  · simp [split, rotate, join, known, assign]
    rfl
  · simp [split, rotate, join, known, assign]
    rfl

end Hilbert16.CleanRoom
