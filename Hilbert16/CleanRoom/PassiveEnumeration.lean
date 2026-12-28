import Hilbert16.Blueprint.Dynamics
import Hilbert16.CleanRoom.PassiveCapacity
import Hilbert16.CleanRoom.PassiveChanges
/-! # Ordering the added positions of a prefix

Choose the independent positions using only the structural list,
the retained positions and the number of exogenous inputs. The
complement among the added positions gives the ordered records.
Source: `05-elimination.tex:84–98,408–418,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open scoped Classical
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k b e f x d : ℕ}

namespace Shape

variable (old : Fin b → Fin (n + k)) (ss : List (Shape m k))
    (le : e ≤ (passiveInputs old ss).card)

def exogenous (le : e ≤ (passiveInputs old ss).card) : Fin e ↪ Fin (n + k) where
  toFun i := ((passiveInputs old ss).equivFin.symm (Fin.castLE le i)).val
  inj' i j eq := by
    have same := (passiveInputs old ss).equivFin.symm.injective (Subtype.ext eq)
    exact Fin.ext (congrArg (fun i : Fin (passiveInputs old ss).card => i.val) same)

theorem exogenous_mem (i : Fin e) : exogenous old ss le i ∈ passiveInputs old ss :=
  ((passiveInputs old ss).equivFin.symm (Fin.castLE le i)).property

def recordInputs (le : e ≤ (passiveInputs old ss).card) : Finset (Fin (n + k)) :=
  Finset.univ.filter fun i => i ∉ range old ∧ i ∉ range (exogenous old ss le)

def records (le : e ≤ (passiveInputs old ss).card) :
    Fin (recordInputs old ss le).card ↪ Fin (n + k) where
  toFun i := ((recordInputs old ss le).equivFin.symm i).val
  inj' _ _ eq := (recordInputs old ss le).equivFin.symm.injective (Subtype.ext eq)

theorem mem_records {i : Fin (n + k)} : i ∈ range (records old ss le) ↔
    i ∉ range old ∧ i ∉ range (exogenous old ss le) := by
  constructor
  · rintro ⟨j, rfl⟩
    exact (Finset.mem_filter.mp ((recordInputs old ss le).equivFin.symm j).property).2
  · intro h
    have mem : i ∈ recordInputs old ss le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    obtain ⟨j, hj⟩ := (recordInputs old ss le).equivFin.symm.surjective ⟨i, mem⟩
    exact ⟨j, congrArg Subtype.val hj⟩

theorem partition (i : Fin (n + k)) :
    i ∈ range (records old ss le) ∨ i ∈ range (exogenous old ss le) ↔ i ∉ range old := by
  rw [mem_records]
  constructor
  · rintro (h | ⟨j, rfl⟩)
    · exact h.1
    exact (mem_passiveInputs.mp (exogenous_mem old ss le j)).1
  · intro h
    by_cases ex : i ∈ range (exogenous old ss le)
    · exact Or.inr ex
    exact Or.inl ⟨h, ex⟩

theorem disjoint_positions : Disjoint (range (records old ss le)) (range (exogenous old ss le)) :=
  disjoint_left.mpr fun _ h => ((mem_records old ss le).mp h).2

#print axioms partition
#print axioms disjoint_positions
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

#print axioms positions_permutation

end Hilbert16.CleanRoom
