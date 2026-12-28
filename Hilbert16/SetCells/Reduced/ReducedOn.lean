import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.CommonCenter
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.Writing
/-!
# Functions reduced on a set

A function is reduced on a set when finitely many sets defined by signs of
reduced functions cover it and carry prepared writings of the function.
A function reduced on the whole space is reduced.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- Writings on finitely many sign-defined sets covering `S`. -/
def ReducedOn (S : Set (Space (n + 1))) (h : Space (n + 1) → ℝ) : Prop :=
  ∃ (k : ℕ) (T : Fin k → Set (Space (n + 1))), (∀ l, RSet (R (n + 1)) (T l)) ∧
    (∀ z ∈ S, ∃ l, z ∈ T l) ∧ ∀ l, Nonempty (Writing (R n) (T l) h)

theorem ReducedOn.mono {S S' : Set (Space (n + 1))} {h : Space (n + 1) → ℝ}
    (hS : ReducedOn S h) (hS' : S' ⊆ S) : ReducedOn S' h := by
  obtain ⟨k, T, hT, hcov, hW⟩ := hS
  exact ⟨k, T, hT, fun z hz => hcov z (hS' hz), hW⟩

theorem ReducedOn.congr {S : Set (Space (n + 1))} (hSr : RSet (R (n + 1)) S)
    {h h' : Space (n + 1) → ℝ} (hS : ReducedOn S h) (hT : ∀ z ∈ S, h z = h' z) :
    ReducedOn (n := n) S h' := by
  obtain ⟨k, T, hT', hcov, hW⟩ := hS
  refine ⟨k, fun l => T l ∩ S, fun l => (hT' l).inter hSr, fun z hz => ?_, fun l => ?_⟩
  · obtain ⟨l, hl⟩ := hcov z hz
    exact ⟨l, hl, hz⟩
  · exact ⟨((hW l).some.restrict inter_subset_left).congr (fun z hz => hT z hz.2)⟩

/-- Reduced on finitely many sets covering `S`. -/
theorem ReducedOn.of_cover {S : Set (Space (n + 1))} {h : Space (n + 1) → ℝ} {k : ℕ}
    (U : Fin k → Set (Space (n + 1))) (hcov : ∀ z ∈ S, ∃ i, z ∈ U i)
    (hU : ∀ i, ReducedOn (U i) h) : ReducedOn S h := by
  classical
  choose kk T hT hTcov hW using hU
  let e := Fintype.equivFin (Σ i, Fin (kk i))
  refine ⟨_, fun t => T (e.symm t).1 (e.symm t).2, fun t => hT _ _, fun z hz => ?_,
    fun t => hW _ _⟩
  obtain ⟨i, hi⟩ := hcov z hz
  obtain ⟨l, hl⟩ := hTcov i z hi
  refine ⟨e ⟨i, l⟩, ?_⟩
  show z ∈ T (e.symm (e ⟨i, l⟩)).1 (e.symm (e ⟨i, l⟩)).2
  rw [Equiv.symm_apply_apply]
  exact hl

/-- A function with a writing on a set is reduced on it, if the set is sign-defined. -/
theorem ReducedOn.of_writing {S : Set (Space (n + 1))} (hS : RSet (R (n + 1)) S)
    {h : Space (n + 1) → ℝ} (W : Writing (R n) S h) : ReducedOn S h :=
  ⟨1, fun _ => S, fun _ => hS, fun _ hz => ⟨0, hz⟩, fun _ => ⟨W⟩⟩

theorem R_succ_of_reducedOn (hB : ReducedAlgebra (R n)) {h : Space (n + 1) → ℝ}
    (hh : ReducedOn univ h) : R (n + 1) h := by
  obtain ⟨k, T, hT, hcov, hW⟩ := hh
  obtain ⟨m, D, hD, hDcov, hDW⟩ := cover_of_rset hB (Q := fun S => Nonempty (Writing (R n) S h))
    (fun hTS ⟨W⟩ => ⟨W.restrict hTS⟩) T hT (fun z => hcov z (mem_univ z)) hW
  exact R_succ_of_cover hD hDcov hDW

end Hilbert16.SetCells.Reduced
