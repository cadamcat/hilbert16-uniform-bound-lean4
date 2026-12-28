import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.LocalOrbits
/-!
# Finite selection from local rotation data

Disjoint neighborhoods separate the local orbit selections. The two common rotation signs have
combined cardinality at least twice the number of selected neighborhoods.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set
open scoped BigOperators

/-- Local return data in disjoint regions give one small rotation realizing at least the total
number of selected regions by hyperbolic periodic orbits. -/
theorem finite_selection_of_return_data {d : ℕ} {V : PolynomialVectorField}
    (S : Finset (Set Plane)) (U : Set Plane → Set Plane) {ε : ℝ}
    (hV : V.DegreeLE d) (hε : 0 < ε)
    (hU : (S : Set (Set Plane)).PairwiseDisjoint U)
    (hR : ∀ C ∈ S, Nonempty (RotationReturnData V (U C))) :
    ∃ (μ : ℝ) (T : Finset (Set Plane)), 0 < |μ| ∧ |μ| < ε ∧
      (rotate V μ).DegreeLE d ∧ S.card ≤ T.card ∧
        ∀ C ∈ T, C ∈ hyperbolicCyclesInSquare (rotate V μ) := by
  classical
  by_cases hS : S = ∅
  · subst S
    have ht : 0 < ε / 2 := half_pos hε
    refine ⟨ε / 2, ∅, ?_, ?_, rotate_degreeLE hV _, by simp, by simp⟩
    · simpa [abs_of_pos ht] using ht
    · simpa [abs_of_pos ht] using half_lt_self hε
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  letI : Nonempty S := by
    obtain ⟨C, hC⟩ := hSne
    exact ⟨⟨C, hC⟩⟩
  have hlocal (C : S) := two_sign_local_orbit_count (hR C C.property).some
  choose η hη hcount using hlocal
  let I : Finset S := Finset.univ
  have hI : I.Nonempty := Finset.univ_nonempty
  let δ : ℝ := I.inf' hI η
  have hδ : 0 < δ := by
    dsimp [δ]
    rw [Finset.lt_inf'_iff]
    exact fun C _ => hη C
  let t : ℝ := min ε δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : t < ε := by dsimp [t]; linarith [min_le_left ε δ]
  have htδ : t < δ := by dsimp [t]; linarith [min_le_right ε δ]
  have htη (C : S) : t < η C :=
    htδ.trans_le (Finset.inf'_le η (Finset.mem_univ C))
  choose A B hcard hA hB using fun C : S => hcount C t ht (htη C)
  have hdisjoint {μ : ℝ} (F : S → Finset (Set Plane))
      (hF : ∀ i C, C ∈ F i →
        C ∈ hyperbolicCyclesInSquare (rotate V μ) ∧ C ⊆ U i) :
      (I : Set S).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro C hCi hCj
    have hCi' := hF i C hCi
    have hCj' := hF j C hCj
    obtain ⟨z, T, hsol, hT, hperiod, hnonconstant, hCeq, hmultiplier⟩ := hCi'.1.1
    have hx : z 0 ∈ C := by rw [hCeq]; exact mem_range_self 0
    have hij' : (i : Set Plane) ≠ j := by
      intro heq
      exact hij (Subtype.ext heq)
    exact Set.disjoint_left.mp (hU i.property j.property hij') (hCi'.2 hx) (hCj'.2 hx)
  let Aall : Finset (Set Plane) := I.biUnion A
  let Ball : Finset (Set Plane) := I.biUnion B
  have hboth : 2 * S.card ≤ Aall.card + Ball.card := by
    change 2 * S.card ≤ (I.biUnion A).card + (I.biUnion B).card
    rw [Finset.card_biUnion (hdisjoint A hA), Finset.card_biUnion (hdisjoint B hB),
      ← Finset.sum_add_distrib]
    calc
      2 * S.card = ∑ _i ∈ I, (2 : ℕ) := by simp [I, Nat.mul_comm]
      _ ≤ ∑ i ∈ I, ((A i).card + (B i).card) :=
        Finset.sum_le_sum fun i _ => hcard i
  have hAall : ∀ C ∈ Aall, C ∈ hyperbolicCyclesInSquare (rotate V t) := by
    intro C hC
    obtain ⟨i, hi, hCi⟩ := Finset.mem_biUnion.mp hC
    exact (hA i C hCi).1
  have hBall : ∀ C ∈ Ball, C ∈ hyperbolicCyclesInSquare (rotate V (-t)) := by
    intro C hC
    obtain ⟨i, hi, hCi⟩ := Finset.mem_biUnion.mp hC
    exact (hB i C hCi).1
  by_cases hgood : S.card ≤ Aall.card
  · exact ⟨t, Aall, by simpa [abs_of_pos ht] using ht,
      by simpa [abs_of_pos ht] using htε, rotate_degreeLE hV t, hgood, hAall⟩
  · have hgoodB : S.card ≤ Ball.card := by omega
    exact ⟨-t, Ball, by simpa [abs_of_pos ht] using ht,
      by simpa [abs_of_pos ht] using htε, rotate_degreeLE hV (-t), hgoodB, hBall⟩

end Hilbert16.Rotation
