import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FiniteInteriorCover
import Hilbert16.ScalarSubdivision.RegularStateCuts
/-! # Finite signed nearest-center regions and their interiors -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def stateSign (b : Bool) : ℝ := if b then 1 else -1

theorem stateSign_sign (b : Bool) : stateSign b = 1 ∨ stateSign b = -1 := by
  cases b <;> simp [stateSign]

def rawNearestRegion {X : Type*} {q : ℕ} (U : Set X) (g : Fin q → X → ℝ)
    (i : Fin q × Bool) : Set X :=
  {x | x ∈ U ∧ (∀ k, (g i.1 x) ^ 2 ≤ (g k x) ^ 2) ∧ 0 ≤ stateSign i.2 * g i.1 x}

theorem rawNearestRegion_cover {X : Type*} {q : ℕ} (hq : 0 < q)
    (U : Set X) (g : Fin q → X → ℝ) (x : X) (hx : x ∈ U) :
    ∃ i, x ∈ rawNearestRegion U g i := by
  classical
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨k, _, hmin⟩ := Set.exists_min_image (univ : Set (Fin q))
    (fun k => (g k x) ^ 2) (Set.toFinite _) (Set.univ_nonempty)
  by_cases h : 0 ≤ g k x
  · exact ⟨(k, true), hx, (fun j => hmin j (mem_univ _)), by simpa [stateSign] using h⟩
  · exact ⟨(k, false), hx, (fun j => hmin j (mem_univ _)), by simp [stateSign]; linarith⟩

theorem rawNearestRegion_relative_closed {X : Type*} [TopologicalSpace X] {q : ℕ}
    {U : Set X} (hU : IsOpen U) (g : Fin q → X → ℝ)
    (hg : ∀ k, ContinuousOn (g k) U) (i : Fin q × Bool) :
    IsOpen (U \ rawNearestRegion U g i) := by
  let C : Set (Fin q → ℝ) :=
    {v | (∀ k, v i.1 ^ 2 ≤ v k ^ 2) ∧ 0 ≤ stateSign i.2 * v i.1}
  have hC : IsClosed C := by
    have hsq : IsClosed {v : Fin q → ℝ | ∀ k, v i.1 ^ 2 ≤ v k ^ 2} := by
      simpa only [setOf_forall, Pi.pow_apply] using isClosed_iInter
        (fun k : Fin q => isClosed_le ((continuous_apply i.1).pow 2) ((continuous_apply k).pow 2))
    exact hsq.inter (isClosed_le continuous_const (continuous_const.mul (continuous_apply i.1)))
  have htuple : ContinuousOn (fun x => (fun k => g k x)) U := continuousOn_pi.mpr hg
  convert htuple.isOpen_inter_preimage hU hC.isOpen_compl using 1
  ext x
  by_cases hx : x ∈ U <;> simp [rawNearestRegion, C, hx]

theorem rawNearestRegion_frontier_cover {q : ℕ} (hq : 0 < q) {U : Set Plane}
    (hU : IsOpen U) (g : Fin q → Plane → ℝ) (hg : ∀ k, ContinuousOn (g k) U)
    (x : Plane) (hx : x ∈ U) :
    ∃ i, x ∈ interior (rawNearestRegion U g i) ∨
      x ∈ frontier (interior (rawNearestRegion U g i)) := by
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact finite_relative_closed_cover_frontiers hU (rawNearestRegion U g)
    (rawNearestRegion_relative_closed hU g hg) (rawNearestRegion_cover hq U g) hx

theorem rawNearestRegion_interior_positive {q : ℕ} {U : Set Plane}
    (g : Fin q → Plane → ℝ) (i : Fin q × Bool) {x : Plane}
    (hx : x ∈ interior (rawNearestRegion U g i))
    (hderiv : fderiv ℝ (fun y => stateSign i.2 * g i.1 y) x ≠ 0) :
    0 < stateSign i.2 * g i.1 x :=
  positive_of_interior_nonneg_of_fderiv_ne_zero
    (interior_mono (fun _ hy => hy.2.2) hx) hderiv

theorem globallySubanalytic_polynomial_nonneg {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    GloballySubanalytic {x : Space n | 0 ≤ MvPolynomial.eval x P} := by
  convert (GloballySubanalytic.polynomial (-P)).compl using 1
  ext x
  simp

theorem rawNearestRegion_definable {n q : ℕ} {U : Set (Space n)}
    (hU : GloballySubanalytic U) (g : Fin q → Space n → ℝ)
    (hg : ∀ k, GloballySubanalyticOn U (g k)) (i : Fin q × Bool) :
    GloballySubanalytic (rawNearestRegion U g i) := by
  have hsq := globallySubanalytic_forall_fin
    (fun k : Fin q => {v : Space q | v i.1 ^ 2 ≤ v k ^ 2}) (fun k => by
      convert globallySubanalytic_polynomial_nonneg (n := q)
        ((MvPolynomial.X k) ^ 2 - (MvPolynomial.X i.1) ^ 2) using 1
      ext v
      simp [sub_nonneg])
  have hsign : GloballySubanalytic {v : Space q | 0 ≤ stateSign i.2 * v i.1} := by
    convert globallySubanalytic_polynomial_nonneg (n := q)
      (MvPolynomial.C (stateSign i.2) * MvPolynomial.X i.1) using 1
    ext v
    simp
  exact globallySubanalytic_definable_preimage hU g hg (hsq.inter hsign)

#print axioms rawNearestRegion_frontier_cover
#print axioms rawNearestRegion_definable

end Hilbert16.ScalarSubdivision
