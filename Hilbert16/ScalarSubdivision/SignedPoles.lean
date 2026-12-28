import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RegularPoles
/-! # Regular pole factorizations with fixed half-plane index sets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

structure SignedPolynomialFactorizations {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) where
  regular : RegularPolynomialFactorizations f
  halfplanes : ∀ j, FixedPoleHalfplanes (regular.base j) (regular.pole j)

theorem signedPolynomialFactorizations_of_refinement (hRefine : AnalyticCellRefinement)
    {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ} (F : RegularPolynomialFactorizations f) :
    Nonempty (SignedPolynomialFactorizations f) := by
  classical
  have hex (j : Fin F.count) := regularCoefficientStrata_of_refinement hRefine (F.baseDefinable j)
    (fun k p => (F.pole j k p).im) (F.pole_imaginary_definable j)
  let S (j : Fin F.count) := Classical.choice (hex j)
  let I := (j : Fin F.count) × Fin (S j).count
  let e := Fintype.equivFin I
  let atIndex (k : Fin (Fintype.card I)) := e.symm k
  have hsub (k : Fin (Fintype.card I)) :
      (S (atIndex k).1).base (atIndex k).2 ⊆ F.base (atIndex k).1 :=
    (S (atIndex k).1).subset (atIndex k).2
  refine ⟨{
    regular := {
      count := Fintype.card I
      base := fun k => (S (atIndex k).1).base (atIndex k).2
      baseCell := fun k => (S (atIndex k).1).baseCell (atIndex k).2
      baseDefinable := fun k => (S (atIndex k).1).baseDefinable (atIndex k).2
      degree := fun k => F.degree (atIndex k).1
      degree_bounded := fun k => F.degree_bounded (atIndex k).1
      degree_actual := fun k p hp => F.degree_actual (atIndex k).1 p (hsub k hp)
      nonzero := fun k p hp => F.nonzero (atIndex k).1 p (hsub k hp)
      pole := fun k => F.pole (atIndex k).1
      pole_real_definable := fun k r => globallySubanalyticOn_mono
        (F.pole_real_definable (atIndex k).1 r)
        ((S (atIndex k).1).baseDefinable (atIndex k).2) (hsub k)
      pole_imaginary_definable := fun k r => globallySubanalyticOn_mono
        (F.pole_imaginary_definable (atIndex k).1 r)
        ((S (atIndex k).1).baseDefinable (atIndex k).2) (hsub k)
      pole_analytic := fun k r => (F.pole_analytic (atIndex k).1 r).mono (hsub k)
      factorization := fun k p hp => F.factorization (atIndex k).1 p (hsub k hp)
      covers := ?_ }
    halfplanes := ?_ }⟩
  · intro p
    rw [F.covers]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := ((S j).covers p).mp hj
      refine ⟨e ⟨j, k⟩, ?_⟩
      change p ∈ (fun t : I => (S t.1).base t.2) (e.symm (e ⟨j, k⟩))
      exact (congrArg (fun t : I => p ∈ (S t.1).base t.2)
        (e.symm_apply_apply (⟨j, k⟩ : I))).mpr hk
    · rintro ⟨k, hk⟩
      exact ⟨(atIndex k).1, hsub k hk⟩
  · intro k
    exact fixedPoleHalfplanes _ _ ((S (atIndex k).1).coefficient_sign (atIndex k).2)

/-- Separate imaginary-part signs on regular bases before preparing the
pole radii and directions. Source: 09-subdivision.tex:158–170,223–233. -/
theorem signedPolynomialFactorizations {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    Nonempty (SignedPolynomialFactorizations f) := by
  obtain ⟨F⟩ := regularPolynomialFactorizations f
  exact signedPolynomialFactorizations_of_refinement
    Hilbert16.Blueprint.Packages.analytic_cell_refinement F

#print axioms signedPolynomialFactorizations_of_refinement
#print axioms signedPolynomialFactorizations

end Hilbert16.ScalarSubdivision
