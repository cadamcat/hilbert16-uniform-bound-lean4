import Mathlib.Topology.Algebra.MvPolynomial
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
/-! # Scalar charts where a physical component is nonzero -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def horizontalRegion {d a : ℕ} (A : PolynomialFieldFamily d a) : Set (Space (a + 2)) :=
  {x | 0 < x (Fin.natAdd a 0) + 2 ∧ MvPolynomial.eval x A.first ≠ 0}

def horizontalCoordinate {a : ℕ} (x : Space (a + 2)) : Plane :=
  (x (Fin.natAdd a 0) + 2, x (Fin.natAdd a 1))

def horizontalScalar {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (q : Plane) : ℝ :=
  q.1 * ((A.field p).toFun (q.1 - 2, q.2)).2 /
    ((A.field p).toFun (q.1 - 2, q.2)).1

theorem horizontalRegion_definable {d a : ℕ} (A : PolynomialFieldFamily d a) :
    Preparation.GloballySubanalytic (horizontalRegion A) := by
  have h := Preparation.GloballySubanalytic.polynomial
    (MvPolynomial.X (Fin.natAdd a (0 : Fin 2)) + MvPolynomial.C (2 : ℝ))
  simp_rw [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
  exact h.inter (globallySubanalytic_polynomial_ne A.first)

theorem horizontalCoordinate_append {a : ℕ} (p : Space a) (z : Plane) :
    horizontalCoordinate (Fin.append p (planeCoordinates z)) = (z.1 + 2, z.2) := by
  simp [horizontalCoordinate, planeCoordinates]

theorem horizontalCoordinate_hasFDerivAt (z : Plane) :
    HasFDerivAt (fun w : Plane => (w.1 + 2, w.2))
      (ContinuousLinearMap.id ℝ Plane) z := by
  have heq : (fun w : Plane => (w.1 + 2, w.2)) = (fun w => w + ((2 : ℝ), 0)) := by
    funext w
    exact Prod.ext rfl (add_zero w.2).symm
  rw [heq]
  exact (hasFDerivAt_id (𝕜 := ℝ) z).add_const ((2 : ℝ), 0)

def horizontalPiece {d a : ℕ} (A : PolynomialFieldFamily d a) : ScalarIdentityPiece A where
  region := horizontalRegion A
  region_fiber_open p := by
    have harg : Continuous (fun z : Plane => Fin.append p (planeCoordinates z)) := by
      apply continuous_pi
      intro i
      refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using
          (continuous_const : Continuous (fun _ : Plane => p _))
      · simp only [Fin.append_right]
        fin_cases j <;> simp [planeCoordinates] <;> fun_prop
    have hp := A.first.continuous_eval.comp harg
    simpa [horizontalRegion, planeCoordinates, setOf_and] using
      (isOpen_lt (continuous_const : Continuous (fun _ : Plane => (0 : ℝ)))
        (continuous_fst.add (continuous_const (y := (2 : ℝ))))).inter
        (isOpen_ne_fun hp continuous_const)
  region_definable := horizontalRegion_definable A
  coordinate := horizontalCoordinate
  coordinate_analytic p := by
    simp only [horizontalCoordinate_append]
    intro z hz
    exact (analyticAt_fst.add analyticAt_const).prod analyticAt_snd
  coordinate_definable j := by
    fin_cases j
    · have h := globallySubanalytic_polynomialGraphOn (horizontalRegion_definable A)
        (MvPolynomial.X (Fin.natAdd a 0) + MvPolynomial.C (2 : ℝ))
      simp_rw [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
      exact h
    · simpa [horizontalCoordinate] using
        globallySubanalytic_polynomialGraphOn (horizontalRegion_definable A)
          (MvPolynomial.X (Fin.natAdd a 1))
  chart_regular p z hz := by
    simp only [horizontalCoordinate_append]
    rw [(horizontalCoordinate_hasFDerivAt z).fderiv]
    exact Function.bijective_id
  chart_injective p := by
    intro z hz w hw h
    simp only [horizontalCoordinate_append] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) h.2
  positive_clock x hx := hx.1
  scalar := horizontalScalar A
  clockVelocity x := MvPolynomial.eval x A.first
  clock_velocity p z hz := by
    simp only [horizontalCoordinate_append]
    rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add_const (2 : ℝ) |>.fderiv]
    exact (congrArg Prod.fst (A.evaluation p z)).symm
  clock_nonzero x hx := hx.2
  field_identity p z hz := by
    have hclock : ((A.field p).toFun z).1 ≠ 0 := by
      rw [A.evaluation]
      exact hz.2
    simp only [horizontalCoordinate_append, fderiv_snd]
    dsimp [horizontalScalar]
    simp only [add_sub_cancel_right, Prod.mk.eta]
    have hP : MvPolynomial.eval (Fin.append p (planeCoordinates z)) A.first =
        ((A.field p).toFun z).1 := by
      simpa only using (congrArg Prod.fst (A.evaluation p z)).symm
    rw [hP]
    exact (mul_div_cancel₀ _ hclock).symm

theorem horizontalPiece_mem_of_square {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (z : Plane) (hz : z ∈ square) (hP : ((A.field p).toFun z).1 ≠ 0) :
    Fin.append p (planeCoordinates z) ∈ (horizontalPiece A).region := by
  constructor
  · simp only [Fin.append_right, planeCoordinates, Matrix.cons_val_zero]
    have h := (abs_lt.mp hz.1).1
    linarith
  · simpa only [A.evaluation] using hP

#print axioms horizontalPiece

def verticalRegion {d a : ℕ} (A : PolynomialFieldFamily d a) : Set (Space (a + 2)) :=
  {x | 0 < x (Fin.natAdd a 1) + 2 ∧ MvPolynomial.eval x A.second ≠ 0}

def verticalCoordinate {a : ℕ} (x : Space (a + 2)) : Plane :=
  (x (Fin.natAdd a 1) + 2, x (Fin.natAdd a 0))

def verticalScalar {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (q : Plane) : ℝ :=
  q.1 * ((A.field p).toFun (q.2, q.1 - 2)).1 /
    ((A.field p).toFun (q.2, q.1 - 2)).2

theorem verticalRegion_definable {d a : ℕ} (A : PolynomialFieldFamily d a) :
    Preparation.GloballySubanalytic (verticalRegion A) := by
  have h := Preparation.GloballySubanalytic.polynomial
    (MvPolynomial.X (Fin.natAdd a (1 : Fin 2)) + MvPolynomial.C (2 : ℝ))
  simp_rw [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
  exact h.inter (globallySubanalytic_polynomial_ne A.second)

theorem verticalCoordinate_append {a : ℕ} (p : Space a) (z : Plane) :
    verticalCoordinate (Fin.append p (planeCoordinates z)) = (z.2 + 2, z.1) := by
  simp [verticalCoordinate, planeCoordinates]

def verticalPiece {d a : ℕ} (A : PolynomialFieldFamily d a) : ScalarIdentityPiece A where
  region := verticalRegion A
  region_fiber_open p := by
    have harg : Continuous (fun z : Plane => Fin.append p (planeCoordinates z)) := by
      apply continuous_pi
      intro i
      refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using
          (continuous_const : Continuous (fun _ : Plane => p _))
      · simp only [Fin.append_right]
        fin_cases j <;> simp [planeCoordinates] <;> fun_prop
    have hq := A.second.continuous_eval.comp harg
    simpa [verticalRegion, planeCoordinates, setOf_and] using
      (isOpen_lt (continuous_const : Continuous (fun _ : Plane => (0 : ℝ)))
        (continuous_snd.add (continuous_const (y := (2 : ℝ))))).inter
        (isOpen_ne_fun hq continuous_const)
  region_definable := verticalRegion_definable A
  coordinate := verticalCoordinate
  coordinate_analytic p := by
    simp only [verticalCoordinate_append]
    intro z hz
    exact (analyticAt_snd.add analyticAt_const).prod analyticAt_fst
  coordinate_definable j := by
    fin_cases j
    · have h := globallySubanalytic_polynomialGraphOn (verticalRegion_definable A)
        (MvPolynomial.X (Fin.natAdd a 1) + MvPolynomial.C (2 : ℝ))
      simp_rw [MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
      exact h
    · simpa [verticalCoordinate] using
        globallySubanalytic_polynomialGraphOn (verticalRegion_definable A)
          (MvPolynomial.X (Fin.natAdd a 0))
  chart_regular p z hz := by
    simp only [verticalCoordinate_append]
    rw [((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).add_const (2 : ℝ)).prodMk
      hasFDerivAt_fst |>.fderiv]
    change Function.Bijective (Prod.swap : Plane → Plane)
    exact (show Function.Involutive (Prod.swap : Plane → Plane) from fun _ => rfl).bijective
  chart_injective p := by
    intro z hz w hw h
    simp only [verticalCoordinate_append, Prod.mk.injEq] at h
    exact Prod.ext h.2 (add_right_cancel h.1)
  positive_clock x hx := hx.1
  scalar := verticalScalar A
  clockVelocity x := MvPolynomial.eval x A.second
  clock_velocity p z hz := by
    simp only [verticalCoordinate_append]
    rw [(hasFDerivAt_snd (𝕜 := ℝ) (p := z)).add_const (2 : ℝ) |>.fderiv]
    exact (congrArg Prod.snd (A.evaluation p z)).symm
  clock_nonzero x hx := hx.2
  field_identity p z hz := by
    have hclock : ((A.field p).toFun z).2 ≠ 0 := by
      rw [A.evaluation]
      exact hz.2
    simp only [verticalCoordinate_append, fderiv_fst]
    dsimp [verticalScalar]
    simp only [add_sub_cancel_right, Prod.mk.eta]
    have hQ : MvPolynomial.eval (Fin.append p (planeCoordinates z)) A.second =
        ((A.field p).toFun z).2 := by
      simpa only using (congrArg Prod.snd (A.evaluation p z)).symm
    rw [hQ]
    exact (mul_div_cancel₀ _ hclock).symm

theorem verticalPiece_mem_of_square {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (z : Plane) (hz : z ∈ square) (hQ : ((A.field p).toFun z).2 ≠ 0) :
    Fin.append p (planeCoordinates z) ∈ (verticalPiece A).region := by
  constructor
  · simp only [Fin.append_right, planeCoordinates, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h := (abs_lt.mp hz.2).1
    linarith
  · simpa only [A.evaluation] using hQ

/-- The two component charts cover every nonsingular point in the square.
Source: 09-subdivision.tex:148–158. -/
theorem physicalPieces_cover {d a : ℕ} (A : PolynomialFieldFamily d a)
    (p : Space a) (z : Plane) (hz : z ∈ square) (hV : (A.field p).toFun z ≠ 0) :
    Fin.append p (planeCoordinates z) ∈ (horizontalPiece A).region ∨
      Fin.append p (planeCoordinates z) ∈ (verticalPiece A).region := by
  by_cases hP : ((A.field p).toFun z).1 ≠ 0
  · exact Or.inl (horizontalPiece_mem_of_square A p z hz hP)
  · right
    apply verticalPiece_mem_of_square A p z hz
    intro hQ
    exact hV (Prod.ext (not_ne_iff.mp hP) hQ)

#print axioms verticalPiece
#print axioms physicalPieces_cover

end Hilbert16.ScalarSubdivision
