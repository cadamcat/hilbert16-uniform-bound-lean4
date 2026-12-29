import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SheetReads
/-! # The horizontal derivative along a sheet

Along a holomorphic input, the horizontal derivative of a function at a point of a sheet is that along any holomorphic
curve with the same value and the same vertical derivative there, plus the derivative of the function in the
anti-holomorphic direction of the sheet. That direction lies in the unknown only, and it is the first derivative of the
sheet applied to the derivative of the input and to its rotation. A first derivative of a sheet whose single
derivatives are bounded is bounded on every vector by the components which the sheet reads.
Source: `04-calculus.tex:22–31,407–447,944–963`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

section Split

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

end Split

section GraphInput

variable {n k q : ℕ}

theorem ordinaryGraphInput_add (y y' : ComplexSpace (n + k)) (x x' : ComplexSpace q) :
    ordinaryGraphInput (y + y') (x + x') = ordinaryGraphInput y x + ordinaryGraphInput y' x' := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) l <;>
      simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right, Pi.add_apply]
  · simp only [ordinaryGraphInput, Fin.append_right, Pi.add_apply]

theorem ordinaryGraphInput_smul (c : ℂ) (y : ComplexSpace (n + k)) (x : ComplexSpace q) :
    ordinaryGraphInput (c • y) (c • x) = c • ordinaryGraphInput y x := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) l <;>
      simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right, Pi.smul_apply]
  · simp only [ordinaryGraphInput, Fin.append_right, Pi.smul_apply]

/-- The graph input as a real linear map of the input and the unknown. -/
def graphInputLinear (n k q : ℕ) : (ComplexSpace (n + k) × ComplexSpace q) →ₗ[ℝ] ComplexSpace ((n + q) + k) where
  toFun v := ordinaryGraphInput v.1 v.2
  map_add' v w := ordinaryGraphInput_add v.1 w.1 v.2 w.2
  map_smul' c v := by
    change ordinaryGraphInput ((c : ℂ) • v.1) ((c : ℂ) • v.2) = (c : ℂ) • ordinaryGraphInput v.1 v.2
    exact ordinaryGraphInput_smul (c : ℂ) v.1 v.2

/-- The graph input as a continuous real linear map of the input and the unknown. -/
def graphInputCLM (n k q : ℕ) : (ComplexSpace (n + k) × ComplexSpace q) →L[ℝ] ComplexSpace ((n + q) + k) :=
  LinearMap.toContinuousLinearMap (graphInputLinear n k q)

end GraphInput

section Directions

variable {p q : ℕ}

theorem fderiv_apply_coordinate {φ : ComplexSpace p → ComplexSpace q} {y : ComplexSpace p}
    (hφ : DifferentiableAt ℝ φ y) (v : ComplexSpace p) (j : Fin q) :
    fderiv ℝ φ y v j = fderiv ℝ (fun x => φ x j) y v := by
  have h : HasFDerivAt (fun x => φ x j) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℂ) j).comp
      (fderiv ℝ φ y)) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℂ) j).hasFDerivAt.comp y hφ.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- A single derivative of a vector function is its derivative in the direction of one coordinate. -/
theorem complexVectorJet_single {φ : ComplexSpace p → ComplexSpace q} {y : ComplexSpace p}
    (hφ : DifferentiableAt ℝ φ y) (c : Fin p) (imaginary : Bool) :
    complexVectorJet [(c, imaginary)] φ y = fderiv ℝ φ y (Pi.single c (if imaginary then Complex.I else 1)) := by
  funext j
  rw [fderiv_apply_coordinate hφ]
  rfl

/-- A first derivative whose single derivatives are bounded, and vanish in the directions of a set of coordinates, is
bounded on every vector by the other components. Source: `04-calculus.tex:944–955`. -/
theorem fderiv_le_of_single {φ : ComplexSpace p → ComplexSpace q} {y : ComplexSpace p} (hφ : DifferentiableAt ℝ φ y)
    {C : ℝ} (early : Finset (Fin p))
    (bound : ∀ c, c ∉ early → ∀ imaginary : Bool, ‖complexVectorJet [(c, imaginary)] φ y‖ ≤ C)
    (zero : ∀ c, c ∈ early → ∀ imaginary : Bool, complexVectorJet [(c, imaginary)] φ y = 0)
    (v : ComplexSpace p) :
    ‖fderiv ℝ φ y v‖ ≤ ∑ c, if c ∈ early then 0 else 2 * C * ‖v c‖ := by
  classical
  have decompose : v = ∑ c, ((v c).re • (Pi.single c (1 : ℂ) : ComplexSpace p) + (v c).im • (Pi.single c Complex.I : ComplexSpace p)) := by
    funext a
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · simp only [if_true, Complex.real_smul, mul_one]
      exact (Complex.re_add_im (v a)).symm
    · intro c _ hc
      simp [Ne.symm hc]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have each (c : Fin p) : ‖fderiv ℝ φ y ((v c).re • (Pi.single c (1 : ℂ) : ComplexSpace p) + (v c).im • (Pi.single c Complex.I : ComplexSpace p))‖ ≤
      if c ∈ early then 0 else 2 * C * ‖v c‖ := by
    have one := complexVectorJet_single hφ c false
    have eye := complexVectorJet_single hφ c true
    simp only [Bool.false_eq_true, if_false, if_true] at one eye
    rw [map_add, map_smul, map_smul]
    by_cases hc : c ∈ early
    · rw [if_pos hc, ← one, ← eye, zero c hc false, zero c hc true, smul_zero, smul_zero, add_zero, norm_zero]
    · rw [if_neg hc]
      have C0 : 0 ≤ C := (norm_nonneg _).trans (bound c hc false)
      have re := Complex.abs_re_le_norm (v c)
      have im := Complex.abs_im_le_norm (v c)
      calc _ ≤ ‖(v c).re • fderiv ℝ φ y (Pi.single c (1 : ℂ) : ComplexSpace p)‖ + ‖(v c).im • fderiv ℝ φ y (Pi.single c Complex.I : ComplexSpace p)‖ :=
            norm_add_le _ _
        _ = |(v c).re| * ‖fderiv ℝ φ y (Pi.single c (1 : ℂ) : ComplexSpace p)‖ + |(v c).im| * ‖fderiv ℝ φ y (Pi.single c Complex.I : ComplexSpace p)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖v c‖ * C + ‖v c‖ * C := by
            rw [← one, ← eye]
            exact add_le_add (mul_le_mul re (bound c hc false) (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul im (bound c hc true) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * C * ‖v c‖ := by ring
  calc ‖fderiv ℝ φ y v‖ = ‖∑ c, fderiv ℝ φ y ((v c).re • (Pi.single c (1 : ℂ) : ComplexSpace p) + (v c).im • (Pi.single c Complex.I : ComplexSpace p))‖ := by
        rw [← map_sum, ← decompose]
    _ ≤ ∑ c, ‖fderiv ℝ φ y ((v c).re • (Pi.single c (1 : ℂ) : ComplexSpace p) + (v c).im • (Pi.single c Complex.I : ComplexSpace p))‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun c _ => each c

end Directions

end Hilbert16.CleanRoom
