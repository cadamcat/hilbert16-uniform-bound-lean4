import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
/-! # Inverting the physical map with retained exogenous inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open ContinuousLinearMap

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Appending the actual independent input to the physical output gives
a square map. Its inverse derivative preserves that input and uses the
physical inverse for the remaining variation. The full inverse norm pays
the physical inverse and the exogenous derivative of the physical map.
Source lines `05-elimination.tex:184–201,375–381,943–968`. -/
theorem retained_inputs_inverse {physical : E × G → E} {z : E × G}
    (smooth : DifferentiableAt ℝ physical z)
    (invertible : (fderiv ℝ physical z ∘L inl ℝ E G).IsInvertible) :
    let A := fderiv ℝ physical z ∘L inl ℝ E G
    let B := fderiv ℝ physical z ∘L inr ℝ E G
    let J := fderiv ℝ (fun x => (physical x, x.2)) z
    J.IsInvertible ∧
      (∀ y, J.inverse y = (A.inverse (y.1 - B y.2), y.2)) ∧
      ‖J.inverse‖ ≤ max (‖A.inverse‖ * (1 + ‖B‖)) 1 := by
  let D := fderiv ℝ physical z
  let A := D ∘L inl ℝ E G
  let B := D ∘L inr ℝ E G
  let J := fderiv ℝ (fun x => (physical x, x.2)) z
  let K := (A.inverse ∘L (fst ℝ E G - B ∘L snd ℝ E G)).prod (snd ℝ E G)
  have invertibleA : A.IsInvertible := invertible
  have forward (x : E × G) : J x = (A x.1 + B x.2, x.2) := by
    have derivative := (smooth.hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).fderiv
    change (fderiv ℝ (fun x => (physical x, x.2)) z) x = _
    rw [derivative]
    change (D x, x.2) = (D (x.1, 0) + D (0, x.2), x.2)
    have split : (x.1, 0) + ((0, x.2) : E × G) = x := by simp
    rw [← map_add, split]
  have backward (y : E × G) : K y = (A.inverse (y.1 - B y.2), y.2) := rfl
  have right : J ∘L K = .id ℝ (E × G) := by
    apply ContinuousLinearMap.ext
    intro y
    change J (K y) = y
    rw [forward, backward]
    simp [invertibleA.self_apply_inverse]
  have left : K ∘L J = .id ℝ (E × G) := by
    apply ContinuousLinearMap.ext
    intro x
    change K (J x) = x
    rw [backward, forward]
    simp [invertibleA.inverse_apply_self]
  have inverse : J.inverse = K := inverse_eq right left
  refine ⟨IsInvertible.of_inverse right left, fun y => ?_, ?_⟩
  · change J.inverse y = _
    rw [inverse, backward]
  · change ‖J.inverse‖ ≤ max (‖A.inverse‖ * (1 + ‖B‖)) 1
    rw [inverse]
    refine opNorm_le_bound _ (zero_le_one.trans (le_max_right _ _)) ?_
    intro y
    have firstLe : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
    have secondLe : ‖y.2‖ ≤ ‖y‖ := le_max_right _ _
    have physicalLe : ‖A.inverse (y.1 - B y.2)‖ ≤ ‖A.inverse‖ * (1 + ‖B‖) * ‖y‖ := by
      calc
        ‖A.inverse (y.1 - B y.2)‖ ≤ ‖A.inverse‖ * ‖y.1 - B y.2‖ := A.inverse.le_opNorm _
        _ ≤ ‖A.inverse‖ * (‖y‖ + ‖B‖ * ‖y‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add firstLe ?_)) (norm_nonneg _)
          exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left secondLe (norm_nonneg _))
        _ = ‖A.inverse‖ * (1 + ‖B‖) * ‖y‖ := by rw [mul_assoc, add_mul, one_mul]
    rw [backward, Prod.norm_def, max_mul_of_nonneg _ _ (norm_nonneg _)]
    exact max_le_max physicalLe (by simpa only [one_mul] using secondLe)

#print axioms retained_inputs_inverse

/-- Appending the physical and retained coordinates preserves the
maximum norm used by the source and image boxes. -/
def appendCoordinates (a e : ℕ) :
    ((Fin a → ℝ) × (Fin e → ℝ)) ≃ₗᵢ[ℝ] (Fin (a + e) → ℝ) where
  toLinearEquiv := {
    toEquiv := Fin.appendEquiv a e
    map_add' := by
      intro x y
      funext i
      exact Fin.addCases (fun j => by simp [Fin.appendEquiv]) (fun j => by simp [Fin.appendEquiv]) i
    map_smul' := by
      intro c x
      funext i
      exact Fin.addCases (fun j => by simp [Fin.appendEquiv]) (fun j => by simp [Fin.appendEquiv]) i }
  norm_map' x := by
    have h := (Fin.appendIsometry (α := ℝ) a e).dist_eq x 0
    change dist (Fin.append x.1 x.2) (Fin.append (0 : Fin a → ℝ) (0 : Fin e → ℝ)) = dist x 0 at h
    have zero : Fin.append (0 : Fin a → ℝ) (0 : Fin e → ℝ) = 0 := by
      funext i
      exact Fin.addCases (fun j => by simp) (fun j => by simp) i
    change ‖Fin.append x.1 x.2‖ = ‖x‖
    simpa only [zero, dist_zero_right] using h

private theorem retained_inputs_inverse_isometry
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (pack : E × G ≃ₗᵢ[ℝ] W) {physical : W → E} {z : W}
    (smooth : DifferentiableAt ℝ physical z) :
    let D := fderiv ℝ (physical ∘ pack) (pack.symm z)
    let A := D ∘L inl ℝ E G
    let B := D ∘L inr ℝ E G
    let J := fderiv ℝ (fun x => pack (physical x, (pack.symm x).2)) z
    A.IsInvertible → J.IsInvertible ∧ ‖J.inverse‖ ≤ max (‖A.inverse‖ * (1 + ‖B‖)) 1 := by
  dsimp only
  intro invertible
  let equiv : (E × G) ≃L[ℝ] W := pack.toContinuousLinearEquiv
  let f : E × G → E := physical ∘ pack
  let pairMap (x : E × G) := (f x, x.2)
  have fDiff : DifferentiableAt ℝ f (pack.symm z) := by
    have atPack : DifferentiableAt ℝ physical (pack (pack.symm z)) := by
      simpa only [pack.apply_symm_apply] using smooth
    exact atPack.comp (pack.symm z) equiv.toContinuousLinearMap.differentiableAt
  have pairDiff : DifferentiableAt ℝ pairMap (pack.symm z) :=
    fDiff.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := pack.symm z)).differentiableAt
  let pairDerivative := fderiv ℝ pairMap (pack.symm z)
  have paired := retained_inputs_inverse fDiff invertible
  have sameMap : (fun x => pack (physical x, (pack.symm x).2)) =
      equiv ∘ (pairMap ∘ equiv.symm) := by
    funext x
    change pack (physical x, (pack.symm x).2) =
      pack (physical (pack (pack.symm x)), (pack.symm x).2)
    rw [pack.apply_symm_apply]
  have pairAlong : HasFDerivAt (pairMap ∘ equiv.symm)
      (pairDerivative ∘L equiv.symm.toContinuousLinearMap) z :=
    pairDiff.hasFDerivAt.comp z equiv.symm.toContinuousLinearMap.hasFDerivAt
  have derivative : fderiv ℝ (fun x => pack (physical x, (pack.symm x).2)) z =
      equiv ∘L (pairDerivative ∘L equiv.symm) := by
    rw [sameMap]
    exact (equiv.toContinuousLinearMap.hasFDerivAt.comp z pairAlong).fderiv
  have inverseNorm : ‖(equiv.toContinuousLinearMap ∘L
      (pairDerivative ∘L equiv.symm.toContinuousLinearMap)).inverse‖ ≤ ‖pairDerivative.inverse‖ := by
    rw [inverse_equiv_comp, inverse_comp_equiv]
    refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    change ‖pack (pairDerivative.inverse (pack.symm x))‖ ≤ _
    rw [pack.norm_map]
    simpa only [pack.symm.norm_map] using pairDerivative.inverse.le_opNorm (pack.symm x)
  rw [derivative]
  refine ⟨?_, ?_⟩
  · rw [isInvertible_equiv_comp, isInvertible_comp_equiv]
    exact paired.1
  exact inverseNorm.trans paired.2.2

/-- The square problem uses the physical output followed by the retained
exogenous inputs. Invertibility and the norm estimate for its derivative
carry through the isometric packing of the two coordinate blocks.
Source lines `05-elimination.tex:184–201,375–381,943–968`. -/
theorem packed_retained_inputs_inverse {a e : ℕ} {physical : (Fin (a + e) → ℝ) → (Fin a → ℝ)}
    {z : Fin (a + e) → ℝ} (smooth : DifferentiableAt ℝ physical z) :
    let pack := appendCoordinates a e
    let D := fderiv ℝ (physical ∘ pack) (pack.symm z)
    let A := D ∘L inl ℝ (Fin a → ℝ) (Fin e → ℝ)
    let B := D ∘L inr ℝ (Fin a → ℝ) (Fin e → ℝ)
    let J := fderiv ℝ (fun x => Fin.append (physical x) (fun i => x (Fin.natAdd a i))) z
    A.IsInvertible → J.IsInvertible ∧ ‖J.inverse‖ ≤ max (‖A.inverse‖ * (1 + ‖B‖)) 1 :=
  retained_inputs_inverse_isometry (appendCoordinates a e) smooth

#print axioms packed_retained_inputs_inverse

end Hilbert16.CleanRoom
