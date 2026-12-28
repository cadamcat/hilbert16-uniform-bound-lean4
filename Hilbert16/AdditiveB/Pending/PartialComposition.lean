import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.LateralDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels
/-! # Compositions of a truncated formal family at a point -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Put `X := additiveBFormalArguments G S upper q R x`, `h := exp (-L x.1.2.1)`.
(i) `additiveBFieldValue G S upper q R x fast v = residualFormalFieldValue S X fast v` for all
`fast, v` (unfold both; `Fin.append_left` / `Fin.append_right`: the profile slots of `X` are
`lateralSlowProfiles G S.slow upper q R x.1`, its ordinary slots are those of `x.1.2.2`, and
`formalState S X = x.2`), hence `additiveBFieldTaylor G S upper q R x = residualFormalTaylor S X`.
(ii) `additiveBFormalArguments G S upper q R (x.1, u') = additiveBSlowState S X u'` (funext,
`Fin.append` cases), so the family at `(x.1, u')` is `Σ_{j<J} h^j c_j (additiveBSlowState S X u')`
and, with the differentiability hypothesis, its state derivative at `x.2` is
`(residualTruncation (fun j => formalStateDeriv S (c true ν j) X) J).eval h` (`deriv_sum`,
`deriv_const_mul`, `formalStateDeriv` unfolds to that derivative since
`formalState S X = x.2`).
(iii) `Polynomial.eval h` is a ring hom `ℂ[X] →+* ℂ`; mapping `ringFastPolynomial` and the
`MvPolynomial.eval₂Hom` substitution coefficientwise through it gives the complex formulas
(`MvPolynomial.coeff_map`, `MvPolynomial.map_eval₂Hom`-type naturality, `map_sum`,
`MvPolynomial.map_monomial`), and over `ℂ` `ringCompositionCoefficient` /
`ringConvolutionCoefficient` are `additiveBCompositionCoefficient` / `additiveBDriftProduct`
(`finiteFastPolynomial` = `ringFastPolynomial`, compare `FormalCompositionCongr.lean`). -/

private lemma ringFastPolynomial_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    {n : ℕ} (f : R →+* S) (N : ℕ) (c : (Fin n → ℕ) → R) :
    MvPolynomial.map f (ringFastPolynomial N c) =
      ringFastPolynomial N (fun μ => f (c μ)) := by
  classical
  simp [ringFastPolynomial]

private lemma eval_ringCompositionCoefficient {n : ℕ}
    (F : (Fin (n + 1) → ℕ) → Polynomial ℂ)
    (t : (Fin n → ℕ) → Polynomial ℂ) (μ : Fin n → ℕ) (h : ℂ) :
    (ringCompositionCoefficient F t μ).eval h =
      ringCompositionCoefficient (fun α => (F α).eval h) (fun ν => (t ν).eval h) μ := by
  classical
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let f : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom h
  let φ : MvPolynomial (Fin n) (Polynomial ℂ) →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.map f
  let P := ringFastPolynomial N F
  let T := ringFastPolynomial N t
  let g : Fin (n + 1) → MvPolynomial (Fin n) (Polynomial ℂ) := fun i =>
    if hi : i.val < n then MvPolynomial.X ⟨i.val, hi⟩ else T
  let g' : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
    if hi : i.val < n then MvPolynomial.X ⟨i.val, hi⟩
    else ringFastPolynomial N (fun ν => (t ν).eval h)
  have hfP : MvPolynomial.map f P = ringFastPolynomial N (fun α => (F α).eval h) := by
    simpa [f, P] using ringFastPolynomial_map f N F
  have hfT : φ T = ringFastPolynomial N (fun ν => (t ν).eval h) := by
    simpa [f, φ, T] using ringFastPolynomial_map f N t
  have hg : ∀ i, φ (g i) = g' i := by
    intro i
    by_cases hi : i.val < n
    · simp [g, g', φ, hi]
    · simpa [g, g', φ, hi, T] using hfT
  have hmap : φ (MvPolynomial.eval₂Hom MvPolynomial.C g P) =
      MvPolynomial.eval₂Hom MvPolynomial.C g'
        (MvPolynomial.map f P) := by
    calc
      φ (MvPolynomial.eval₂Hom MvPolynomial.C g P) =
          MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C) (fun i => φ (g i)) P :=
            MvPolynomial.map_eval₂Hom MvPolynomial.C g φ P
      _ = MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C) g' P := by
        apply MvPolynomial.eval₂Hom_congr
        · rfl
        · exact funext hg
        · rfl
      _ = MvPolynomial.eval₂Hom MvPolynomial.C g' (MvPolynomial.map f P) := by
        change MvPolynomial.eval₂ ((MvPolynomial.map f).comp MvPolynomial.C) g' P = _
        exact MvPolynomial.eval₂_map_comp_C f g' P
  change f ((MvPolynomial.eval₂Hom MvPolynomial.C g P).coeff m) =
    (MvPolynomial.eval₂Hom MvPolynomial.C g'
      (ringFastPolynomial N (fun α => (F α).eval h))).coeff m
  calc
    f ((MvPolynomial.eval₂Hom MvPolynomial.C g P).coeff m) =
        (φ (MvPolynomial.eval₂Hom MvPolynomial.C g P)).coeff m := by
          symm
          exact MvPolynomial.coeff_map f _ m
    _ = (MvPolynomial.eval₂Hom MvPolynomial.C g'
        (MvPolynomial.map f P)).coeff m := by rw [hmap]
    _ = (MvPolynomial.eval₂Hom MvPolynomial.C g'
        (ringFastPolynomial N (fun α => (F α).eval h))).coeff m := by rw [hfP]

private lemma eval_ringConvolutionCoefficient {n : ℕ}
    (a b : (Fin n → ℕ) → Polynomial ℂ) (μ : Fin n → ℕ) (h : ℂ) :
    (ringConvolutionCoefficient a b μ).eval h =
      ringConvolutionCoefficient (fun ν => (a ν).eval h) (fun ν => (b ν).eval h) μ := by
  classical
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let f : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom h
  let A := ringFastPolynomial N a
  let B := ringFastPolynomial N b
  change f ((A * B).coeff m) =
    (ringFastPolynomial N (fun ν => f (a ν)) *
      ringFastPolynomial N (fun ν => f (b ν))).coeff m
  calc
    f ((A * B).coeff m) = (MvPolynomial.map f (A * B)).coeff m := by
      symm
      exact MvPolynomial.coeff_map f _ m
    _ = (ringFastPolynomial N (fun ν => (a ν).eval h) *
        ringFastPolynomial N (fun ν => (b ν).eval h)).coeff m := by
      rw [map_mul, ringFastPolynomial_map, ringFastPolynomial_map]
      simp [f]

private lemma additiveBFormalArguments_slowState {S : AdditiveBSpec}
    (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (u : ℂ) :
    additiveBFormalArguments G S upper q R (x.1, u) =
      additiveBSlowState S (additiveBFormalArguments G S upper q R x) u := by
  simp [additiveBFormalArguments, additiveBSlowState]

private lemma formalState_additiveBFormalArguments {S : AdditiveBSpec}
    (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S) :
    formalState S (additiveBFormalArguments G S upper q R x) = x.2 := by
  simp [formalState, additiveBFormalArguments]

private lemma additiveBFieldValue_eq_residualFormalFieldValue {S : AdditiveBSpec}
    (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (fast : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) :
    additiveBFieldValue G S upper q R x fast v =
      residualFormalFieldValue S (additiveBFormalArguments G S upper q R x) fast v := by
  simp [additiveBFieldValue, residualFormalFieldValue, formalProfiles, formalState,
    additiveBFormalArguments]

private lemma additiveBFieldTaylor_eq_residualFormalTaylor {S : AdditiveBSpec}
    (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    additiveBFieldTaylor G S upper q R x α =
      residualFormalTaylor S (additiveBFormalArguments G S upper q R x) α := by
  unfold additiveBFieldTaylor residualFormalTaylor
  congr 2
  funext y
  rw [additiveBFieldValue_eq_residualFormalFieldValue,
    formalState_additiveBFormalArguments]

private lemma residualPartialFamily_stateDeriv {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (c : AdditiveBFormalArray S) (J : ℕ)
    (upper : Bool) (q R : ℝ) (μ : AdditiveFastIndex S) (x : AdditiveBPoint S)
    (hc : ∀ j < J, DifferentiableAt ℂ (c true μ j)
      (additiveBFormalArguments T.geometry S upper q R x)) :
    deriv (fun u => residualPartialFamily T c true J upper q R μ (x.1, u)) x.2 =
      (residualTruncation (fun j => formalStateDeriv S (c true μ j)
        (additiveBFormalArguments T.geometry S upper q R x)) J).eval
        (Complex.exp (-T.geometry.logarithm upper q R x.1.2.1)) := by
  classical
  let X := additiveBFormalArguments T.geometry S upper q R x
  let h := Complex.exp (-T.geometry.logarithm upper q R x.1.2.1)
  have hstate : formalState S X = x.2 := by
    simpa [X] using formalState_additiveBFormalArguments T.geometry upper q R x
  have hslowAt : additiveBSlowState S X (formalState S X) = X := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [additiveBSlowState, formalState]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simp [additiveBSlowState, formalState]
      · simp [additiveBSlowState, formalState]
  have hslowD : DifferentiableAt ℂ (fun u => additiveBSlowState S X u)
      (formalState S X) := by
    unfold additiveBSlowState
    rw [differentiableAt_pi]
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      fun_prop
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_right, Fin.append_left]
        fun_prop
      · simp only [Fin.append_right, Fin.append_right]
        fun_prop
  have hcoeffD (j : ℕ) (hj : j < J) :
      DifferentiableAt ℂ (fun u => c true μ j (additiveBSlowState S X u))
        (formalState S X) := by
    have hAt : DifferentiableAt ℂ (c true μ j)
        (additiveBSlowState S X (formalState S X)) := by
      simpa [hslowAt] using hc j hj
    have hcomp := DifferentiableAt.comp (formalState S X) hAt hslowD
    convert hcomp using 1 <;> rfl
  have htermD (j : ℕ) (hj : j < J) :
      DifferentiableAt ℂ (fun u => h ^ j * c true μ j (additiveBSlowState S X u))
        (formalState S X) := by
    have hfd := (hcoeffD j hj).hasFDerivAt
    exact (hfd.const_smul (h ^ j)).differentiableAt
  have htermF (j : ℕ) (hj : j < J) :
      fderiv ℂ (fun u => h ^ j * c true μ j (additiveBSlowState S X u))
        (formalState S X) =
      (h ^ j) • fderiv ℂ (fun u => c true μ j (additiveBSlowState S X u))
        (formalState S X) := by
    exact ((hcoeffD j hj).hasFDerivAt.const_smul (h ^ j)).fderiv
  have hterm1 (j : ℕ) (hj : j < J) :
      (fderiv ℂ (fun u => h ^ j * c true μ j (additiveBSlowState S X u))
        (formalState S X)) 1 = h ^ j *
      formalStateDeriv S (c true μ j) X := by
    rw [htermF j hj]
    change ((h ^ j) • fderiv ℂ (fun u => c true μ j (additiveBSlowState S X u))
        (formalState S X)) 1 = h ^ j *
      (fderiv ℂ (fun u => c true μ j (additiveBSlowState S X u))
        (formalState S X)) 1
    simp
  have hsumF :
      fderiv ℂ (fun u => ∑ j ∈ Finset.range J,
        h ^ j * c true μ j (additiveBSlowState S X u)) (formalState S X) =
      ∑ j ∈ Finset.range J,
        fderiv ℂ (fun u => h ^ j * c true μ j (additiveBSlowState S X u))
          (formalState S X) := by
    apply fderiv_fun_sum
    intro j hj
    exact htermD j (Finset.mem_range.mp hj)
  have hsumDeriv :
      deriv (fun u => ∑ j ∈ Finset.range J,
        h ^ j * c true μ j (additiveBSlowState S X u)) (formalState S X) =
      ∑ j ∈ Finset.range J, h ^ j * formalStateDeriv S (c true μ j) X := by
    have hsumOne := congrArg (fun D : ℂ →L[ℂ] ℂ => D 1) hsumF
    simp only [sum_apply] at hsumOne
    calc
      deriv (fun u => ∑ j ∈ Finset.range J,
          h ^ j * c true μ j (additiveBSlowState S X u)) (formalState S X) =
        ∑ j ∈ Finset.range J,
          (fderiv ℂ (fun u => h ^ j * c true μ j (additiveBSlowState S X u))
            (formalState S X)) 1 := hsumOne
      _ = ∑ j ∈ Finset.range J, h ^ j * formalStateDeriv S (c true μ j) X := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm1 j (Finset.mem_range.mp hj)
  have hfun : (fun u => residualPartialFamily T c true J upper q R μ (x.1, u)) =
      (fun u => ∑ j ∈ Finset.range J,
        h ^ j * c true μ j (additiveBSlowState S X u)) := by
    funext u
    change (∑ j ∈ Finset.range J, h ^ j * c true μ j
      (additiveBFormalArguments T.geometry S upper q R (x.1, u))) = _
    rw [additiveBFormalArguments_slowState T.geometry upper q R x u]
  rw [hfun, ← hstate, hsumDeriv]
  rw [residualTruncation, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact mul_comm _ _

/-- At a point, the truncated formal families are the evaluations at `h = exp (-log w)` of the
truncations at the lateral arguments, and so are their composed field and their drift product:
the field's Taylor coefficients at the point are the formal ones at the lateral arguments.
Source: `06-additive.tex:255–265,475–493`. -/
theorem residualPartialFamily_composition {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (c : AdditiveBFormalArray S) (J : ℕ) (upper : Bool)
    (q R : ℝ) (μ : AdditiveFastIndex S) (x : AdditiveBPoint S)
    (hc : ∀ (ν : AdditiveFastIndex S), ∀ j < J, DifferentiableAt ℂ (c true ν j)
      (additiveBFormalArguments T.geometry S upper q R x)) :
    (∀ kind, residualPartialFamily T c kind J upper q R μ x =
      (residualTruncation (fun j => c kind μ j
          (additiveBFormalArguments T.geometry S upper q R x)) J).eval
        (Complex.exp (-T.geometry.logarithm upper q R x.1.2.1))) ∧
    additiveBCompositionCoefficient T.geometry S upper q R
        (residualPartialFamily T c true J upper q R) μ x =
      (ringCompositionCoefficient (fun α => Polynomial.C (residualFormalTaylor S
          (additiveBFormalArguments T.geometry S upper q R x) α))
        (fun ν => residualTruncation (fun j => c true ν j
          (additiveBFormalArguments T.geometry S upper q R x)) J) μ).eval
        (Complex.exp (-T.geometry.logarithm upper q R x.1.2.1)) ∧
    additiveBDriftProduct S (residualPartialFamily T c true J upper q R)
        (residualPartialFamily T c false J upper q R) μ x =
      (ringConvolutionCoefficient
        (fun ν => residualTruncation (fun j => formalStateDeriv S (c true ν j)
          (additiveBFormalArguments T.geometry S upper q R x)) J)
        (fun ν => residualTruncation (fun j => c false ν j
          (additiveBFormalArguments T.geometry S upper q R x)) J) μ).eval
        (Complex.exp (-T.geometry.logarithm upper q R x.1.2.1)) := by
  classical
  let X := additiveBFormalArguments T.geometry S upper q R x
  let h := Complex.exp (-T.geometry.logarithm upper q R x.1.2.1)
  have hfamily (kind : Bool) (ν : AdditiveFastIndex S) :
      residualPartialFamily T c kind J upper q R ν x =
        (residualTruncation (fun j => c kind ν j X) J).eval h := by
    change (∑ j ∈ Finset.range J, h ^ j * c kind ν j X) =
      (∑ j ∈ Finset.range J,
        Polynomial.C (c kind ν j X) * Polynomial.X ^ j).eval h
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact mul_comm _ _
  have hfield (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
      additiveBFieldTaylor T.geometry S upper q R x α =
        residualFormalTaylor S X α := by
    simpa [X] using additiveBFieldTaylor_eq_residualFormalTaylor
      T.geometry upper q R x α
  have hderivative (ν : AdditiveFastIndex S) :
      deriv (fun u => residualPartialFamily T c true J upper q R ν (x.1, u)) x.2 =
        (residualTruncation (fun j => formalStateDeriv S (c true ν j) X) J).eval h := by
    simpa [X, h] using residualPartialFamily_stateDeriv T c J upper q R ν x (hc ν)
  constructor
  · intro kind
    exact hfamily kind μ
  constructor
  · have hcompEval := eval_ringCompositionCoefficient
      (fun α => Polynomial.C (residualFormalTaylor S X α))
      (fun ν => residualTruncation (fun j => c true ν j X) J) μ h
    change ringCompositionCoefficient
        (fun α => additiveBFieldTaylor T.geometry S upper q R x α)
        (fun ν => residualPartialFamily T c true J upper q R ν x) μ =
      (ringCompositionCoefficient
        (fun α => Polynomial.C (residualFormalTaylor S X α))
        (fun ν => residualTruncation (fun j => c true ν j X) J) μ).eval h
    simp_rw [hfield, hfamily]
    simpa only [Polynomial.eval_C] using hcompEval.symm
  · have hconvEval := eval_ringConvolutionCoefficient
      (fun ν => residualTruncation (fun j => formalStateDeriv S (c true ν j) X) J)
      (fun ν => residualTruncation (fun j => c false ν j X) J) μ h
    change ringConvolutionCoefficient
        (fun ν => deriv (fun u => residualPartialFamily T c true J upper q R ν (x.1, u)) x.2)
        (fun ν => residualPartialFamily T c false J upper q R ν x) μ =
      (ringConvolutionCoefficient
        (fun ν => residualTruncation (fun j => formalStateDeriv S (c true ν j) X) J)
        (fun ν => residualTruncation (fun j => c false ν j X) J) μ).eval h
    simp_rw [hderivative, hfamily]
    exact hconvEval.symm

end Hilbert16.AdditiveB
