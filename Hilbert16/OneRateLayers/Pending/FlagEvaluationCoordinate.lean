import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The flag evaluation of a small argument -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

namespace FlagPresentation

/-- The total of a multi-index is the length of its list of coordinate directions. -/
private theorem flagCoord_multiIndexList_length {p : ℕ} (β : Fin p → ℕ) :
    (multiIndexList β).length = ∑ s, β s := by
  rw [Fin.sum_univ_def]
  simp [multiIndexList, List.length_flatMap]

/-- Every direction occurring in the list of a multi-index has positive multiplicity. -/
private theorem flagCoord_mem_multiIndexList {p : ℕ} {β : Fin p → ℕ} {a : Fin p}
    (h : a ∈ multiIndexList β) : β a ≠ 0 := by
  unfold multiIndexList at h
  obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp h
  obtain ⟨hne, rfl⟩ := List.mem_replicate.mp hs
  exact hne

/-- A multi-index whose list of directions is a single direction is the unit multi-index there. -/
private theorem flagCoord_multiIndexList_singleton {p : ℕ} {β : Fin p → ℕ} {a : Fin p}
    (h : multiIndexList β = [a]) : β = Pi.single a 1 := by
  have hlen := flagCoord_multiIndexList_length β
  rw [h] at hlen
  have hsum : ∑ s, β s = 1 := by simpa using hlen.symm
  have ha : β a ≠ 0 := flagCoord_mem_multiIndexList (by rw [h]; exact List.mem_singleton_self a)
  have hsplit := Finset.add_sum_erase Finset.univ β (Finset.mem_univ a)
  have hrest : ∑ s ∈ Finset.univ.erase a, β s = 0 := by omega
  have hz := Finset.sum_eq_zero_iff.mp hrest
  funext s
  by_cases hs : s = a
  · rw [hs]
    have h1 : β a = 1 := by omega
    simp [h1]
  · have h0 : β s = 0 := hz s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
    simp [hs, h0]

/-- The coordinate projection `y ↦ y.1 t` as a continuous linear form. -/
private noncomputable def flagCoordLinear (p n : ℕ) (t : Fin p) :
    ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) t).comp
    (ContinuousLinearMap.fst ℂ (Fin p → ℂ) (ComplexSpace n))

private theorem flagCoord_fderiv {p n : ℕ} (t : Fin p) (x : (Fin p → ℂ) × ComplexSpace n) :
    fderiv ℂ (fun y : (Fin p → ℂ) × ComplexSpace n => y.1 t) x = flagCoordLinear p n t := by
  have hf : (fun y : (Fin p → ℂ) × ComplexSpace n => y.1 t) = ⇑(flagCoordLinear p n t) := rfl
  rw [hf]
  exact ContinuousLinearMap.fderiv _


/-- The first iterated derivative of the coordinate projection evaluates to its first coordinate. -/
private theorem flagCoord_iter_one {p n : ℕ} (t : Fin p) (x : (Fin p → ℂ) × ComplexSpace n)
    (m : Fin 1 → (Fin p → ℂ) × ComplexSpace n) :
    iteratedFDeriv ℂ 1 (fun y : (Fin p → ℂ) × ComplexSpace n => y.1 t) x m = (m 0).1 t := by
  rw [iteratedFDeriv_one_apply, flagCoord_fderiv]
  rfl

/-- Iterated derivatives of order at least two of the coordinate projection vanish. -/
private theorem flagCoord_iter_ge_two {p n : ℕ} (t : Fin p) (k : ℕ) (hk : 2 ≤ k)
    (x : (Fin p → ℂ) × ComplexSpace n) :
    iteratedFDeriv ℂ k (fun y : (Fin p → ℂ) × ComplexSpace n => y.1 t) x = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  have hd : (fun z : (Fin p → ℂ) × ComplexSpace n =>
      fderiv ℂ (fun y : (Fin p → ℂ) × ComplexSpace n => y.1 t) z) =
        fun _ => flagCoordLinear p n t := by
    funext z
    exact flagCoord_fderiv t z
  rw [iteratedFDeriv_succ_eq_comp_right, hd, iteratedFDeriv_succ_const]
  simp
  exact LinearIsometryEquiv.map_zero _

/-- The Taylor coefficient of the coordinate projection at a point with zero small arguments is
the indicator of the unit multi-index at the coordinate. -/
private theorem flagCoord_smallTaylorCoeff {p n : ℕ} (t : Fin p) (w : ComplexSpace n)
    (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y : (Fin p → ℂ) × ComplexSpace n => y.1 t) (0, w) β =
      if β = Pi.single t 1 then 1 else 0 := by
  have hsum := flagCoord_multiIndexList_length β
  have hone : ∑ s, (Pi.single t 1 : Fin p → ℕ) s = 1 := by simp
  unfold smallTaylorCoeff
  generalize hX : multiIndexList β = X at hsum ⊢
  rcases X with _ | ⟨a, _ | ⟨c, X⟩⟩
  · have hne : β ≠ Pi.single t 1 := by
      intro h
      rw [h, hone] at hsum
      simp at hsum
    rw [if_neg hne]
    show ((0 : Fin p → ℂ) t) / _ = 0
    simp
  · have hβ : β = Pi.single a 1 := flagCoord_multiIndexList_singleton hX
    subst hβ
    have hnum : iteratedFDeriv ℂ ([a] : List (Fin p)).length
        (fun y : (Fin p → ℂ) × ComplexSpace n => y.1 t) (0, w)
        (fun r => ((Pi.single (([a] : List (Fin p)).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))) =
          (Pi.single a 1 : Fin p → ℂ) t :=
      flagCoord_iter_one t (0, w) _
    rw [hnum]
    have hfac : ∏ s, (((Pi.single a 1 : Fin p → ℕ) s).factorial : ℂ) = 1 := by
      apply Finset.prod_eq_one
      intro s _
      by_cases hs : s = a
      · rw [hs]
        simp
      · simp [hs]
    rw [hfac, div_one]
    by_cases h : t = a
    · subst h
      simp
    · have hne : (Pi.single a 1 : Fin p → ℕ) ≠ Pi.single t 1 := by
        intro heq
        apply h
        have h2 := congrFun heq a
        rw [Pi.single_eq_same, Pi.single_apply] at h2
        by_cases hh : a = t
        · exact hh.symm
        · rw [if_neg hh] at h2
          exact absurd h2 one_ne_zero
      rw [if_neg hne, Pi.single_apply, if_neg h]
  · have hlen : 2 ≤ (a :: c :: X).length := by
      simp only [List.length_cons]
      omega
    have hz : iteratedFDeriv ℂ (a :: c :: X).length
        (fun y : (Fin p → ℂ) × ComplexSpace n => y.1 t) (0, w) = 0 :=
      flagCoord_iter_ge_two t _ hlen (0, w)
    rw [hz, ContinuousMultilinearMap.zero_apply, zero_div]
    have hne : β ≠ Pi.single t 1 := by
      intro h
      rw [h, hone] at hsum
      simp only [List.length_cons] at hsum
      omega
    rw [if_neg hne]

/-- The germ at a point of the constant function one. -/
private theorem flagCoord_germ_one {n : ℕ} (b : Space n) :
    ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
  dsimp [ordinaryGermAt]
  rw [dif_pos analyticAt_const]
  apply Subtype.ext
  rfl

/-- The germ at a point of the constant function zero. -/
private theorem flagCoord_germ_zero {n : ℕ} (b : Space n) :
    ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

/-- An array whose coefficient at each exponent is the indicator of one exponent is the
single-exponent array there. -/
private theorem flagCoord_arrayOfCoeff_single {R : Type*} [Ring R] {m : ℕ}
    (e : FlagExponent m) (r : R) (f : FlagExponent m → R)
    (hf : ∀ ν, f ν = if ν = e then r else 0) :
    arrayOfCoeff f = CoefficientArray.single e r := by
  have hc : f = (CoefficientArray.single e r).coeff := by
    funext ν
    rw [CoefficientArray.coeff_single, hf]
  subst hc
  unfold arrayOfCoeff
  rw [dif_pos (CoefficientArray.single e r).prefixLeftFinite]

/- Proof sketch. The coordinate `y ↦ y.1 t` has the single Taylor coefficient `1` at `Pi.single t 1`; its product
exponent is the exponent of `t`; so the evaluation is `monomial (exponent t) * constant (factor germ)`. -/
/-- A small argument evaluates to its shift monomial times its factor germ. -/
theorem flagEvaluation_coordinate (P : FlagPresentation E) (t : Fin P.count) :
    P.flagEvaluation (fun y => y.1 t) =
      flagMonomial m (P.exponent t) * flagConstant m fun s => P.factor t (complexify s) := by
  have hgerm : ∀ β : Fin P.count → ℕ,
      P.smallCoeffGerm (fun y => y.1 t) β = if β = Pi.single t 1 then 1 else 0 := by
    intro β
    by_cases hβ : β = Pi.single t 1
    · rw [if_pos hβ]
      have hfun : (fun s : Space n =>
          smallTaylorCoeff (fun y : (Fin P.count → ℂ) × ComplexSpace n => y.1 t) (0, complexify s) β) =
            fun _ => (1 : ℂ) := by
        funext s
        rw [flagCoord_smallTaylorCoeff, if_pos hβ]
      unfold FlagPresentation.smallCoeffGerm
      rw [hfun]
      exact flagCoord_germ_one b
    · rw [if_neg hβ]
      have hfun : (fun s : Space n =>
          smallTaylorCoeff (fun y : (Fin P.count → ℂ) × ComplexSpace n => y.1 t) (0, complexify s) β) =
            fun _ => (0 : ℂ) := by
        funext s
        rw [flagCoord_smallTaylorCoeff, if_neg hβ]
      unfold FlagPresentation.smallCoeffGerm
      rw [hfun]
      exact flagCoord_germ_zero b
  have hzero : ∀ β : Fin P.count → ℕ, β ≠ Pi.single t 1 →
      P.smallCoeffGerm (fun y => y.1 t) β = 0 := by
    intro β hβ
    rw [hgerm β, if_neg hβ]
  have hone : P.smallCoeffGerm (fun y => y.1 t) (Pi.single t 1) = 1 := by
    rw [hgerm, if_pos rfl]
  have hpe : P.productExponent (Pi.single t 1 : Fin P.count → ℕ) =
      exponentOfCoordinates m (P.exponent t) := by
    unfold FlagPresentation.productExponent
    congr 1
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs
      simp [hs]
    · intro h
      exact absurd (Finset.mem_univ t) h
  have hprod : ∏ s, P.factorGerm s ^ (Pi.single t 1 : Fin P.count → ℕ) s = P.factorGerm t := by
    rw [Finset.prod_eq_single t]
    · simp
    · intro s _ hs
      simp [hs]
    · intro h
      exact absurd (Finset.mem_univ t) h
  have hr : flagMonomial m (P.exponent t) *
      flagConstant m (fun s => P.factor t (complexify s)) =
        CoefficientArray.single (exponentOfCoordinates m (P.exponent t)) (P.factorGerm t) := by
    rw [CoefficientArray.single_eq_monomial_mul_constant]
    rfl
  rw [hr]
  unfold FlagPresentation.flagEvaluation
  apply flagCoord_arrayOfCoeff_single
  intro ν
  rw [finsum_eq_single _ (Pi.single t 1)]
  · rw [hpe, hone, hprod]
    by_cases h : ν = exponentOfCoordinates m (P.exponent t)
    · rw [h]
      simp
    · rw [if_neg (Ne.symm h), if_neg h]
  · intro β hβ
    simp [hzero β hβ]

end FlagPresentation

end Hilbert16.OneRateLayers
