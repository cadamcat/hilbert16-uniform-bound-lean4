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
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-! # The flag evaluation of an ordinary function -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

namespace FlagPresentation

/-- The Taylor coefficient of order zero of a function of the small arguments and the ordinary
inputs is the value of the function. -/
private theorem smallTaylorCoeff_order_zero {p : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) : smallTaylorCoeff f y 0 = f y := by
  have hlen : (multiIndexList (0 : Fin p → ℕ)).length = 0 := by
    simp [multiIndexList]
  have key : ∀ (k : ℕ), k = 0 → ∀ v : Fin k → (Fin p → ℂ) × ComplexSpace n,
      iteratedFDeriv ℂ k f y v = f y := by
    intro k hk v
    subst hk
    exact iteratedFDeriv_zero_apply v
  unfold smallTaylorCoeff
  rw [key _ hlen]
  simp

/-- A function of the ordinary inputs alone has vanishing Taylor coefficients of every positive
order in the small arguments, at points of an open set where it is analytic. -/
private theorem smallTaylorCoeff_snd_eq_zero {p : ℕ} {V : Set (ComplexSpace n)} (hV : IsOpen V)
    {h : ComplexSpace n → ℂ} (hh : AnalyticOnNhd ℂ h V) {z : ComplexSpace n} (hz : z ∈ V)
    {β : Fin p → ℕ} (hβ : β ≠ 0) :
    smallTaylorCoeff (fun y : (Fin p → ℂ) × ComplexSpace n => h y.2) (0, z) β = 0 := by
  have hk : (multiIndexList β).length ≠ 0 := by
    obtain ⟨t, ht⟩ : ∃ t, β t ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hβ (funext hcon)
    have hmem : t ∈ multiIndexList β :=
      List.mem_flatMap.2 ⟨t, List.mem_finRange t, List.mem_replicate.2 ⟨ht, rfl⟩⟩
    exact (List.length_pos_of_mem hmem).ne'
  have hpos : ∀ (k : ℕ), k ≠ 0 → ∀ w : Fin k → Fin p → ℂ,
      iteratedFDeriv ℂ k (fun y : (Fin p → ℂ) × ComplexSpace n => h y.2) (0, z)
        (fun r => (w r, (0 : ComplexSpace n))) = 0 := by
    intro k hk' w
    have hx : (0, z) ∈ Prod.snd ⁻¹' V := hz
    have hcomp : iteratedFDerivWithin ℂ k (fun y : (Fin p → ℂ) × ComplexSpace n => h y.2)
        (Prod.snd ⁻¹' V) (0, z) =
        (iteratedFDerivWithin ℂ k h V z).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.snd ℂ (Fin p → ℂ) (ComplexSpace n)) :=
      ContinuousLinearMap.iteratedFDerivWithin_comp_right (n := k)
        (ContinuousLinearMap.snd ℂ (Fin p → ℂ) (ComplexSpace n)) (hh.contDiffOn hV.uniqueDiffOn)
        hV.uniqueDiffOn (hV.preimage continuous_snd).uniqueDiffOn hz (le_refl _)
    have h1 : iteratedFDerivWithin ℂ k (fun y : (Fin p → ℂ) × ComplexSpace n => h y.2)
        (Prod.snd ⁻¹' V) (0, z) =
        iteratedFDeriv ℂ k (fun y : (Fin p → ℂ) × ComplexSpace n => h y.2) (0, z) :=
      iteratedFDerivWithin_of_isOpen k (hV.preimage continuous_snd) hx
    have h2 : iteratedFDerivWithin ℂ k h V z = iteratedFDeriv ℂ k h z :=
      iteratedFDerivWithin_of_isOpen k hV hz
    rw [← h1, hcomp, h2, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact (iteratedFDeriv ℂ k h z).map_coord_zero ⟨0, Nat.pos_of_ne_zero hk'⟩ (by simp)
  unfold smallTaylorCoeff
  apply div_eq_zero_iff.mpr
  left
  exact hpos _ hk _

/-- The product exponent of the zero multi-index is zero. -/
private theorem productExponent_zero_eq (P : FlagPresentation E) : P.productExponent 0 = 0 := by
  unfold productExponent
  simp [exponentOfCoordinates_zero]

/-- The germ at the base point of a function vanishing near the base point is zero. -/
private theorem ordinaryGermAt_eq_zero_of_eventually {g : Space n → ℂ}
    (hg : g =ᶠ[nhds b] fun _ => 0) : ordinaryGermAt b g = 0 := by
  unfold ordinaryGermAt
  split_ifs with hA
  · rw [(ComplexOrdinaryGerm.ofFun_eq_iff hA analyticAt_const).mpr hg]
    rfl
  · rfl

/- Proof sketch. A function of the ordinary inputs only has the Taylor coefficient `h w` at `β = 0` and `0` otherwise;
`productExponent 0 = 0`. The constant array at the germ of `t ↦ h (complexify t)` (`flagConstant`). -/
/-- A function of the ordinary inputs evaluates to its germ at exponent zero. -/
theorem flagEvaluation_ordinary (P : FlagPresentation E) {h : ComplexSpace n → ℂ} {V : Set (ComplexSpace n)}
    (hV : IsOpen V) (hb : complexify b ∈ V) (hh : AnalyticOnNhd ℂ h V) :
    P.flagEvaluation (fun y => h y.2) = flagConstant m fun t => h (complexify t) := by
  classical
  have hcont : Continuous (complexify : Space n → ComplexSpace n) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hzero : ∀ β : Fin P.count → ℕ, β ≠ 0 → P.smallCoeffGerm (fun y => h y.2) β = 0 := by
    intro β hβ
    unfold FlagPresentation.smallCoeffGerm
    apply ordinaryGermAt_eq_zero_of_eventually
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hV.mem_nhds hb)] with t ht
    exact smallTaylorCoeff_snd_eq_zero hV hh ht hβ
  have hG : P.smallCoeffGerm (fun y => h y.2) 0 =
      ordinaryGermAt b (fun t => h (complexify t)) := by
    unfold FlagPresentation.smallCoeffGerm
    congr 1
    funext t
    exact smallTaylorCoeff_order_zero _ _
  have hsum : ∀ ν : FlagExponent m,
      (∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
          P.smallCoeffGerm (fun y => h y.2) β * ∏ t, P.factorGerm t ^ β t else 0) =
        if ν = 0 then ordinaryGermAt b (fun t => h (complexify t)) else 0 := by
    intro ν
    rw [finsum_eq_single _ (0 : Fin P.count → ℕ)]
    · by_cases hν : ν = 0
      · subst hν
        simp [productExponent_zero_eq, hG]
      · have hν' : (0 : FlagExponent m) ≠ ν := fun e => hν e.symm
        simp [productExponent_zero_eq, hν, hν']
    · intro β hβ
      split_ifs <;> simp [hzero β hβ]
  have hfe : P.flagEvaluation (fun y => h y.2) = arrayOfCoeff (fun ν : FlagExponent m =>
      if ν = 0 then ordinaryGermAt b (fun t => h (complexify t)) else 0) := by
    unfold FlagPresentation.flagEvaluation
    congr 1
    funext ν
    exact hsum ν
  have hsupp : PrefixLeftFinite (Function.support fun ν : FlagExponent m =>
      if ν = 0 then ordinaryGermAt b (fun t => h (complexify t)) else 0) := by
    refine (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m))).mono ?_
    intro ν hν
    by_contra hne
    exact hν (if_neg fun e => hne (Set.mem_singleton_iff.mpr e))
  rw [hfe]
  unfold arrayOfCoeff flagConstant
  rw [dif_pos hsupp]
  apply CoefficientArray.ext
  funext ν
  simp [CoefficientArray.coeff_constantHom]

end FlagPresentation

end Hilbert16.OneRateLayers
