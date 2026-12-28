import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # Parameterized extraction as an extraction of a presentation -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Taylor coefficients are unchanged when a function of the small arguments and the ordinary
inputs is obtained from a function of the small arguments, the middle complex slot and the
ordinary inputs by fixing the middle slot at `c`. The inserted slot is an affine map, so the
derivatives of the composite are the derivatives of the original function along the slice. -/
private lemma smallTaylorCoeffParam_eq_smallTaylorCoeff_slice {p : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) {U : Set ((Fin p → ℂ) × (ℂ × ComplexSpace n))}
    (hU : IsOpen U) (hfU : AnalyticOnNhd ℂ f U) (c : ℂ) (y : (Fin p → ℂ) × ComplexSpace n)
    (hy : (y.1, (c, y.2)) ∈ U) (β : Fin p → ℕ) :
    smallTaylorCoeffParam f (y.1, (c, y.2)) β =
      smallTaylorCoeff (fun z => f (z.1, (c, z.2))) y β := by
  let L : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ((Fin p → ℂ) × (ℂ × ComplexSpace n)) :=
    (ContinuousLinearMap.id ℂ (Fin p → ℂ)).prodMap (ContinuousLinearMap.inr ℂ ℂ (ComplexSpace n))
  have hL : ∀ z, L z = (z.1, (0, z.2)) := fun z => rfl
  let b : (Fin p → ℂ) × (ℂ × ComplexSpace n) := (0, (c, 0))
  have hLb : ∀ z, L z + b = (z.1, (c, z.2)) := by
    intro z
    rw [hL z]
    simp [b]
  let V : Set ((Fin p → ℂ) × (ℂ × ComplexSpace n)) := (fun w => w + b) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hLV : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  have hadd : ContDiff ℂ ⊤ (fun w : (Fin p → ℂ) × (ℂ × ComplexSpace n) => w + b) := by
    fun_prop
  have hcd : ContDiffOn ℂ ⊤ (fun w => f (w + b)) V :=
    (hfU.contDiffOn (n := ⊤) hU.uniqueDiffOn).comp hadd.contDiffOn (fun _ hz => hz)
  have hLy : L y ∈ V := by
    show L y + b ∈ U
    rw [hLb y]
    exact hy
  have hyL : y ∈ L ⁻¹' V := hLy
  have hfun : (fun z : (Fin p → ℂ) × ComplexSpace n => f (z.1, (c, z.2))) =
      (fun w => f (w + b)) ∘ L := by
    funext z
    simp only [Function.comp_apply]
    rw [← hLb z]
  have key : ∀ r : ℕ,
      iteratedFDeriv ℂ r (fun z : (Fin p → ℂ) × ComplexSpace n => f (z.1, (c, z.2))) y =
        (iteratedFDeriv ℂ r f (y.1, (c, y.2))).compContinuousLinearMap (fun _ => L) := by
    intro r
    have h1 : iteratedFDeriv ℂ r ((fun w => f (w + b)) ∘ L) y =
        iteratedFDerivWithin ℂ r ((fun w => f (w + b)) ∘ L) (L ⁻¹' V) y :=
      (iteratedFDerivWithin_of_isOpen r hLV hyL).symm
    have h2 : iteratedFDerivWithin ℂ r ((fun w => f (w + b)) ∘ L) (L ⁻¹' V) y =
        (iteratedFDerivWithin ℂ r (fun w => f (w + b)) V (L y)).compContinuousLinearMap
          (fun _ => L) :=
      ContinuousLinearMap.iteratedFDerivWithin_comp_right L hcd hV.uniqueDiffOn
        hLV.uniqueDiffOn hLy le_top
    have h3 : iteratedFDerivWithin ℂ r (fun w => f (w + b)) V (L y) =
        iteratedFDeriv ℂ r (fun w => f (w + b)) (L y) :=
      iteratedFDerivWithin_of_isOpen r hV hLy
    have h4 : iteratedFDeriv ℂ r (fun w => f (w + b)) (L y) =
        iteratedFDeriv ℂ r f (L y + b) :=
      iteratedFDeriv_comp_add_right r b (L y)
    rw [hfun, h1, h2, h3, h4, hLb y]
  unfold smallTaylorCoeffParam smallTaylorCoeff
  congr 1
  rw [key, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1

/-- At a point `x`, the parameterized extraction of `f` with the parameter `qFn x` is the extraction
of the presentation `P` with the value `y ↦ f (y.1, (qFn x, y.2))`.

Proof sketch: `paramExtract` (`PrefixShifts.lean:1943`) is a sum over `matchingFinset P j hj α`, and
`FlagPresentation.extract` (`OneRateLayers/FlagPresentation.lean`) a `finsum` over all `β` of
`if P.Matches … β then … else 0`; `(P.withValue v hv).pointAt`, `.shifted`, `.Matches` are those of `P`
(`rfl`, `FlagPresentation.withValue`, `Pending/FlagTransition.lean:27`). `finsum_eq_sum_of_support_subset`
with `mem_matchingFinset_iff` (`PrefixShifts.lean:1925`, `0 < P.count`) turns the `finsum` into the sum over
`matchingFinset` (`Finset.sum_congr`, `if_pos`). Termwise: `smallTaylorCoeffParam f ((P.pointAt j x).1,
(qFn x, w)) β = smallTaylorCoeff v (P.pointAt j x) β` (`w := complexOrdinaryPart x`, the second component of
`P.pointAt j x`): `v = f ∘ A` with the affine map `A y = (y.1, (qFn x, y.2))`, whose linear part sends
`(e, 0)` to `(e, (0, 0))`; near the point `f` is analytic (`hf`, open `U`), so `iteratedFDeriv ℂ r (f ∘ A) y =
(iteratedFDeriv ℂ r f (A y)).compContinuousLinearMap _` (`ContinuousLinearMap.iteratedFDeriv_comp_right`
after `iteratedFDeriv_comp_add_right`, or their `Within` versions on `U` with `IsOpen.uniqueDiffOn`), and
the directions agree. Source: `07-regular.tex:436–447`. -/
theorem paramExtract_eq_extract_withValue {E : FlagChartExtension D} (P : FlagPresentation E)
    (hcount : 0 < P.count) (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (qFn : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hv : AnalyticOnNhd ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => f (y.1, (qFn x, y.2))) P.room)
    {U : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n))} (hU : IsOpen U) (hfU : AnalyticOnNhd ℂ f U)
    (hpt : ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) ∈ U) :
    paramExtract P f qFn j hj α x =
      (P.withValue (fun y => f (y.1, (qFn x, y.2))) hv).extract j hj α x := by
  unfold paramExtract FlagPresentation.extract
  refine Eq.trans ?_ (finsum_eq_sum_of_support_subset _ (s := matchingFinset P j hj α) ?_).symm
  · apply Finset.sum_congr rfl
    intro β hβ
    have hM : (P.withValue (fun y => f (y.1, (qFn x, y.2))) hv).Matches j hj α β :=
      (mem_matchingFinset_iff P j hj α hcount β).mp hβ
    simp only [hM, ↓reduceIte]
    exact congrArg (fun z => z * ∏ t, P.shifted j t x ^ β t)
      (smallTaylorCoeffParam_eq_smallTaylorCoeff_slice f hU hfU (qFn x) (P.pointAt j x) hpt β)
  · intro β hβ
    rw [Finset.mem_coe, mem_matchingFinset_iff P j hj α hcount]
    by_contra hM
    have hM' : ¬ (P.withValue (fun y => f (y.1, (qFn x, y.2))) hv).Matches j hj α β := hM
    exact hβ (by simp only [hM', ↓reduceIte])

end Hilbert16.AdditiveA
