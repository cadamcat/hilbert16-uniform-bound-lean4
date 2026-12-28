import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.ChartComposition
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SeriesComposition
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorGerm
import Hilbert16.Retest.TaylorMultilinear
import Hilbert16.Retest.WordSeries
/-!
# Analytic Taylor evaluation under chart composition

The coordinate Taylor images determine the increments of a composed
ordinary chart. Their coefficients are genuine analytic germs. On each
finite coefficient request, their vector representatives agree with the
complete finite sums of any chosen nearby coordinate power series.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace Hilbert16.Retest

universe u v w

/-- An analytic germ admits a pointwise choice of genuine power series
at every sufficiently nearby point. The choice need not vary regularly. -/
theorem exists_nearby_powerSeries {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x : E} (hf : AnalyticAt ℝ f x) :
    ∃ p : E → FormalMultilinearSeries ℝ E F,
      ∀ᶠ y in 𝓝 x, HasFPowerSeriesAt f (p y) y := by
  classical
  have hex : ∀ y : E, ∃ p : FormalMultilinearSeries ℝ E F,
      AnalyticAt ℝ f y → HasFPowerSeriesAt f p y := by
    intro y
    by_cases hy : AnalyticAt ℝ f y
    · exact ⟨hy.choose, fun _ => hy.choose_spec⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose p hp using hex
  exact ⟨p, hf.eventually_analyticAt.mono (fun y hy => hp y hy)⟩

variable {Context : Type u} {c d e : OrdinaryChart Context} {n : ℕ}

namespace OrdinaryChartMap

/-- Every component of an analytic ordinary chart map is analytic. -/
theorem analytic_coordinate (χ : OrdinaryChartMap d e) (i : Fin e.dimension) :
    AnalyticAt ℝ (fun y => χ.toFun y i) d.point :=
  ((ContinuousLinearMap.proj i : (Fin e.dimension → ℝ) →L[ℝ] ℝ).analyticAt _).comp χ.analytic

/-- At a nonzero exponent, the actual induced increment coefficient
vector agrees with the complete vector series coefficient sum as a germ. -/
theorem taylorIncrements_coefficientVector_eq_series (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (χ : OrdinaryChartMap d e)
    (p : Fin e.dimension → (Fin d.dimension → ℝ) →
      FormalMultilinearSeries ℝ (Fin d.dimension → ℝ) ℝ)
    (hp : ∀ i, ∀ᶠ y in 𝓝 d.point,
      HasFPowerSeriesAt (fun y => χ.toFun y i) (p i y) y)
    (a : FlagExponent n) (ha : a ≠ 0) :
    (φ.taylorIncrements Δ χ).coefficientVector a =ᶠ[𝓝 c.point]
      fun z => ∑ word ∈
        (finite_coefficientWords Δ.prefixLeftFinite.isPWO Δ.support_positive a).toFinset,
          (FormalMultilinearSeries.pi (fun i => p i (φ.toFun z))) word.length
            (fun j => Δ.coefficientVector (word.get j) z) := by
  classical
  have hcoord : ∀ i : Fin e.dimension, ∀ᶠ z in 𝓝 c.point,
      (φ.taylorIncrements Δ χ).coefficientVector a z i =
        ∑ word ∈
          (finite_coefficientWords Δ.prefixLeftFinite.isPWO Δ.support_positive a).toFinset,
            p i (φ.toFun z) word.length (fun j => Δ.coefficientVector (word.get j) z) := by
    intro i
    apply Germ.coe_eq.mp
    calc
      _ = ChartGerm.germHom c (((φ.taylorIncrements Δ χ).value i).coeff a) :=
        (φ.taylorIncrements Δ χ).coefficientVector_germ a i
      _ = ChartGerm.germHom c
          ((φ.taylorGermRingHom Δ (χ.pullback (ChartGerm.coordinate i))).coeff a) := by
        change ChartGerm.germHom c
          ((φ.taylorGermRingHom Δ (χ.pullback (ChartGerm.coordinate i))).removeConstant.coeff a) = _
        simp [CoefficientArray.coeff_removeConstant, ha]
      _ = _ := φ.taylorGermRingHom_coeff_of_series Δ (fun y => χ.toFun y i)
        (χ.analytic_coordinate i) (p i) (hp i) a
  filter_upwards [Filter.eventually_all.mpr hcoord] with z hz
  ext i
  simpa [FormalMultilinearSeries.pi] using hz i

/-- Genuine nearby coordinate and outer power series prove analytic
Taylor composition. Every representative comparison uses only one finite
output coefficient fiber. -/
theorem taylorGermRingHom_comp_of_series (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (χ : OrdinaryChartMap d e)
    (f : (Fin e.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f e.point)
    (p : Fin e.dimension → (Fin d.dimension → ℝ) →
      FormalMultilinearSeries ℝ (Fin d.dimension → ℝ) ℝ)
    (hp : ∀ i, ∀ᶠ y in 𝓝 d.point,
      HasFPowerSeriesAt (fun y => χ.toFun y i) (p i y) y)
    (q : (Fin e.dimension → ℝ) → FormalMultilinearSeries ℝ (Fin e.dimension → ℝ) ℝ)
    (hq : ∀ᶠ x in 𝓝 e.point, HasFPowerSeriesAt f (q x) x) :
    (χ.comp φ).taylorGermRingHom (φ.taylorIncrements Δ χ) (ChartGerm.ofFun f hf) =
      φ.taylorGermRingHom Δ (χ.pullback (ChartGerm.ofFun f hf)) := by
  classical
  let P := fun y => FormalMultilinearSeries.pi (fun i => p i y)
  have hP : ∀ᶠ y in 𝓝 d.point, HasFPowerSeriesAt χ.toFun (P y) y := by
    filter_upwards [Filter.eventually_all.mpr hp] with y hy
    exact HasFPowerSeriesAt.pi hy
  have hχ : Tendsto χ.toFun (𝓝 d.point) (𝓝 e.point) :=
    χ.map_point ▸ χ.analytic.continuousAt
  have hcomp : ∀ᶠ y in 𝓝 d.point,
      HasFPowerSeriesAt (f ∘ χ.toFun) ((q (χ.toFun y)).comp (P y)) y := by
    filter_upwards [hP, hχ.eventually hq] with y hpy hqy
    exact hqy.comp hpy
  let C := positiveClosureAlphabet Δ.support
  have hC : PrefixLeftFinite C := Δ.prefixLeftFinite.positiveClosureAlphabet Δ.support_positive
  have hCpos : ∀ a ∈ C, 0 < a := positiveClosureAlphabet_positive Δ.support_positive
  have hsub : (φ.taylorIncrements Δ χ).support ⊆ C :=
    φ.support_taylorIncrements_subset Δ χ
  have hpullback : χ.pullback (ChartGerm.ofFun f hf) =
      ChartGerm.ofFun (f ∘ χ.toFun) (hf.comp_of_eq χ.analytic χ.map_point) := rfl
  apply CoefficientArray.ext
  funext g
  apply ChartGerm.germHom_injective c
  rw [(χ.comp φ).taylorGermRingHom_coeff_of_series_upperAlphabet
    (φ.taylorIncrements Δ χ) hC hCpos hsub f hf q hq g]
  rw [hpullback, φ.taylorGermRingHom_coeff_of_series Δ (f ∘ χ.toFun)
    (hf.comp_of_eq χ.analytic χ.map_point)
    (fun y => (q (χ.toFun y)).comp (P y)) hcomp g]
  apply Germ.coe_eq.mpr
  let W := (finite_coefficientWords hC.isPWO hCpos g).toFinset
  have hvectors : ∀ᶠ z in 𝓝 c.point, ∀ word ∈ W, ∀ j : Fin word.length,
      (φ.taylorIncrements Δ χ).coefficientVector (word.get j) z =
        ∑ inner ∈ (finite_coefficientWords Δ.prefixLeftFinite.isPWO Δ.support_positive
          (word.get j)).toFinset,
            P (φ.toFun z) inner.length (fun k => Δ.coefficientVector (inner.get k) z) := by
    apply (Filter.eventually_all_finset W).mpr
    intro word hw
    apply Filter.eventually_all.mpr
    intro j
    have hw' : word ∈ coefficientWords C g := by simpa [W] using hw
    have hne : word.get j ≠ 0 := ne_of_gt (hCpos _ (hw'.1 _ (List.get_mem word j)))
    exact φ.taylorIncrements_coefficientVector_eq_series Δ χ p hp (word.get j) hne
  filter_upwards [hvectors] with z hz
  change (∑ word ∈ W, q (χ.toFun (φ.toFun z)) word.length
      (fun j => (φ.taylorIncrements Δ χ).coefficientVector (word.get j) z)) = _
  calc
    _ = ∑ word ∈ W, q (χ.toFun (φ.toFun z)) word.length
        (fun j => ∑ inner ∈ (finite_coefficientWords Δ.prefixLeftFinite.isPWO
          Δ.support_positive (word.get j)).toFinset,
            P (φ.toFun z) inner.length (fun k => Δ.coefficientVector (inner.get k) z)) := by
      apply Finset.sum_congr rfl
      intro word hw
      congr 1
      funext j
      exact hz word hw j
    _ = _ := (sum_coefficientWords_comp_positiveClosure Δ.prefixLeftFinite Δ.support_positive g
      (q (χ.toFun (φ.toFun z))) (P (φ.toFun z)) (fun a => Δ.coefficientVector a z)).symm

/-- Analytic Taylor evaluation is compatible with composition of actual
ordinary chart maps and their induced increment arrays. -/
theorem taylorGermRingHom_comp (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (χ : OrdinaryChartMap d e) :
    (χ.comp φ).taylorGermRingHom (φ.taylorIncrements Δ χ) =
      (φ.taylorGermRingHom Δ).comp χ.pullback := by
  classical
  apply RingHom.ext
  intro f
  let rep := OrdinaryGerm.representative f.germ
  have hrep : AnalyticAt ℝ rep e.point := OrdinaryGerm.analytic_representative f.germ
  have hf : f = ChartGerm.ofFun rep hrep := by
    exact ChartGerm.ext (OrdinaryGerm.ofFun_representative f.germ).symm
  choose p hp using fun i => exists_nearby_powerSeries (χ.analytic_coordinate i)
  obtain ⟨q, hq⟩ := exists_nearby_powerSeries hrep
  rw [RingHom.comp_apply, hf]
  exact φ.taylorGermRingHom_comp_of_series Δ χ rep hrep p hp q hq

#print axioms analytic_coordinate
#print axioms taylorIncrements_coefficientVector_eq_series
#print axioms taylorGermRingHom_comp_of_series
#print axioms taylorGermRingHom_comp

end OrdinaryChartMap

#print axioms exists_nearby_powerSeries

end Hilbert16.Retest
