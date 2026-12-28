import Mathlib.Algebra.Ring.TransferInstance
import Hilbert16.Retest.OrdinaryGerm
/-!
# Chart-tagged ordinary differentiation

An ordinary chart retains its context and independent coordinate slots.
Germs and derivative labels carry the entire chart. Analytic coordinate maps,
including graph parameterizations, act by pullback and obey the finite
Jacobian chain rule.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace Hilbert16.Retest

universe u

/-- A finite ordinary chart. The context retains the selected analytic field,
lateral determination and local branch in an application. -/
structure OrdinaryChart (Context : Type u) where
  context : Context
  dimension : ℕ
  point : Fin dimension → ℝ

variable {Context : Type u}

/-- A germ indexed by its entire ambient chart. -/
structure ChartGerm (c : OrdinaryChart Context) where
  germ : OrdinaryGerm c.point

namespace ChartGerm

variable {c : OrdinaryChart Context}

@[ext]
theorem ext {f g : ChartGerm c} (h : f.germ = g.germ) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Forgetting the chart wrapper is a bijection with ordinary germs. -/
def equiv (c : OrdinaryChart Context) : ChartGerm c ≃ OrdinaryGerm c.point where
  toFun := ChartGerm.germ
  invFun := ChartGerm.mk
  left_inv f := by cases f; rfl
  right_inv _ := rfl

instance (c : OrdinaryChart Context) : CommRing (ChartGerm c) := (equiv c).commRing

/-- The chart wrapper retains exactly the ordinary germ ring operations. -/
def ringEquiv (c : OrdinaryChart Context) : ChartGerm c ≃+* OrdinaryGerm c.point :=
  (equiv c).ringEquiv

/-- The underlying neighborhood germ, as a ring homomorphism. -/
def germHom (c : OrdinaryChart Context) : ChartGerm c →+* Germ (𝓝 c.point) ℝ :=
  (analyticGermSubring c.point).subtype.comp (ringEquiv c).toRingHom

theorem germHom_injective (c : OrdinaryChart Context) :
    Function.Injective (germHom c) := by
  intro f g h
  exact ext (Subtype.ext h)

/-- An analytic representative regarded in its specified ambient chart. -/
def ofFun (f : (Fin c.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f c.point) :
    ChartGerm c := ⟨OrdinaryGerm.ofFun f hf⟩

/-- Partial differentiation holds all the chart's other independent slots fixed. -/
def coordinateDerivative (i : Fin c.dimension) (f : ChartGerm c) : ChartGerm c :=
  ⟨OrdinaryGerm.directionalDerivative (Pi.single i 1) f.germ⟩

@[simp]
theorem coordinateDerivative_zero (i : Fin c.dimension) : coordinateDerivative i (0 : ChartGerm c) = 0 := by
  apply ext
  exact OrdinaryGerm.directionalDerivative_zero _

end ChartGerm

/-- A derivative label keeps its ambient chart even when its result is later
pulled back to a graph. -/
structure TaggedDerivative (Context : Type u) where
  chart : OrdinaryChart Context
  slot : Fin chart.dimension

/-- Evaluate the derivative in the chart named by its label. -/
def TaggedDerivative.apply (D : TaggedDerivative Context) :
    ChartGerm D.chart → ChartGerm D.chart := ChartGerm.coordinateDerivative D.slot

/-- An analytic map from source independent coordinates to target ambient
coordinates, with the selected ordinary points identified. -/
structure OrdinaryChartMap (c d : OrdinaryChart Context) where
  toFun : (Fin c.dimension → ℝ) → (Fin d.dimension → ℝ)
  analytic : AnalyticAt ℝ toFun c.point
  map_point : toFun c.point = d.point

namespace OrdinaryChartMap

variable {c d : OrdinaryChart Context}

/-- Analytic chart pullback preserves ordinary germ algebra. -/
def pullback (φ : OrdinaryChartMap c d) : ChartGerm d →+* ChartGerm c where
  toFun f := ⟨OrdinaryGerm.pullback φ.toFun φ.analytic φ.map_point f.germ⟩
  map_zero' := ChartGerm.ext (map_zero _)
  map_one' := ChartGerm.ext (map_one _)
  map_add' f g := ChartGerm.ext (map_add _ f.germ g.germ)
  map_mul' f g := ChartGerm.ext (map_mul _ f.germ g.germ)

/-- The actual coordinate Jacobian entry as an analytic source-chart germ. -/
def jacobian (φ : OrdinaryChartMap c d) (i : Fin c.dimension) (j : Fin d.dimension) :
    ChartGerm c :=
  ChartGerm.ofFun (fun z => (fderiv ℝ φ.toFun z (Pi.single i 1)) j)
    ((((ContinuousLinearMap.proj j : (Fin d.dimension → ℝ) →L[ℝ] ℝ)).analyticAt _).comp
      ((((ContinuousLinearMap.apply ℝ (Fin d.dimension → ℝ) (Pi.single i 1) :
        ((Fin c.dimension → ℝ) →L[ℝ] (Fin d.dimension → ℝ)) →L[ℝ]
          (Fin d.dimension → ℝ))).analyticAt _).comp
        φ.analytic.fderiv))

private theorem finite_coordinate_decomposition {n : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  have hv : v = ∑ j, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  calc
    L v = L (∑ j, v j • Pi.single j (1 : ℝ)) := congrArg L hv
    _ = ∑ j, v j * L (Pi.single j 1) := by simp

/-- Differentiating a pullback uses the finite Jacobian sum. Target partials
are formed in their original ambient chart before being pulled back. -/
theorem coordinateDerivative_pullback (φ : OrdinaryChartMap c d) (i : Fin c.dimension)
    (f : ChartGerm d) :
    ChartGerm.coordinateDerivative i (φ.pullback f) =
      ∑ j : Fin d.dimension, φ.jacobian i j * φ.pullback (ChartGerm.coordinateDerivative j f) := by
  let g := OrdinaryGerm.representative f.germ
  have hg : AnalyticAt ℝ g d.point := OrdinaryGerm.analytic_representative f.germ
  have hf : f = ChartGerm.ofFun g hg := by
    apply ChartGerm.ext
    exact (OrdinaryGerm.ofFun_representative f.germ).symm
  rw [hf]
  apply ChartGerm.germHom_injective c
  simp only [map_sum, map_mul]
  change ((fun z => fderiv ℝ (g ∘ φ.toFun) z (Pi.single i 1)) : Germ (𝓝 c.point) ℝ) =
    ∑ j : Fin d.dimension,
      ((fun z => (fderiv ℝ φ.toFun z (Pi.single i 1)) j *
        fderiv ℝ g (φ.toFun z) (Pi.single j 1)) : Germ (𝓝 c.point) ℝ)
  rw [← Germ.coe_sum]
  apply Germ.coe_eq.mpr
  have ht : Tendsto φ.toFun (𝓝 c.point) (𝓝 d.point) :=
    φ.map_point ▸ φ.analytic.continuousAt
  filter_upwards [φ.analytic.eventually_analyticAt,
    ht.eventually hg.eventually_analyticAt] with z hz hgz
  rw [fderiv_comp z hgz.differentiableAt hz.differentiableAt]
  simpa only [ContinuousLinearMap.comp_apply, Finset.sum_apply] using
    finite_coordinate_decomposition (fderiv ℝ g (φ.toFun z))
      (fderiv ℝ φ.toFun z (Pi.single i 1))

/-- A retained ambient derivative equation remains the same equation after
graph pullback; it is not replaced by a tangent derivative. -/
theorem pullback_derivative_equation (φ : OrdinaryChartMap c d)
    (D : TaggedDerivative Context) (hD : D.chart = d)
    (f a : ChartGerm D.chart) (h : D.apply f = a) :
    φ.pullback (hD ▸ D.apply f) = φ.pullback (hD ▸ a) := by
  cases h
  rfl

#print axioms pullback
#print axioms jacobian
#print axioms coordinateDerivative_pullback
#print axioms pullback_derivative_equation

end OrdinaryChartMap
end Hilbert16.Retest
