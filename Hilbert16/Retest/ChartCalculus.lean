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

end OrdinaryChartMap
end Hilbert16.Retest
