import Mathlib.Analysis.Calculus.FDeriv.Mul
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientTransport
/-!
# Finite ambient jets and coefficient extraction

Ordinary germ differentiation is additive and satisfies the product rule.
Finite words of chart-tagged derivatives, followed by analytic pullback and
multiplication by a fixed analytic weight, therefore give actual additive
coefficient maps. The finite Taylor fibers make their collision sums defined
and preserve coefficient identities.
-/

noncomputable section

open Filter
open scoped Topology

namespace Hilbert16.Retest

universe u v

namespace OrdinaryGerm

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Ambient directional differentiation respects ordinary germ addition. -/
theorem directionalDerivative_add (v : E) (f g : OrdinaryGerm x) :
    directionalDerivative v (f + g) = directionalDerivative v f + directionalDerivative v g := by
  rcases f.property with ⟨f', hf, hfa⟩
  rcases g.property with ⟨g', hg, hga⟩
  have hff : f = ofFun f' hfa := Subtype.ext hf.symm
  have hgg : g = ofFun g' hga := Subtype.ext hg.symm
  rw [hff, hgg]
  apply Subtype.ext
  change ((fun z => fderiv ℝ (f' + g') z v) : Germ (𝓝 x) ℝ) =
    ((fun z => fderiv ℝ f' z v + fderiv ℝ g' z v) : Germ (𝓝 x) ℝ)
  apply Germ.coe_eq.mpr
  filter_upwards [hfa.eventually_analyticAt, hga.eventually_analyticAt] with z hfz hgz
  exact congrArg (fun L : E →L[ℝ] ℝ => L v)
    (fderiv_add hfz.differentiableAt hgz.differentiableAt)

/-- The product rule holds as an equality of analytic ordinary germs. -/
theorem directionalDerivative_mul (v : E) (f g : OrdinaryGerm x) :
    directionalDerivative v (f * g) =
      directionalDerivative v f * g + f * directionalDerivative v g := by
  rcases f.property with ⟨f', hf, hfa⟩
  rcases g.property with ⟨g', hg, hga⟩
  have hff : f = ofFun f' hfa := Subtype.ext hf.symm
  have hgg : g = ofFun g' hga := Subtype.ext hg.symm
  rw [hff, hgg]
  apply Subtype.ext
  change ((fun z => fderiv ℝ (f' * g') z v) : Germ (𝓝 x) ℝ) =
    ((fun z => fderiv ℝ f' z v * g' z + f' z * fderiv ℝ g' z v) : Germ (𝓝 x) ℝ)
  apply Germ.coe_eq.mpr
  filter_upwards [hfa.eventually_analyticAt, hga.eventually_analyticAt] with z hfz hgz
  simpa [mul_comm, add_comm] using
    congrArg (fun L : E →L[ℝ] ℝ => L v)
      (fderiv_mul hfz.differentiableAt hgz.differentiableAt)

end OrdinaryGerm

variable {Context : Type v}

namespace ChartGerm

variable {c : OrdinaryChart Context}

/-- The coordinate derivative as an additive endomorphism of its ambient chart. -/
def coordinateDerivativeHom (i : Fin c.dimension) : ChartGerm c →+ ChartGerm c where
  toFun := coordinateDerivative i
  map_zero' := coordinateDerivative_zero i
  map_add' f g := by
    apply ext
    exact OrdinaryGerm.directionalDerivative_add _ f.germ g.germ

/-- The ambient coordinate product rule retains the chart on every term. -/
theorem coordinateDerivative_mul (i : Fin c.dimension) (f g : ChartGerm c) :
    coordinateDerivative i (f * g) = coordinateDerivative i f * g + f * coordinateDerivative i g := by
  apply ext
  exact OrdinaryGerm.directionalDerivative_mul _ f.germ g.germ

/-- A finite ambient jet. The first listed coordinate is the outer derivative. -/
def iteratedJet : List (Fin c.dimension) → (ChartGerm c →+ ChartGerm c)
  | [] => AddMonoidHom.id _
  | i :: word => (coordinateDerivativeHom i).comp (iteratedJet word)

/-- Concatenating ambient derivative words composes their actual jet maps. -/
theorem iteratedJet_append (word tail : List (Fin c.dimension)) :
    iteratedJet (word ++ tail) = (iteratedJet word).comp (iteratedJet tail) := by
  induction word with
  | nil => ext f; rfl
  | cons i word ih =>
      apply AddMonoidHom.ext
      intro f
      change coordinateDerivative i (iteratedJet (word ++ tail) f) =
        coordinateDerivative i (iteratedJet word (iteratedJet tail f))
      exact congrArg (coordinateDerivative i)
        (congrArg (fun H : ChartGerm c →+ ChartGerm c => H f) ih)

end ChartGerm

namespace OrdinaryChartMap

variable {c d : OrdinaryChart Context}

/-- Differentiate in the retained ambient chart, then pull back and multiply
by a fixed analytic weight in the new chart. -/
def weightedJet (φ : OrdinaryChartMap c d) (word : List (Fin d.dimension))
    (weight : ChartGerm c) : ChartGerm d →+ ChartGerm c where
  toFun f := weight * φ.pullback (ChartGerm.iteratedJet word f)
  map_zero' := by simp
  map_add' f g := by simp only [map_add, mul_add]

end OrdinaryChartMap

variable {n : ℕ} {c d : OrdinaryChart Context}

end Hilbert16.Retest
