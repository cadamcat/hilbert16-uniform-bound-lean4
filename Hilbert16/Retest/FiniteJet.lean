import Mathlib.Analysis.Calculus.FDeriv.Mul
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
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

/-- The additive map furnished by the actual ambient derivative. -/
def directionalDerivativeHom (v : E) : OrdinaryGerm x →+ OrdinaryGerm x where
  toFun := directionalDerivative v
  map_zero' := directionalDerivative_zero v
  map_add' := directionalDerivative_add v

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

/-- Finite coefficient extraction whose summands are actual weighted ambient
germ jets. The fixed weights and derivative words specify the extraction. -/
def jetCoefficientTransport {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (φ : OrdinaryChartMap c d)
    (word : FlagExponent n × List (FlagExponent n) → List (Fin d.dimension))
    (weight : FlagExponent n × List (FlagExponent n) → ChartGerm c) :
    (FlagExponent n → ChartGerm d) →+ (FlagExponent n → ChartGerm c) :=
  coefficientTransport hA hB hpos (fun p => φ.weightedJet (word p) (weight p))

/-- Each output is the collision sum over the proved finite coefficient fiber. -/
theorem jetCoefficientTransport_apply {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (φ : OrdinaryChartMap c d)
    (word : FlagExponent n × List (FlagExponent n) → List (Fin d.dimension))
    (weight : FlagExponent n × List (FlagExponent n) → ChartGerm c)
    (a : FlagExponent n → ChartGerm d) (g : FlagExponent n) :
    jetCoefficientTransport hA hB hpos φ word weight a g =
      extractTaylorCoefficient hA hB hpos
        (fun p => weight p * φ.pullback (ChartGerm.iteratedJet (word p) (a p.1))) g := rfl

/-- Germ identities on the retained raw support descend through actual jets,
ordinary pullback, analytic weights and all finite coefficient collisions. -/
theorem jetCoefficientTransport_congr {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (φ : OrdinaryChartMap c d)
    (word : FlagExponent n × List (FlagExponent n) → List (Fin d.dimension))
    (weight : FlagExponent n × List (FlagExponent n) → ChartGerm c)
    {a b : FlagExponent n → ChartGerm d} (h : Set.EqOn a b A) :
    jetCoefficientTransport hA hB hpos φ word weight a =
      jetCoefficientTransport hA hB hpos φ word weight b :=
  coefficientTransport_congr hA hB hpos _ h

/-- Vanishing source coefficient germs produce vanishing extracted germs. -/
theorem jetCoefficientTransport_eq_zero {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (φ : OrdinaryChartMap c d)
    (word : FlagExponent n × List (FlagExponent n) → List (Fin d.dimension))
    (weight : FlagExponent n × List (FlagExponent n) → ChartGerm c)
    {a : FlagExponent n → ChartGerm d} (h : Set.EqOn a 0 A) :
    jetCoefficientTransport hA hB hpos φ word weight a = 0 := by
  rw [jetCoefficientTransport_congr hA hB hpos φ word weight h]
  exact map_zero _

#print axioms OrdinaryGerm.directionalDerivative_add
#print axioms OrdinaryGerm.directionalDerivative_mul
#print axioms OrdinaryGerm.directionalDerivativeHom
#print axioms ChartGerm.coordinateDerivative_mul
#print axioms ChartGerm.iteratedJet_append
#print axioms OrdinaryChartMap.weightedJet
#print axioms jetCoefficientTransport
#print axioms jetCoefficientTransport_congr
#print axioms jetCoefficientTransport_eq_zero

end Hilbert16.Retest
