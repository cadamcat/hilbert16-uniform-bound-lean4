import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.Ring.TransferInstance
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.PrefixSupport
/-!
# Chart-tagged finite jets of lateral coefficients

Taylor extraction uses actual weighted ambient germ derivatives followed by
ordinary analytic pullback. The finite support fibers are those of successive
prefix extraction, so an equality is transported through already extracted
coefficients rather than inferred from matching primitive identifiers.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Filter
open scoped Topology

universe u v

namespace ComplexOrdinaryGerm

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Ambient directional differentiation respects ordinary germ addition. -/
theorem directionalDerivative_add (v : E) (f g : ComplexOrdinaryGerm x) :
    directionalDerivative v (f + g) = directionalDerivative v f + directionalDerivative v g := by
  rcases f.property with ⟨f', hf, hfa⟩
  rcases g.property with ⟨g', hg, hga⟩
  have hff : f = ofFun f' hfa := Subtype.ext hf.symm
  have hgg : g = ofFun g' hga := Subtype.ext hg.symm
  rw [hff, hgg]
  apply Subtype.ext
  change ((fun z => fderiv ℝ (f' + g') z v) : Germ (𝓝 x) ℂ) =
    ((fun z => fderiv ℝ f' z v + fderiv ℝ g' z v) : Germ (𝓝 x) ℂ)
  apply Germ.coe_eq.mpr
  filter_upwards [hfa.eventually_analyticAt, hga.eventually_analyticAt] with z hfz hgz
  exact congrArg (fun L : E →L[ℝ] ℂ => L v)
    (fderiv_add hfz.differentiableAt hgz.differentiableAt)

/-- The product rule holds as an equality of analytic ordinary germs. -/
theorem directionalDerivative_mul (v : E) (f g : ComplexOrdinaryGerm x) :
    directionalDerivative v (f * g) =
      directionalDerivative v f * g + f * directionalDerivative v g := by
  rcases f.property with ⟨f', hf, hfa⟩
  rcases g.property with ⟨g', hg, hga⟩
  have hff : f = ofFun f' hfa := Subtype.ext hf.symm
  have hgg : g = ofFun g' hga := Subtype.ext hg.symm
  rw [hff, hgg]
  apply Subtype.ext
  change ((fun z => fderiv ℝ (f' * g') z v) : Germ (𝓝 x) ℂ) =
    ((fun z => fderiv ℝ f' z v * g' z + f' z * fderiv ℝ g' z v) : Germ (𝓝 x) ℂ)
  apply Germ.coe_eq.mpr
  filter_upwards [hfa.eventually_analyticAt, hga.eventually_analyticAt] with z hfz hgz
  simpa [mul_comm, add_comm] using
    congrArg (fun L : E →L[ℝ] ℂ => L v)
      (fderiv_mul hfz.differentiableAt hgz.differentiableAt)

/-- The additive map furnished by the actual ambient derivative. -/
def directionalDerivativeHom (v : E) : ComplexOrdinaryGerm x →+ ComplexOrdinaryGerm x where
  toFun := directionalDerivative v
  map_zero' := directionalDerivative_zero v
  map_add' := directionalDerivative_add v

end ComplexOrdinaryGerm

/-- A lateral coefficient keeps the complete ordinary chart tag. -/
structure ComplexChartGerm {Context : Type u} (c : Retest.OrdinaryChart Context) where
  germ : ComplexOrdinaryGerm c.point

namespace ComplexChartGerm

variable {Context : Type u} {c : Retest.OrdinaryChart Context}

@[ext]
theorem ext {f g : ComplexChartGerm c} (h : f.germ = g.germ) : f = g := by
  cases f
  cases g
  cases h
  rfl

def equiv (c : Retest.OrdinaryChart Context) : ComplexChartGerm c ≃ ComplexOrdinaryGerm c.point where
  toFun := ComplexChartGerm.germ
  invFun := ComplexChartGerm.mk
  left_inv f := by cases f; rfl
  right_inv _ := rfl

instance (c : Retest.OrdinaryChart Context) : CommRing (ComplexChartGerm c) := (equiv c).commRing

def ringEquiv (c : Retest.OrdinaryChart Context) :
    ComplexChartGerm c ≃+* ComplexOrdinaryGerm c.point := (equiv c).ringEquiv

def ofFun (f : (Fin c.dimension → ℝ) → ℂ) (hf : AnalyticAt ℝ f c.point) :
    ComplexChartGerm c := ⟨ComplexOrdinaryGerm.ofFun f hf⟩

def coordinateDerivative (i : Fin c.dimension) (f : ComplexChartGerm c) : ComplexChartGerm c :=
  ⟨ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1) f.germ⟩

@[simp]
theorem coordinateDerivative_zero (i : Fin c.dimension) :
    coordinateDerivative i (0 : ComplexChartGerm c) = 0 := by
  apply ext
  exact ComplexOrdinaryGerm.directionalDerivative_zero _

def coordinateDerivativeHom (i : Fin c.dimension) : ComplexChartGerm c →+ ComplexChartGerm c where
  toFun := coordinateDerivative i
  map_zero' := coordinateDerivative_zero i
  map_add' f g := by
    apply ext
    exact ComplexOrdinaryGerm.directionalDerivative_add _ _ _

def iteratedJet : List (Fin c.dimension) → (ComplexChartGerm c →+ ComplexChartGerm c)
  | [] => AddMonoidHom.id _
  | i :: word => (coordinateDerivativeHom i).comp (iteratedJet word)

end ComplexChartGerm

namespace ComplexChartMap

variable {Context : Type u} {c d : Retest.OrdinaryChart Context}

/-- Actual analytic coordinate pullback on lateral coefficient germs. -/
def pullback (φ : Retest.OrdinaryChartMap c d) : ComplexChartGerm d →+* ComplexChartGerm c where
  toFun f := ⟨ComplexOrdinaryGerm.pullback φ.toFun φ.analytic φ.map_point f.germ⟩
  map_zero' := ComplexChartGerm.ext (map_zero _)
  map_one' := ComplexChartGerm.ext (map_one _)
  map_add' f g := ComplexChartGerm.ext (map_add _ f.germ g.germ)
  map_mul' f g := ComplexChartGerm.ext (map_mul _ f.germ g.germ)

/-- Differentiate in the old ambient chart, then pull back and apply the fixed
analytic weight. Both real and imaginary lateral parts use the same chart. -/
def weightedJet (φ : Retest.OrdinaryChartMap c d) (word : List (Fin d.dimension))
    (weight : ComplexChartGerm c) : ComplexChartGerm d →+ ComplexChartGerm c where
  toFun f := weight * pullback φ (ComplexChartGerm.iteratedJet word f)
  map_zero' := by simp
  map_add' f g := by simp only [map_add, mul_add]

end ComplexChartMap

/-- A concrete finite Taylor extraction with chart-tagged ambient jets.
Source: 04-calculus.tex:245–277; 05-elimination.tex:1038–1051. -/
def complexJetCoefficientTransport {Context : Type u} {c d : Retest.OrdinaryChart Context}
    {m : ℕ} {A B : Set (Retest.FlagExponent m)}
    (hA : Retest.PrefixLeftFinite A) (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (φ : Retest.OrdinaryChartMap c d)
    (word : Retest.FlagExponent m × List (Retest.FlagExponent m) → List (Fin d.dimension))
    (weight : Retest.FlagExponent m × List (Retest.FlagExponent m) → ComplexChartGerm c) :
    (Retest.FlagExponent m → ComplexChartGerm d) →+
      (Retest.FlagExponent m → ComplexChartGerm c) :=
  Retest.coefficientTransport hA hB hpos
    (fun p => ComplexChartMap.weightedJet φ (word p) (weight p))

/-- Zero survives actual finite weighted-jet extraction. Primitive descent to
this operator remains a separate equality to be proved for each model. -/
theorem complexJetCoefficientTransport_zero {Context : Type u}
    {c d : Retest.OrdinaryChart Context} {m : ℕ} {A B : Set (Retest.FlagExponent m)}
    (hA : Retest.PrefixLeftFinite A) (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (φ : Retest.OrdinaryChartMap c d)
    (word : Retest.FlagExponent m × List (Retest.FlagExponent m) → List (Fin d.dimension))
    (weight : Retest.FlagExponent m × List (Retest.FlagExponent m) → ComplexChartGerm c) :
    complexJetCoefficientTransport hA hB hpos φ word weight 0 = 0 :=
  map_zero _

#print axioms ComplexOrdinaryGerm.directionalDerivative_add
#print axioms ComplexOrdinaryGerm.directionalDerivative_mul
#print axioms complexJetCoefficientTransport_zero

end Hilbert16.Blueprint
