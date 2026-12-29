import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Retest.HomogeneousReplay
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Retest.RefinementExtraction
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
/-! # Finite Taylor extraction commutes with analytic substitution -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

open scoped BigOperators Pointwise

/-! ### Section A: Complex chart Taylor transport and germ evaluation -/

private def toGerm {Context : Type*} {c : Retest.OrdinaryChart Context} :
    ComplexChartGerm c →+* Germ (𝓝 c.point) ℂ :=
  (complexAnalyticGermSubring c.point).subtype.comp (ComplexChartGerm.ringEquiv c).toRingHom

@[simp]
private theorem toGerm_mk {Context : Type*} {c : Retest.OrdinaryChart Context}
    (g : ComplexOrdinaryGerm c.point) :
    toGerm (⟨g⟩ : ComplexChartGerm c) = (g : Germ (𝓝 c.point) ℂ) := rfl

@[simp]
private theorem toGerm_ofFun {Context : Type*} {c : Retest.OrdinaryChart Context}
    (f : (Fin c.dimension → ℝ) → ℂ) (hf : AnalyticAt ℝ f c.point) :
    toGerm (ComplexChartGerm.ofFun f hf) = (f : Germ (𝓝 c.point) ℂ) := rfl

@[simp]
private theorem toGerm_chartConstant {Context : Type*} (c : Retest.OrdinaryChart Context) (z : ℂ) :
    toGerm (chartConstant c z) = ((fun _ : Fin c.dimension → ℝ => z) : Germ (𝓝 c.point) ℂ) := rfl

private def complexUnnormalizedTaylorJet {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m : ℕ} (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c)) :
    List (Retest.FlagExponent m) → (ComplexChartGerm d →+ ComplexChartGerm c)
  | [] => ComplexChartMap.pullback φ
  | a :: word =>
      { toFun f := ∑ i : Fin d.dimension, (increment i).coeff a *
          complexUnnormalizedTaylorJet φ increment word
            (ComplexChartGerm.coordinateDerivativeHom i f)
        map_zero' := by simp
        map_add' f g := by simp only [map_add, mul_add, Finset.sum_add_distrib] }

@[simp]
private theorem complexUnnormalizedTaylorJet_nil {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m : ℕ} (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (f : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment [] f = ComplexChartMap.pullback φ f := rfl

@[simp]
private theorem complexUnnormalizedTaylorJet_cons {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (a : Retest.FlagExponent m) (word : List (Retest.FlagExponent m)) (f : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment (a :: word) f =
      ∑ i : Fin d.dimension, (increment i).coeff a *
        complexUnnormalizedTaylorJet φ increment word (ComplexChartGerm.coordinateDerivativeHom i f) :=
  rfl

/-! ### Section B: Holomorphic coordinate jets and first-order real chain rule -/

@[simp]
private theorem analyticCoordinateJet_nil {s : ℕ} (f : ComplexSpace s → ℂ) (w : ComplexSpace s) :
    analyticCoordinateJet [] f w = f w := rfl

@[simp]
private theorem analyticCoordinateJet_cons {s : ℕ} (i : Fin s) (word : List (Fin s))
    (f : ComplexSpace s → ℂ) (w : ComplexSpace s) :
    analyticCoordinateJet (i :: word) f w =
      fderiv ℂ (analyticCoordinateJet word f) w (Pi.single i 1) := rfl

/-! ### Section C: Inductive Faà di Bruno on complexUnnormalizedTaylorJet -/

/-! ### Section D: Homogeneous analytic arrays and binomial split -/

/-! ### Section D.3: Replay and transport assembly -/

end Hilbert16.PacketCalculus
