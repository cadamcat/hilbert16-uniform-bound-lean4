import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Iterate
import Mathlib.Data.NNReal.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Order.Fin.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Retest.PrefixSupport
/-!
# Complete finite truncations of an implicit correction

The truncation keeps every exponent of the positive seed semigroup below
its cutoff. Its choices precede numerical path families and root samples.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A complete finite owning truncation of the formal correction, rather
than a selected finite subset of its support. The cutoff can be increased
to pay independent derivative and finite Taylor losses.
Source: 04-calculus.tex:1033–1067. -/
structure OwningCorrectionTruncation (S : PositiveImplicitSeeds 1) (budget : ℝ) where
  cutoff : ℝ
  deeper : budget < cutoff
  terms : Finset ℝ
  exact_terms : ∀ a, a ∈ terms ↔ owningExponent a ∈ implicitPositiveClosure S ∧ a < cutoff

namespace OwningCorrectionTruncation

variable {S : PositiveImplicitSeeds 1} {budget : ℝ}

/-- Every retained term is strictly positive; the ordinary root is not
included in the correction sum. -/
theorem positive (T : OwningCorrectionTruncation S budget) : ∀ a ∈ T.terms, 0 < a := by
  intro a ha
  have h := (implicitSeedGeometry S).positive _ ((T.exact_terms a).mp ha).1
  change (toLex (0, PUnit.unit) : ℝ ×ₗ PUnit) < toLex (a, PUnit.unit) at h
  exact (Prod.Lex.lt_iff.mp h).resolve_right (fun hc => lt_irrefl _ hc.2)

/-- Every possible correction exponent below the requested budget is
retained, including collisions of different finite seed words. -/
theorem retains (T : OwningCorrectionTruncation S budget) {a : ℝ}
    (ha : owningExponent a ∈ implicitPositiveClosure S) (hb : a ≤ budget) : a ∈ T.terms :=
  (T.exact_terms a).mpr ⟨ha, hb.trans_lt T.deeper⟩

/-- Every omitted possible correction exponent is beyond the budget. -/
theorem omitted (T : OwningCorrectionTruncation S budget) {a : ℝ}
    (ha : owningExponent a ∈ implicitPositiveClosure S) (hb : a ∉ T.terms) : budget < a :=
  lt_of_not_ge (fun h => hb (T.retains ha h))

end OwningCorrectionTruncation

/-- Successive-prefix left finiteness makes this whole one-coordinate
truncation finite. No infinite formal series is evaluated.
Source: 04-calculus.tex:1038–1055. -/
theorem owning_correction_truncation_exists (S : PositiveImplicitSeeds 1) (budget : ℝ) :
    Nonempty (OwningCorrectionTruncation S budget) := by
  classical
  have hfinite : {a : ℝ | owningExponent a ∈ implicitPositiveClosure S ∧ a < budget + 1}.Finite := by
    apply ((implicitSeedGeometry S).prefixLeftFinite.1 (budget + 1)).subset
    intro a ha
    exact ⟨⟨owningExponent a, ha.1, rfl⟩, ha.2.le⟩
  exact ⟨{
    cutoff := budget + 1
    deeper := by linarith
    terms := hfinite.toFinset
    exact_terms := by simp
  }⟩

/-- Higher ambient derivative control restricts to any lower requested
order without changing the equation, room, inverse or constants. -/
theorem ComplexRootFieldBounds.mono {p q r s : ℕ} {P : ComplexTubeEquation p q}
    {M L : ℝ} (H : ComplexRootFieldBounds P s M L) (hrs : r ≤ s) :
    ComplexRootFieldBounds P r M L where
  inverse := H.inverse
  derivative := fun word hp hw y hy x hx =>
    H.derivative word hp (hw.trans (Nat.add_le_add_right hrs 1)) y hy x hx

#print axioms OwningCorrectionTruncation.positive
#print axioms OwningCorrectionTruncation.retains
#print axioms OwningCorrectionTruncation.omitted
#print axioms owning_correction_truncation_exists
#print axioms ComplexRootFieldBounds.mono

end Hilbert16.Blueprint
