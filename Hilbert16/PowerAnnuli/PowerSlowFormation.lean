import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Logic.Equiv.Defs
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fintype.Card
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoundaryPassages.PassageGeometry
import Hilbert16.Flows.Basic
import Hilbert16.ScalarSubdivision.RealHolomorphicJets
import Hilbert16.TerminalAnnuli.CatalogPack
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.FactorLipschitz
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.PathBounds
/-!
# Slow-profile lists from vanishing rate families

Source design (`06-additive.tex`, `10-terminal.tex:488–513`): profiles whose
rate vanishes form the slow family, with the profile powers as exponents;
nonvanishing rates go to the left/right charge families by sign. Since every
profile has a nonzero power somewhere (`ScalarProfiles.nonconstant`), slow
exponents are automatically nonzero. This file builds the slow list from an
abstract rate/power pair; charge lists follow the same pattern with a common
denominator.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint

variable {n : ℕ}

/-- Vanishing-rate index set. -/
def slowIndexSet (d : Fin n → ℚ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => d j = 0)

/-- Slow list of the vanishing-rate subfamily. -/
def slowListOfVanishing (d p : Fin n → ℚ)
    (h : ∀ j, d j = 0 → p j ≠ 0) : SlowProfileList where
  count := (slowIndexSet d).card
  exponent := fun k => p ((slowIndexSet d).orderEmbOfFin rfl k)
  nonzero := fun k => h _
    ((Finset.mem_filter.mp ((slowIndexSet d).orderEmbOfFin_mem rfl k)).2)

/-- Every slow exponent is a power at a vanishing-rate index. -/
theorem slowListOfVanishing_mem (d p : Fin n → ℚ)
    (h : ∀ j, d j = 0 → p j ≠ 0) (k : Fin (slowListOfVanishing d p h).count) :
    ∃ j, d j = 0 ∧ (slowListOfVanishing d p h).exponent k = p j := by
  refine ⟨(slowIndexSet d).orderEmbOfFin rfl k,
    (Finset.mem_filter.mp ((slowIndexSet d).orderEmbOfFin_mem rfl _)).2, rfl⟩

end Hilbert16.PowerAnnuli

#print axioms Hilbert16.PowerAnnuli.slowListOfVanishing_mem
