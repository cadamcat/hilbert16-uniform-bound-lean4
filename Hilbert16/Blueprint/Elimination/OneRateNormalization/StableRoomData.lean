import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `StableRoomData`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- The numbers of a stable specification that bound its explicit fiber and
input rooms: the field bound relative to the state radius, the ordinary
dimension and the slow-time slack. They are invariant under rescaling of the
state. -/
structure StableRoomData where
  boundRatio : ℝ
  ordinaryDimension : ℕ
  timeSlack : ℝ
