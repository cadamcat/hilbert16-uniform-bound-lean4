import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `StableFormalEquations`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Exact coefficient form of
`h*T_s + (-1+h*b)*u*T_u = -T + h*g(s,T)` and `b=g_v(s,T(s,0))`.
The linear fiber coefficient is one and all other zero-slow-order
coefficients vanish. Source: `07-regular.tex:205–219,305–332`. -/
structure StableFormalEquations (S : StableSpec) (U : Set (StableSlowPoint S))
    (T : StableFormalArray S) (b : ℕ → StableSlowPoint S → ℂ) : Prop where
  at_zero : ∀ m x, x ∈ U → T 0 m x = if m = 1 then 1 else 0
  linear : ∀ j x, x ∈ U → T j 1 x = if j = 0 then 1 else 0
  slope : ∀ j x, x ∈ U → b j x = stableComposition S T 1 j 0 x
  conjugacy : ∀ j m x, x ∈ U →
    (if j = 0 then 0 else deriv (fun s => T (j - 1) m (s, x.2)) x.1) -
      (m : ℂ) * T j m x +
        (m : ℂ) * ∑ r ∈ Finset.range j, b r x * T (j - 1 - r) m x =
      -T j m x + if j = 0 then 0 else stableComposition S T 0 (j - 1) m x
