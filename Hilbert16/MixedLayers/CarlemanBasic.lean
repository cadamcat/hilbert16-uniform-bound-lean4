import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Exponential
/-!
# Chronological forests split at their latest event

A forest with `k` ordered root slots either has no event (all slots are
homogeneous input leaves) or has a latest event. That event sits in one root
slot; removing it frees its children, which take its place among the root
slots. The value of a forest at time `t` is the propagated product of its
slots; the latest event contributes one Duhamel integral. Summing over all
forests with `k` slots gives a solution of the linearized system satisfied by
the `k`-th powers of the scalar state (the Carleman system), and summing over
the forests with one slot gives the state itself.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set

/-- A family `X k` of forests with `k` ordered root slots, split by removing the
latest event: a forest with `k + 1` slots is either the input-leaf forest
(present only when homogeneous inputs are allowed) or a choice of root slot,
an event label `e`, and a forest with `k + arity e` slots. -/
structure LatestEventSplit (ι : Type) (arity : ι → ℕ) (inputs : Bool) (X : ℕ → Type) where
  events : ∀ {k : ℕ}, X k → ℕ
  zero : X 0 ≃ Unit
  split : ∀ k : ℕ, X (k + 1) ≃
    ({_u : Unit // inputs = true} ⊕ ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)))
  events_leaf : ∀ k u, events ((split k).symm (Sum.inl u)) = 0
  events_event : ∀ k (slot : Fin (k + 1)) (e : ι) (F : X (k + arity e)),
    events ((split k).symm (Sum.inr ⟨slot, e, F⟩)) = events F + 1

/-- Time-dependent forest values obeying the latest-event recursion: input
leaves are homogeneous solutions, and the latest event at time `s` contributes
its rate times the value of the remaining forest, propagated over `[s, t]`
by the damping of all `k + 1` root slots. -/
structure LatestEventValues {ι : Type} {arity : ι → ℕ} {inputs : Bool} {X : ℕ → Type}
    (D : LatestEventSplit ι arity inputs X) where
  rate : ι → ℝ → ℂ
  damping : ℝ
  start : ℂ
  value : ∀ k, X k → ℝ → ℂ
  damping_nonneg : 0 ≤ damping
  start_inputs : inputs = false → start = 0
  rate_continuous : ∀ e, Continuous (rate e)
  value_continuous : ∀ k F, Continuous (value k F)
  value_zero : ∀ F t, value 0 F t = 1
  value_leaf : ∀ k u t, value (k + 1) ((D.split k).symm (Sum.inl u)) t =
    ((Real.exp (-(damping * t)) : ℂ) * start) ^ (k + 1)
  value_event : ∀ k (slot : Fin (k + 1)) (e : ι) (F : X (k + arity e)) (t : ℝ), 0 ≤ t →
    value (k + 1) ((D.split k).symm (Sum.inr ⟨slot, e, F⟩)) t =
      ∫ s in (0 : ℝ)..t, (Real.exp (-(((k : ℝ) + 1) * damping * (t - s))) : ℂ) *
        (rate e s * value (k + arity e) F s)

/-- Summed forest values with `k` root slots. -/
def LatestEventValues.sum {ι : Type} {arity : ι → ℕ} {inputs : Bool} {X : ℕ → Type}
    {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D) (k : ℕ) (t : ℝ) : ℂ :=
  ∑' F : X k, V.value k F t

/-- Integrated rate bound at a weight radius `ρ`: the rates weighted by
`ρ ^ arity` are summable at each time of `[0, 1]`, with sum at most `ℓ`. -/
def RateBound {ι : Type} (arity : ι → ℕ) (rate : ι → ℝ → ℂ) (ℓ : ℝ → ℝ) (ρ : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, Summable (fun e => ‖rate e s‖ * ρ ^ arity e) ∧
    ∑' e, ‖rate e s‖ * ρ ^ arity e ≤ ℓ s

end Hilbert16.MixedLayers
