import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.Pending.ArithmeticHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandTailHeldEntries
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.CoefficientHeldPreparation
import Hilbert16.OwningSymbols.Pending.SeriesHeldPreparation
import Hilbert16.OwningSymbols.Pending.TailHeldWithZerosAdapters
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.TailSeries
/-! # Held coefficient series with the core's fixed zero items

Source: 04-calculus.tex:245–268,280–304,356–390.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p i : Fin m}
  {π π' : Space p.val} {hi : i.val + 1 < m}

def CoefTail.HeldWithZeros (x : CoefTail C D p π) : Prop := x.tail.HeldWithZeros

theorem CoefTail.zero_heldWithZeros : (CoefTail.zero C D p π).HeldWithZeros :=
  CoefTail.zero_heldPreparation.1.withFixedZeros

theorem CoefTail.const_heldWithZeros (c : ℂ) : (CoefTail.const C D p π c).HeldWithZeros :=
  (CoefTail.const_heldPreparation c).1.withFixedZeros

theorem CoefTail.cast_heldWithZeros {x : CoefTail C D p π} {same : π = π'}
    (kept : x.HeldWithZeros) : (x.cast same).HeldWithZeros := by
  subst π'
  exact kept

theorem CoefTail.add_heldWithZeros {x y : CoefTail C D p π}
    (first : x.HeldWithZeros) (second : y.HeldWithZeros) : (x.add y).HeldWithZeros :=
  sumTailCoreOf_heldWithZeros x.tail y.tail first second

theorem CoefTail.sum_heldWithZeros (xs : List (CoefTail C D p π))
    (each : ∀ x ∈ xs, x.HeldWithZeros) : (CoefTail.sum xs).HeldWithZeros := by
  induction xs with
  | nil => exact CoefTail.zero_heldWithZeros
  | cons x xs ih =>
    exact CoefTail.add_heldWithZeros (each x List.mem_cons_self)
      (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

theorem CoefTail.mul_heldWithZeros {x : CoefTail C D p π} {y : CoefTail C D p π'}
    {nonneg₁ : ∀ l, 0 ≤ π l} {nonneg₂ : ∀ l, 0 ≤ π' l}
    {control : TailProductControl x.tail y.tail}
    (first : x.HeldWithZeros) (second : y.HeldWithZeros) :
    (x.mul y nonneg₁ nonneg₂ control).HeldWithZeros :=
  productTailCoreOf_heldWithZeros x.tail y.tail nonneg₁ nonneg₂ control first second

namespace TailSeries

/-- Every actual coefficient of the selected series has a held preparation
in the fixed zero request. -/
def HeldWithZeros (x : TailSeries C D i hi) : Prop := ∀ a, (x.coef a).HeldWithZeros

theorem HeldPreparation.withFixedZeros {x : TailSeries C D i hi} (kept : x.HeldPreparation) :
    x.HeldWithZeros := fun a => (kept a).1.withFixedZeros

theorem add_heldWithZeros {x y : TailSeries C D i hi}
    (first : x.HeldWithZeros) (second : y.HeldWithZeros) : (x.add y).HeldWithZeros :=
  fun a => CoefTail.add_heldWithZeros (first a) (second a)

theorem listSum_heldWithZeros (xs : List (TailSeries C D i hi))
    (each : ∀ x ∈ xs, x.HeldWithZeros) : (listSum C D i hi xs).HeldWithZeros := by
  induction xs with
  | nil => exact zero_heldPreparation.withFixedZeros
  | cons x xs ih =>
    exact add_heldWithZeros (each x List.mem_cons_self)
      (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

theorem later_heldWithZeros {x : CoefTail C D (⟨i.val + 1, hi⟩ : Fin m) 0}
    (kept : x.HeldWithZeros) : (later x).HeldWithZeros := by
  intro a
  by_cases zero : a = 0
  · simp only [later, dite_eq_left zero]
    exact CoefTail.cast_heldWithZeros kept
  · simp only [later, dite_eq_right zero]
    exact CoefTail.zero_heldWithZeros

theorem scale_heldWithZeros (c : ℂ) {x : TailSeries C D i hi}
    (kept : x.HeldWithZeros) : (x.scale c).HeldWithZeros := by
  intro a
  by_cases mem : a ∈ x.support
  · simp only [scale, dite_eq_left mem]
    exact CoefTail.cast_heldWithZeros (CoefTail.mul_heldWithZeros (CoefTail.const_heldWithZeros c) (kept a))
  · simp only [scale, dite_eq_right mem]
    exact CoefTail.zero_heldWithZeros

theorem posPart_heldWithZeros {x : TailSeries C D i hi} (kept : x.HeldWithZeros) : x.posPart.HeldWithZeros := by
  intro a
  by_cases zero : a = 0
  · simp only [posPart, if_pos zero]
    exact CoefTail.zero_heldWithZeros
  · simpa only [posPart, if_neg zero] using kept a

theorem euler_heldWithZeros {x : TailSeries C D i hi} (kept : x.HeldWithZeros) : x.euler.HeldWithZeros := by
  intro a
  by_cases mem : a ∈ x.support \ {0}
  · simp only [euler, dite_eq_left mem]
    exact CoefTail.cast_heldWithZeros (CoefTail.mul_heldWithZeros (CoefTail.const_heldWithZeros _) (kept a))
  · simp only [euler, dite_eq_right mem]
    exact CoefTail.zero_heldWithZeros

theorem mul_heldWithZeros {x y : TailSeries C D i hi} (control : x.ProductControl y)
    (first : x.HeldWithZeros) (second : y.HeldWithZeros) : (x.mul y control).HeldWithZeros := by
  intro a
  simp only [mul]
  apply CoefTail.sum_heldWithZeros
  intro z mem
  obtain ⟨pair, _, rfl⟩ := List.mem_map.mp mem
  exact CoefTail.cast_heldWithZeros (CoefTail.mul_heldWithZeros (first pair.1.1) (second pair.1.2))

theorem pow_heldWithZeros {x : TailSeries C D i hi} (kept : x.HeldWithZeros)
    (d : ℕ) (control : x.PowerControl d) : (x.pow d control).HeldWithZeros := by
  induction d with
  | zero => exact (constant_heldPreparation 1).withFixedZeros
  | succ d ih =>
    rw [pow_succ]
    exact mul_heldWithZeros _ (ih control.1) kept

theorem locSum_heldWithZeros (x : ℕ → TailSeries C D i hi) (each : ∀ d, (x d).HeldWithZeros)
    (δ : ℝ) (positive : 0 < δ) (support : ∀ d, ∀ a ∈ (x d).support, d * δ ≤ a) :
    (locSum x δ positive support).HeldWithZeros := by
  intro a
  simp only [locSum]
  apply CoefTail.sum_heldWithZeros
  intro z mem
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
  exact each d a

theorem geom_heldWithZeros {x : TailSeries C D i hi} (kept : x.HeldWithZeros)
    (positive : x.Positive) (control : ∀ d, x.PowerControl d) : (x.geom positive control).HeldWithZeros :=
  locSum_heldWithZeros _ (fun d => pow_heldWithZeros kept d (control d)) _ _ _

theorem exp_heldWithZeros {x : TailSeries C D i hi} (kept : x.HeldWithZeros)
    (positive : x.Positive) (control : ∀ d, x.PowerControl d) : (x.exp positive control).HeldWithZeros :=
  locSum_heldWithZeros _ (fun d => scale_heldWithZeros _ (pow_heldWithZeros kept d (control d))) _ _ _

#print axioms geom_heldWithZeros
#print axioms exp_heldWithZeros

end TailSeries
end Hilbert16.OwningSymbols
