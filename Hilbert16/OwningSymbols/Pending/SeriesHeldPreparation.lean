import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.Pending.CoefficientHeldPreparation
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-! # Held preparation of the finite coefficients of a band series

Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:245–268,280–304,356–390.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols.TailSeries

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- Every coefficient of the selected series has a held preparation. -/
def HeldPreparation (x : TailSeries C D i hi) : Prop := ∀ a, (x.coef a).HeldPreparation

theorem zero_heldPreparation : (zero C D i hi).HeldPreparation :=
  fun _ => CoefTail.zero_heldPreparation

theorem add_heldPreparation {x y : TailSeries C D i hi}
    (first : x.HeldPreparation) (second : y.HeldPreparation) : (x.add y).HeldPreparation :=
  fun a => CoefTail.add_heldPreparation (first a) (second a)

theorem listSum_heldPreparation (xs : List (TailSeries C D i hi))
    (each : ∀ x ∈ xs, x.HeldPreparation) : (listSum C D i hi xs).HeldPreparation := by
  induction xs with
  | nil => exact zero_heldPreparation
  | cons x xs ih =>
    exact add_heldPreparation (each x List.mem_cons_self)
      (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

theorem later_heldPreparation {x : CoefTail C D (⟨i.val + 1, hi⟩ : Fin m) 0}
    (kept : x.HeldPreparation) : (later x).HeldPreparation := by
  intro a
  by_cases zero : a = 0
  · simp only [later, dif_pos zero]
    exact CoefTail.cast_heldPreparation kept
  · simp only [later, dif_neg zero]
    exact CoefTail.zero_heldPreparation

theorem constant_heldPreparation (c : ℂ) : (constant C D i hi c).HeldPreparation :=
  later_heldPreparation (CoefTail.const_heldPreparation c)

theorem scale_heldPreparation (c : ℂ) {x : TailSeries C D i hi}
    (kept : x.HeldPreparation) : (x.scale c).HeldPreparation := by
  intro a
  by_cases mem : a ∈ x.support
  · simp only [scale, dif_pos mem]
    exact CoefTail.cast_heldPreparation
      (CoefTail.mul_heldPreparation (CoefTail.const_heldPreparation c) (kept a))
  · simp only [scale, dif_neg mem]
    exact CoefTail.zero_heldPreparation

theorem posPart_heldPreparation {x : TailSeries C D i hi}
    (kept : x.HeldPreparation) : x.posPart.HeldPreparation := by
  intro a
  by_cases zero : a = 0
  · simp only [posPart, if_pos zero]
    exact CoefTail.zero_heldPreparation
  · simpa only [posPart, if_neg zero] using kept a

theorem euler_heldPreparation {x : TailSeries C D i hi}
    (kept : x.HeldPreparation) : x.euler.HeldPreparation := by
  intro a
  by_cases mem : a ∈ x.support \ {0}
  · simp only [euler, dif_pos mem]
    exact CoefTail.cast_heldPreparation
      (CoefTail.mul_heldPreparation (CoefTail.const_heldPreparation _) (kept a))
  · simp only [euler, dif_neg mem]
    exact CoefTail.zero_heldPreparation

theorem mul_heldPreparation {x y : TailSeries C D i hi} (control : x.ProductControl y)
    (first : x.HeldPreparation) (second : y.HeldPreparation) : (x.mul y control).HeldPreparation := by
  intro a
  simp only [mul]
  apply CoefTail.sum_heldPreparation
  intro z mem
  obtain ⟨pair, _, rfl⟩ := List.mem_map.mp mem
  exact CoefTail.cast_heldPreparation (CoefTail.mul_heldPreparation (first pair.1.1) (second pair.1.2))

theorem pow_heldPreparation {x : TailSeries C D i hi} (kept : x.HeldPreparation)
    (d : ℕ) (control : x.PowerControl d) : (x.pow d control).HeldPreparation := by
  induction d with
  | zero => exact constant_heldPreparation 1
  | succ d ih =>
    rw [pow_succ]
    exact mul_heldPreparation _ (ih control.1) kept

theorem locSum_heldPreparation (x : ℕ → TailSeries C D i hi)
    (each : ∀ d, (x d).HeldPreparation)
    (δ : ℝ) (positive : 0 < δ) (support : ∀ d, ∀ a ∈ (x d).support, d * δ ≤ a) :
    (locSum x δ positive support).HeldPreparation := by
  intro a
  simp only [locSum]
  apply CoefTail.sum_heldPreparation
  intro z mem
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
  exact each d a

theorem geom_heldPreparation {x : TailSeries C D i hi} (kept : x.HeldPreparation)
    (positive : x.Positive) (control : ∀ d, x.PowerControl d) : (x.geom positive control).HeldPreparation :=
  locSum_heldPreparation _ (fun d => pow_heldPreparation kept d (control d)) _ _ _

theorem exp_heldPreparation {x : TailSeries C D i hi} (kept : x.HeldPreparation)
    (positive : x.Positive) (control : ∀ d, x.PowerControl d) : (x.exp positive control).HeldPreparation :=
  locSum_heldPreparation _ (fun d => scale_heldPreparation _ (pow_heldPreparation kept d (control d))) _ _ _

#print axioms geom_heldPreparation
#print axioms exp_heldPreparation

end Hilbert16.OwningSymbols.TailSeries
