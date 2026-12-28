import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
/-!
# Independent-jet congruence (helper)

Routine analytic congruence for the finite-operation induction.
-/

noncomputable section

namespace Hilbert16.PacketDesign

open Hilbert16.Blueprint
open Filter
open scoped Topology

/-
Proof sketch:
- Induction on `word`; base `[]` is the eventuallyEq at `x`.
- Step lifts `h` to `independentJet rest f =ᶠ[𝓝 x] independentJet rest g`
  by applying the induction hypothesis at each nearby point.
- Conclude by `fderiv` congruence for eventually equal functions.
- Only Mathlib filter/derivative rewrites.
-/

private theorem independentJet_eventuallyEq_of_eventuallyEq {n : ℕ}
    (word : List (Fin n)) {f g : Space n → ℝ} {x : Space n}
    (h : f =ᶠ[𝓝 x] g) :
    independentJet word f =ᶠ[𝓝 x] independentJet word g := by
  induction word generalizing f g x with
  | nil =>
    exact h
  | cons j rest ih =>
    have hrest : independentJet rest f =ᶠ[𝓝 x] independentJet rest g := ih h
    have hderiv := hrest.fderiv (𝕜 := ℝ)
    exact hderiv.mono fun y hy => by
      dsimp only [independentJet]
      rw [hy]

/-- Independent jets agree at a point where the functions agree nearby. -/
theorem independentJet_congr_of_eventuallyEq {n : ℕ}
    (word : List (Fin n)) (f g : Space n → ℝ) (x : Space n)
    (h : f =ᶠ[𝓝 x] g) :
    independentJet word f x = independentJet word g x :=
  (independentJet_eventuallyEq_of_eventuallyEq word h).self_of_nhds

#print axioms independentJet_congr_of_eventuallyEq

end Hilbert16.PacketDesign
