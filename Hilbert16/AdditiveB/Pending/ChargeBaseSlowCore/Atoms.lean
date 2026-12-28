import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.FringeTerm
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-!
# Atoms of slow expansions

An atom is a term of a slow expansion (`SlowChargeTerm`) together with the actual quantities it represents: an actual outer quantity
`g R q Q w v` with an inner-slot variable `v`, approximated by the truncated outer series of the term uniformly for `v` in the slot
polydisc, and actual inner quantities `h_i R q Q w` linked to the inner factors of the term. Its actual value is the prefactor times
`g` at `v = h`. A quantity approximated by a finite sum of atom values has a slow expansion (`expansion_of_atoms`).
Source: `06-additive.tex:1162–1196`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink chargeArguments chargeFringeTerm
  chargePrefactor)
open scoped BigOperators

/-- The link of a slow expansion to an actual quantity `f R q Q w`. -/
def SlowExpansionLink {a : ℕ} (d : ℕ) {r θ₀ α₀ : ℝ} (s₀ : ℝ) {room : Set (ComplexSpace a)} {upper : Bool}
    (E : SlowChargeExpansion d r θ₀ α₀ room upper) (f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ) : Prop :=
  ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖f R q Q w - chargeFringeTerm d E.prefactors E.fringe J R q Q w‖ ≤ constant * Real.exp (-(decay * ‖Q‖))

/-- An atom: a term with its actual outer quantity (with slot variable) and actual inner quantities. -/
structure SlowChargeAtom {a : ℕ} (d : ℕ) (r θ₀ s₀ α₀ : ℝ) (room : Set (ComplexSpace a)) (upper : Bool) where
  term : SlowChargeTerm d r θ₀ α₀ room upper
  outerActual : ℝ → ℂ → ℂ → ComplexSpace a → ComplexSpace term.slots → ℂ
  innerActual : Fin term.slots → ℝ → ℂ → ℂ → ComplexSpace a → ℂ
  outer_link : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
      ∀ v ∈ Metric.ball term.outer.center term.outer.radius,
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖outerActual R q Q w v - ∑ j ∈ Finset.range J, term.outer.outer j q (chargeArguments d q Q) w v * Q⁻¹ ^ j‖ ≤
          constant * Real.exp (-(decay * ‖Q‖))
  inner_link : ∀ i, SlowChargeInnerLink s₀ (term.inner i) (innerActual i)

/-- The actual value of an atom. -/
def SlowChargeAtom.value {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (A : SlowChargeAtom d r θ₀ s₀ α₀ room upper) (R : ℝ) (q Q : ℂ) (w : ComplexSpace a) : ℂ :=
  chargePrefactor d A.term.prefactor q Q * A.outerActual R q Q w (fun i => A.innerActual i R q Q w)

end Hilbert16.AdditiveB
