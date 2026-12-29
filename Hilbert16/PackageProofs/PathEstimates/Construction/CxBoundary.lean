import Hilbert16.PackageProofs.PathEstimates.Construction.CxTower
import Hilbert16.PackageProofs.PathEstimates.Construction.CapVerticalBounds
/-!
# Vertical control at free nodes followed by a dependent node

On the band segments the block-boundary rule reads
`log_i = (exp^[ℓ] (2 log_t))^2 + x e^(z - anchor)`. The segments are short
against the tower `T = exp^[ℓ] (2 f_t)`, so every level stays within distance
one of its real value and the jets of the tower are controlled by those of
the real tower. Source: 02-flags.tex:449–465,521–530.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}

theorem cexp_sq_iterate {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℂ) :
    (Complex.exp^[ℓ - 1]) (Complex.exp a ^ 2) = (Complex.exp^[ℓ]) (2 * a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hℓ
  rw [show 0 + n + 1 - 1 = n by omega, show 0 + n + 1 = n + 1 by omega,
    Function.iterate_succ_apply, ← Complex.exp_nat_mul]
  norm_num

theorem cexp_iterate_pred {ℓ : ℕ} (hℓ : 0 < ℓ) (z : ℂ) :
    (Complex.exp^[ℓ]) z = Complex.exp ((Complex.exp^[ℓ - 1]) z) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hℓ
  rw [show 0 + n + 1 - 1 = n by omega, show 0 + n + 1 = n + 1 by omega,
    Function.iterate_succ_apply']

theorem rexp_iterate_pred {ℓ : ℕ} (hℓ : 0 < ℓ) (x : ℝ) :
    (Real.exp^[ℓ]) x = Real.exp ((Real.exp^[ℓ - 1]) x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hℓ
  rw [show 0 + n + 1 - 1 = n by omega, show 0 + n + 1 = n + 1 by omega,
    Function.iterate_succ_apply']

end Hilbert16.PackageProofs.PathEstimates
