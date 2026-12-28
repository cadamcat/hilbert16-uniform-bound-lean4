import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomInner
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomOuter
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Atoms
import Hilbert16.Blueprint.Controls
/-!
# Atomic quantities

A quantity is atomic if, on the wide clock room and up to `e^{-c ‖Q‖}`, it is a finite sum of atom values. Atomic quantities are what
`expansion_of_atoms` turns into slow expansions. Source: `06-additive.tex:1162–1196`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink SlowChargeOuter SlowChargeOuterLink
  chargeArguments chargePrefactor)
open scoped BigOperators

/-- A quantity that is, up to `e^{-c ‖Q‖}` on the wide clock room, a finite sum of atom values. -/
def IsAtomic {a : ℕ} (d : ℕ) (r θ₀ s₀ α₀ : ℝ) (room : Set (ComplexSpace a)) (upper : Bool)
    (f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ) : Prop :=
  ∃ (count : ℕ) (At : Fin count → SlowChargeAtom d r θ₀ s₀ α₀ room upper),
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ‖f R q Q w - ∑ k : Fin count, (At k).value R q Q w‖ ≤ constant * Real.exp (-(decay * ‖Q‖))

/-- One atom is atomic. -/
theorem isAtomic_of_atom {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (A : SlowChargeAtom d r θ₀ s₀ α₀ room upper) {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hf : ∀ R q Q w, A.value R q Q w = f R q Q w) :
    IsAtomic d r θ₀ s₀ α₀ room upper f := by
  refine ⟨1, fun _ => A, 0, 1, 1, one_pos, one_pos, ?_⟩
  intro q Q _ _ w _ R _ _ _
  simp only [Fin.sum_univ_one, hf, sub_self, norm_zero]
  positivity

/-- An inner factor linked to `f` makes `f` atomic. -/
theorem isAtomic_ofInner {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : 0 < r) (I : SlowChargeInner d r θ₀ α₀ room upper) {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hf : SlowChargeInnerLink s₀ I f) : IsAtomic d r θ₀ s₀ α₀ room upper f := by
  obtain ⟨A, hA⟩ := SlowChargeAtom.exists_ofInner hr I hf
  exact isAtomic_of_atom A hA

/-- A prefactor times a quantity linked to an outer series is atomic. -/
theorem isAtomic_ofOuter {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (π : ℤ × ℤ × ℕ × ℕ) (O : SlowChargeOuter r θ₀ α₀ room upper) {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hf : SlowChargeOuterLink d s₀ O f) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => chargePrefactor d π q Q * f R q Q w) := by
  obtain ⟨A, hA⟩ := SlowChargeAtom.exists_ofOuter π O hf
  exact isAtomic_of_atom A hA

end Hilbert16.AdditiveB
