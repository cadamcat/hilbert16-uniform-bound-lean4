import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
/-! # Differentiated Taylor control of ordinary inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m n N N' : ℕ} {b : Space n} {ι κ : Type}

/-- Common positive-order real jets and differentiated vertical Taylor
remainders on the forward angular rooms of a finite request. The first
comparison is required also at a request of value Taylor order zero.
Source: `02-flags.tex:338–364`, `04-calculus.tex:46–57,110–127,746–784`. -/
def OrdinaryDerivativeTaylor (ordinary : ι → OrdinaryTest n b N)
    (rooms : ι → Bool → Fin m → Set ℂ) (M : ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i sign band j (u v : ℝ),
    (u : ℂ) + Complex.I * v ∈ rooms i sign band →
    (∀ p : ℕ, 1 ≤ p → p ≤ max 1 M →
      ‖realJet p (fun x => ((ordinary i).real_reference x j : ℂ)) u‖ ≤ K) ∧
    ∀ q p : ℕ, q ≤ max 1 M → 1 ≤ p → p ≤ q →
      ‖realJet p (fun y => (ordinary i).value ((u : ℂ) + Complex.I * y) j) v -
        realJet p (realTaylor q (fun x => ((ordinary i).real_reference x j : ℂ)) u) v‖ ≤
          K * |v| ^ (q + 1 - p)

/-- Selecting actual tests or smaller rooms retains the same comparison
constants at any lower finite order. -/
theorem OrdinaryDerivativeTaylor.restrict {ordinary : ι → OrdinaryTest n b N}
    {ordinary' : κ → OrdinaryTest n b N'} {room : ι → Bool → Fin m → Set ℂ}
    {room' : κ → Bool → Fin m → Set ℂ} {M M' : ℕ}
    (H : OrdinaryDerivativeTaylor ordinary room M) (index : κ → ι)
    (value : ∀ i, (ordinary' i).value = (ordinary (index i)).value)
    (reference : ∀ i, (ordinary' i).real_reference = (ordinary (index i)).real_reference)
    (rooms : ∀ i sign j, room' i sign j ⊆ room (index i) sign j) (order : M' ≤ M) :
    OrdinaryDerivativeTaylor ordinary' room' M' := by
  obtain ⟨K, positive, bound⟩ := H
  refine ⟨K, positive, ?_⟩
  intro i sign band j u v inside
  obtain ⟨jets, comparison⟩ := bound (index i) sign band j u v (rooms i sign band inside)
  have cap : max 1 M' ≤ max 1 M := max_le_max le_rfl order
  refine ⟨fun p pos hp => ?_, fun q p hq pos hp => ?_⟩
  · simpa only [reference i] using jets p pos (hp.trans cap)
  · simpa only [value i, reference i] using comparison q p (hq.trans cap) pos hp

#print axioms OrdinaryDerivativeTaylor.restrict

end Hilbert16.Blueprint
