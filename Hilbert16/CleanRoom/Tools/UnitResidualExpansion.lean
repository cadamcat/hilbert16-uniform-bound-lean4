import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.FlagSequences.ScalarElimination
/-! # Unit coefficients in the single-residual scalar expansion

Absorb the magnitude of the residual multiplier into the new
residual. Its remaining coefficient is a sign, while the old scale
values and their separation order are unchanged.
Source: `02-flags.tex:94–105,159–188`, `05-elimination.tex:103–117,138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Filter Set Real Hilbert16.Blueprint
open scoped Topology

variable {m : ℕ} {scale : ℕ → Space m} {f : ℕ → ℝ}

/-- Normalize the arbitrary nonzero residual multiplier without
changing the selected old coordinates or the exact scalar formula. -/
def ScalarExpansion.normalized (E : ScalarExpansion scale f) : ScalarExpansion scale f where
  coefficient := E.coefficient
  subsequence := E.subsequence
  strictMono := E.strictMono
  residual q := |E.multiplier| * E.residual q
  multiplier := E.multiplier / |E.multiplier|
  multiplier_ne_zero := div_ne_zero E.multiplier_ne_zero (abs_ne_zero.mpr E.multiplier_ne_zero)
  exact_value q := by
    rw [E.exact_value q]
    congr 1
    field_simp [abs_ne_zero.mpr E.multiplier_ne_zero]
  residual_kind := by
    have pos := abs_pos.mpr E.multiplier_ne_zero
    rcases E.residual_kind with ⟨L,conv⟩ | ⟨positive,large,c,cle,before,after⟩
    · exact Or.inl ⟨|E.multiplier| * L,conv.const_mul _⟩
    · refine Or.inr ⟨fun q => mul_pos pos (positive q),large.const_mul_atTop pos,c,cle,?_,?_⟩
      · intro i hi
        have h := (before i hi).const_mul |E.multiplier|
        rw [mul_zero] at h
        exact h.congr fun q => (mul_div_assoc _ _ _).symm
      · intro i hi
        have bound := (after i hi).div_const |E.multiplier|
        rw [zero_div] at bound
        apply bound.congr
        intro q
        field_simp [abs_ne_zero.mpr E.multiplier_ne_zero,ne_of_gt (positive q)]

/-- The selected residual has a unit modulus coefficient. -/
theorem ScalarExpansion.normalized_multiplier (E : ScalarExpansion scale f) :
    |E.normalized.multiplier| = 1 := by
  change abs (E.multiplier / abs E.multiplier) = 1
  rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr E.multiplier_ne_zero)]

/-- Choose the scalar expansion with its normalized multiplier,
while preserving the precise subsequence and hierarchy receipt. -/
theorem scalar_elimination_unit (scale : ℕ → Space m) (f : ℕ → ℝ)
    (positive : ∀ q i, 0 < scale q i)
    (diverges : ∀ i, Tendsto (fun q => scale q i) atTop atTop)
    (hierarchy : ∀ i j, i < j → Tendsto (fun q => scale q j / scale q i) atTop (𝓝 0)) :
    ∃ E : ScalarExpansion scale f, |E.multiplier| = 1 := by
  obtain ⟨E⟩ := scalar_elimination scale f positive diverges hierarchy
  exact ⟨E.normalized,E.normalized_multiplier⟩

#print axioms ScalarExpansion.normalized
#print axioms scalar_elimination_unit

end Hilbert16.FlagSequences
