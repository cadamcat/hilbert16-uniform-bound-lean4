import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.PromotionPadding
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.PromotionShape
/-! # The prescribed coefficients of a replayed promotion

The log remainder of the new width is the affine remainder
on the selected lower positions times the computed correction.
The exponent, the sign and the residual are thus determined.
Source: `05-elimination.tex:103–115,138–155,254–269,295–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Promotion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k l l' M K d a : ℕ}

theorem recovered (p : Promotion l m k) (v : Width d (l' + 1) M K)
    (g : PacketFormula d (l' + 1) M K) (σ : Fin (l + 1) ↪ Fin (l' + 1))
    (hk : k = K) (size : l' = l + a) (pos : ∀ i, (σ i).val = a + i.val)
    (unit : v.unit = .mul (.logUnit p.constant (PacketFormula.pad σ p.remainder)) g) :
    ∃ q : Promotion l' M K, p.retains q (Fin.cast hk) ∧ q.exponent = v.exponent ∧
      q.sign = p.sign ∧ v = q.width.corrected (some g) := by
  have ord (i) : (σ i).val = (l' - l) + i.val := by rw [pos]; omega
  let q := p.padded v.exponent v.strict σ ord hk
  refine ⟨q, p.retains_padded _ _ _ _ _, rfl, rfl, ?_⟩
  change v = (⟨v.exponent, v.strict,
    .mul (.logUnit p.constant (PacketFormula.pad σ p.remainder)) g⟩ : Width d (l' + 1) M K)
  rw [← unit]

#print axioms recovered

end Hilbert16.CleanRoom.Promotion
