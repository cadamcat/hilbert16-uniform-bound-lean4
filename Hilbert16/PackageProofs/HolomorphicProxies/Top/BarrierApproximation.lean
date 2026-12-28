import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
/-!
# Absolute approximation of the full corrected barrier

The unchanged later-scale sum cancels. The same absolute scale-error
modulus therefore controls the whole corrected side-defining barrier.
Source: 03-separation.tex:321–433.
-/

noncomputable section
namespace Hilbert16.PackageProofs.HolomorphicProxies
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The actual current-scale error is precisely the norm of the bias. -/
theorem norm_bias_le_of_current_scale_error (T : PacketTest F n b R) (p : Fin m)
    (bias : ℂ → ℂ) (z : ℂ) {δ : ℝ}
    (herror : ‖firstBandBiasedScale T p bias p z - firstBandScale T p p z‖ ≤ δ) :
    ‖bias z‖ ≤ δ := by
  simpa only [firstBandBiasedScale, ite_true, sub_sub_cancel_left, norm_neg] using herror

/-- The same absolute current-scale error bounds the full barrier error
on each original room, independently of its later-scale weight. -/
theorem norm_firstBandBiasedBarrier_sub_raw_le (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) {sign : Bool} {bias : ℂ → ℂ} {z : ℂ} {δ W K : ℝ}
    (hz : z ∈ (T.geometry.room sign p).domain)
    (hfloor : 17 ≤ (firstBandLog T p p z).re) (hbias : ‖bias z‖ ≤ 1)
    (herror : ‖firstBandBiasedScale T p bias p z - firstBandScale T p p z‖ ≤ δ)
    (hK : 2 ≤ K) (hKupper : K ≤ 4) :
    ‖firstBandBiasedBarrier T p bias W K z -
      (T.geometry.determination sign p).barrier p W K z‖ ≤ 2 * δ := by
  rw [← firstBandBarrier_eq_on_room E hp sign W K hz, firstBandBiasedBarrier_sub]
  exact (norm_scalePowerBarrier_subtractive_sub_le hfloor hK hKupper hbias).trans
    (mul_le_mul_of_nonneg_left (norm_bias_le_of_current_scale_error T p bias z herror)
      (by norm_num))

end Hilbert16.PackageProofs.HolomorphicProxies
