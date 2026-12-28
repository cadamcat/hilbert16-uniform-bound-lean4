import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained
/-! # Coupled angular rooms at common contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint
variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

private def enlargeBuffer (G : AngularGeometry P) (N : ℕ) (larger : G.bufferPower ≤ N) :
    AngularGeometry P :=
  { G with
    bufferPower := N
    side_width_lower := by
      intro sign j u past
      have base : 1 ≤ 1 + P.referenceLog j u := by linarith [G.reference_positive sign j j u past]
      have rate := G.rates_positive sign j u past
      exact (div_le_div_of_nonneg_left zero_le_one
        (mul_pos (mul_pos G.constant_positive rate) (pow_pos (by linarith) _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base larger)
          (mul_pos G.constant_positive rate).le)).trans (G.side_width_lower sign j u past)
    retained_buffer := by
      intro sign j i z order inside
      have base : 1 ≤ 1 + P.referenceLog i z.re := by linarith [G.reference_positive sign j i z.re inside.1]
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith) _)
        (pow_le_pow_right₀ base larger)).trans (G.retained_buffer sign j i z order inside) }

end Hilbert16.CleanRoom
