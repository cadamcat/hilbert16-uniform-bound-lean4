import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
noncomputable section
namespace Hilbert16.Blueprint

/-- Use geometry.collar_width_lower at the given point. The family bound
makes its geometry constant at most A.commonBound; multiply by the positive
rate squared and use monotonicity of division. epsilon_fixed identifies
the common numerator. Source: 02-flags.tex:581–597. -/
theorem controlled_good_collar_margin
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (epsilon : Fin m → ℝ)
    (fixed : ∀ i j, (A.test i).geometry.epsilon j = epsilon j)
    (i : ι) (sign : Bool) (j : Fin m) (u : ℝ)
    (after_start : ((A.test i).geometry.room sign j).start < u) :
    epsilon j / (A.commonBound * ((A.test i).path.rate j u) ^ 2) ≤
      ((A.test i).geometry.room sign j).collarWidth u := by
  have hrate := (A.test i).geometry.rates_positive sign j u after_start
  have hdenOld : 0 < (A.test i).geometry.constant * ((A.test i).path.rate j u) ^ 2 :=
    mul_pos (A.test i).geometry.constant_positive (sq_pos_of_pos hrate)
  have hden : (A.test i).geometry.constant * ((A.test i).path.rate j u) ^ 2 ≤
      A.commonBound * ((A.test i).path.rate j u) ^ 2 :=
    mul_le_mul_of_nonneg_right (A.geometry_bound i) (sq_nonneg _)
  rw [← fixed i j]
  exact (div_le_div_of_nonneg_left
      ((A.test i).geometry.epsilon_positive j).le hdenOld hden).trans
    ((A.test i).geometry.collar_width_lower sign j u after_start)

end Hilbert16.Blueprint
