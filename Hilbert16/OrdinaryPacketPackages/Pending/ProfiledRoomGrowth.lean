import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
/-! # Room growth of profiled ordinary tests -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A fixed affine scalar map retains its exact complex derivative.
Source: 04-calculus.tex:725–729,751–784. -/
theorem profiled_hasDerivAt_affine (a c : ℂ) {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' z) :
    HasDerivAt (fun w => a + f w * c) (f' * c) z := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  simp only [smul_eq_mul] at hf ⊢
  refine (hf.const_smul_left c).congr_left fun w => ?_
  dsimp only [Pi.smul_apply]
  simp only [smul_eq_mul]
  ring

private theorem target_coord_norm_le {n : ℕ} (target_i b : Space n) (M₀ : ℝ)
    (htarget : ‖target_i - b‖ ≤ M₀) (j : Fin n) :
    ‖(target_i j : ℂ) - (b j : ℂ)‖ ≤ M₀ := by
  rw [← Complex.ofReal_sub (target_i j) (b j), Complex.norm_real (target_i j - b j),
    ← Pi.sub_apply target_i b j]
  exact (norm_le_pi_norm (target_i - b) j).trans htarget

/- Proof sketch. At a room point `z` the profile `σ i` is differentiable (`hdiff`), so the
derivative of `fun w => profiledOrdinaryValue b (target i) (σ i w 0)` at `z` is
`fun j => deriv (σ i) z 0 * ((target i j : ℂ) - b j)` (`hasDerivAt_pi`, `HasDerivAt.mul_const`,
the coordinate `0` of `deriv (σ i) z` by `hasDerivAt_pi` for `σ i`). Its norm is at most
`‖deriv (σ i) z‖ * M₀` (`norm_le_pi_norm`, `htarget`, `Complex.norm_real`). Rewrite the value by
`hvalue` (`funext`); with `⟨D, hD⟩ := hσ` the derivative is at most `M₀ * D` on every room point, and
`OrdinaryRoomGrowth.of_deriv_bound test threshold p hp (M₀ * D)` concludes.
source: 04-calculus.tex:46–62,717–729 (a profiled test is the germ plus the profile times the
target displacement).
constants: the derivative bound `M₀ * D`. -/
/-- Profiled tests whose target displacements and profile derivatives are bounded by one constant each
have room growth. Source: 04-calculus.tex:46–62,717–729. -/
theorem OrdinaryRoomGrowth.of_profiled {R : PacketRequest m n k b} {ι : Type}
    (test : ι → PacketTest F n b R) (threshold : RateThreshold m) (p : ℕ)
    (hp : ∀ i, (test i).geometry.bufferPower ≤ p) (σ : ι → ℂ → ComplexSpace 1)
    (target : ι → Space n) (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (htarget : ∀ i, ‖target i - b‖ ≤ M₀)
    (hvalue : ∀ i z, (test i).ordinary.value z = profiledOrdinaryValue b (target i) (σ i z 0))
    (hdiff : ∀ i sign (j : Fin m) z, z ∈ ((test i).geometry.room sign j).domain →
      DifferentiableAt ℂ (σ i) z)
    (hσ : ∃ D : ℝ, ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test i).geometry.room sign j).domain → ‖deriv (σ i) z‖ ≤ D) :
    OrdinaryRoomGrowth test threshold := by
  obtain ⟨D, hD⟩ := hσ
  let D' := max 0 D
  have hD'nonneg : 0 ≤ D' := le_max_left 0 D
  have hnonneg : 0 ≤ M₀ * D' := mul_nonneg hM₀ hD'nonneg
  refine OrdinaryRoomGrowth.of_deriv_bound test threshold p hp (M₀ * D') (fun i sign j z hz _ _ => ?_)
  have hval_eq : (test i).ordinary.value = fun w => profiledOrdinaryValue b (target i) (σ i w 0) :=
    funext (hvalue i)
  rw [hval_eq]
  have hσdiff : DifferentiableAt ℂ (σ i) z := hdiff i sign j z hz
  have h0 : HasDerivAt (fun w => σ i w 0) (deriv (σ i) z 0) z :=
    hasDerivAt_pi.mp hσdiff.hasDerivAt (0 : Fin 1)
  have hcoord (j_coord : Fin n) :
      HasDerivAt (fun w => profiledOrdinaryValue b (target i) (σ i w 0) j_coord)
        (deriv (σ i) z 0 * ((target i j_coord : ℂ) - (b j_coord : ℂ))) z :=
    profiled_hasDerivAt_affine (b j_coord) ((target i j_coord : ℂ) - (b j_coord : ℂ)) h0
  have hderiv :
      HasDerivAt (fun w => profiledOrdinaryValue b (target i) (σ i w 0))
        (fun j_coord => deriv (σ i) z 0 * ((target i j_coord : ℂ) - (b j_coord : ℂ))) z :=
    hasDerivAt_pi.mpr hcoord
  rw [hderiv.deriv]
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro j_coord
  rw [norm_mul, mul_comm M₀ D']
  have hσ_le : ‖deriv (σ i) z (0 : Fin 1)‖ ≤ D' :=
    (norm_le_pi_norm (deriv (σ i) z) (0 : Fin 1)).trans ((hD i sign j z hz).trans (le_max_right 0 D))
  have ht_le : ‖(target i j_coord : ℂ) - (b j_coord : ℂ)‖ ≤ M₀ :=
    target_coord_norm_le (target i) b M₀ (htarget i) j_coord
  exact mul_le_mul hσ_le ht_le (norm_nonneg _) hD'nonneg

end Hilbert16.OrdinaryPacketPackages
