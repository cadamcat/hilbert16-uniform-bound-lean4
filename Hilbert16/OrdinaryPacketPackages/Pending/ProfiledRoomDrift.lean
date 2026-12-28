import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
/-! # Vertical drift of profiled ordinary tests -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Obtain `⟨D, hD⟩ := hσ` and take `C := max 0 D * M₀`. Fix `i sign j z` in the room
with `|z.im| ≤ 1`; write `x := z.re`. The real point `x` lies in the ordinary domain (`hreal`), so
the real reference at `x` is the value at `x` (`real_agreement`), which is
`profiledOrdinaryValue b (target i) (σ i x 0)` (`hvalue i x`). By `hvalue i z` and
`profiledOrdinaryValue` the drift vector is `(σ i z 0 - σ i x 0) • (target i - b)` coordinatewise,
so its sup norm is `‖σ i z 0 - σ i x 0‖ * ‖target i - b‖ ≤ max 0 D * |z.im| * M₀`
(`‖σ i z 0 - σ i x 0‖ ≤ ‖σ i z - σ i x‖` by `norm_le_pi_norm`, then `hD` and `htarget i`;
`pi_norm_le_iff_of_nonneg`).
source: 04-calculus.tex:49–52,717–729,743–784 (the scalar profile carries the whole offset).
constants: C = max 0 D · M₀. -/
/-- A family of profiled ordinary tests `b + σ_i(z) (target_i - b)` with bounded targets, whose real
parts of room points lie in the ordinary domains and whose scalar profiles have one vertical drift
bound on the rooms, each from the member's backstep cut, has a vertical drift constant on its
rooms.
Source: 04-calculus.tex:49–52,717–729,743–784. -/
theorem OrdinaryRoomDrift.of_profiled {R : PacketRequest m n k b} {ι : Type}
    (test : ι → PacketTest F n b R) (σ : ι → ℂ → ComplexSpace 1)
    (target : ι → Space n) (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (htarget : ∀ i, ‖target i - b‖ ≤ M₀)
    (hvalue : ∀ i z, (test i).ordinary.value z = profiledOrdinaryValue b (target i) (σ i z 0))
    (hreal : ∀ i sign (j : Fin m) z, z ∈ ((test i).geometry.room sign j).domain →
      (test i).workingAnchor - R.backstep ≤ z.re → (z.re : ℂ) ∈ (test i).ordinary.domain)
    (hσ : ∃ D : ℝ, ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test i).geometry.room sign j).domain →
      (test i).workingAnchor - R.backstep ≤ z.re → |z.im| ≤ 1 →
        ‖σ i z - σ i (z.re : ℂ)‖ ≤ D * |z.im|) :
    OrdinaryRoomDrift test := by
  obtain ⟨D, hD⟩ := hσ
  refine ⟨max 0 D * M₀, fun i sign j z hz hf him => ?_⟩
  -- At the real part, the real reference is the ordinary value (`real_agreement`), which is the
  -- profiled value at the real scalar `σ i x 0` (`hvalue`).
  have hreal_eq : (fun l => ((test i).ordinary.real_reference z.re l : ℂ)) =
      profiledOrdinaryValue b (target i) (σ i (z.re : ℂ) 0) :=
    ((test i).ordinary.real_agreement z.re (hreal i sign j z hz hf)).symm.trans (hvalue i (z.re : ℂ))
  -- The drift is the scalar difference times the affine displacement, coordinatewise.
  have hvec : profiledOrdinaryValue b (target i) (σ i z 0) -
      profiledOrdinaryValue b (target i) (σ i (z.re : ℂ) 0) =
      fun l => (σ i z 0 - σ i (z.re : ℂ) 0) * (((target i l - b l : ℝ)) : ℂ) := by
    funext l
    simp only [profiledOrdinaryValue, Pi.sub_apply]
    push_cast
    ring
  -- The scalar difference is at most `D |Im z|`, hence at most `max 0 D |Im z|`.
  have hθ : ‖σ i z 0 - σ i (z.re : ℂ) 0‖ ≤ max 0 D * |z.im| := by
    have h1 := norm_le_pi_norm (σ i z - σ i (z.re : ℂ)) 0
    rw [Pi.sub_apply] at h1
    exact h1.trans ((hD i sign j z hz hf him).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 D) (abs_nonneg _)))
  -- Each coordinate of the target displacement is at most `M₀`.
  have hT : ∀ l : Fin n, |target i l - b l| ≤ M₀ := by
    intro l
    have h1 := norm_le_pi_norm (target i - b) l
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    exact h1.trans (htarget i)
  have hbound : ∀ l : Fin n,
      ‖(σ i z 0 - σ i (z.re : ℂ) 0) * (((target i l - b l : ℝ)) : ℂ)‖ ≤
        max 0 D * M₀ * |z.im| := by
    intro l
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖σ i z 0 - σ i (z.re : ℂ) 0‖ * |target i l - b l|
        ≤ (max 0 D * |z.im|) * M₀ :=
          mul_le_mul hθ (hT l) (abs_nonneg _) (mul_nonneg (le_max_left 0 D) (abs_nonneg _))
      _ = max 0 D * M₀ * |z.im| := by ring
  have hr : 0 ≤ max 0 D * M₀ * |z.im| :=
    mul_nonneg (mul_nonneg (le_max_left 0 D) hM₀) (abs_nonneg _)
  rw [hreal_eq, hvalue i z, hvec]
  exact (pi_norm_le_iff_of_nonneg hr).2 hbound

end Hilbert16.OrdinaryPacketPackages
