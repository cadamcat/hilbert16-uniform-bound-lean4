import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
/-! # Room growth of exponential probe families -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. From `hval` (an identity of functions on all of `ℂ`), `deriv (test i).ordinary.value z`
is `fun j => -(δ i) * (c i j) * exp (-(δ i) * (z - τ i))` (`HasDerivAt.const_mul`, `Complex.hasDerivAt_exp`,
`hasDerivAt_pi`). On a room, `z ∈ (test i).ordinary.domain` (`(test i).full_ordinary_range`), so
`‖exp (-(δ i) * (z - τ i))‖ = exp (-(δ i) * (z.re - τ i)) ≤ exp L₀` (`hexp`, `Complex.norm_exp`). Each
coordinate of the derivative is then at most `D₀ * M₀ * exp L₀` (`hδ`, `hδD`, `hc`), so the sup norm is too, and
`OrdinaryRoomGrowth.of_deriv_bound test threshold p hp (D₀ * M₀ * Real.exp L₀)` concludes.
source: 04-calculus.tex:46–62 (raw growth with common constants on each member's forward domain); the
probe interpolants of the chart path supply, 03-separation.tex:1131–1166.
constants: D = D₀ M₀ e^{L₀}. -/
/-- A family of tests whose ordinary values are exponential probes about the germ,
`b + c_i · exp (-δ_i (z - τ_i))`, with rates `0 ≤ δ_i ≤ D₀`, displacements `|c_i j| ≤ M₀`, exponents
`-δ_i (Re z - τ_i) ≤ L₀` on the ordinary domains, and buffer exponents at most `p`, has the room growth
of its ordinary derivatives past any threshold: the derivative is bounded by `D₀ M₀ e^{L₀}`.
Source: 04-calculus.tex:46–62; 03-separation.tex:1131–1166. -/
theorem OrdinaryRoomGrowth.of_exp_ordinary {R : PacketRequest m n k b} {ι : Type}
    (test : ι → PacketTest F n b R) (threshold : RateThreshold m) (p : ℕ)
    (hp : ∀ i, (test i).geometry.bufferPower ≤ p) (δ τ : ι → ℝ) (c : ι → Space n) (D₀ M₀ L₀ : ℝ)
    (hδ : ∀ i, 0 ≤ δ i) (hδD : ∀ i, δ i ≤ D₀) (hc : ∀ i j, |c i j| ≤ M₀)
    (hexp : ∀ i z, z ∈ (test i).ordinary.domain → -(δ i) * (z.re - τ i) ≤ L₀)
    (hval : ∀ i (z : ℂ), (test i).ordinary.value z =
      fun j => (b j : ℂ) + (c i j : ℂ) * Complex.exp (-(δ i : ℂ) * (z - (τ i : ℂ)))) :
    OrdinaryRoomGrowth test threshold := by
  have hderiv : ∀ (i : ι) (z : ℂ), deriv (test i).ordinary.value z =
      fun j => (c i j : ℂ) * (Complex.exp (-(δ i : ℂ) * (z - (τ i : ℂ))) * (-(δ i : ℂ))) := by
    intro i z
    have hfun : (test i).ordinary.value = fun w : ℂ =>
        fun j => (b j : ℂ) + (c i j : ℂ) * Complex.exp (-(δ i : ℂ) * (w - (τ i : ℂ))) :=
      funext (hval i)
    rw [hfun]
    refine HasDerivAt.deriv (hasDerivAt_pi.2 fun j => ?_)
    have h1 : HasDerivAt (fun w : ℂ => -(δ i : ℂ) * (w - (τ i : ℂ))) (-(δ i : ℂ)) z := by
      have h := ((hasDerivAt_id' z).sub_const (τ i : ℂ)).const_mul (-(δ i : ℂ))
      rw [mul_one] at h
      exact h
    exact (h1.cexp.const_mul (c i j : ℂ)).const_add (b j : ℂ)
  have hbound : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test i).geometry.room sign j).domain →
      (test i).workingAnchor - R.backstep ≤ z.re → threshold.Ready (test i).path z.re →
        ‖deriv (test i).ordinary.value z‖ ≤ max 0 (D₀ * M₀ * Real.exp L₀) := by
    intro i sign j z hz hf _
    have hdom : z ∈ (test i).ordinary.domain := ((test i).full_ordinary_range sign j z hz hf).1
    have hnorm_e : ‖Complex.exp (-(δ i : ℂ) * (z - (τ i : ℂ)))‖ ≤ Real.exp L₀ := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have hre : (-(δ i : ℂ) * (z - (τ i : ℂ))).re = -(δ i) * (z.re - τ i) := by simp
      rw [hre]
      exact hexp i z hdom
    have hδ0 : 0 ≤ δ i := hδ i
    have hδD' : δ i ≤ D₀ := hδD i
    rw [hderiv i z]
    refine (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2 fun l => ?_
    have hM0 : 0 ≤ M₀ := (abs_nonneg (c i l)).trans (hc i l)
    have h1 : ‖Complex.exp (-(δ i : ℂ) * (z - (τ i : ℂ)))‖ * δ i ≤ Real.exp L₀ * D₀ :=
      mul_le_mul hnorm_e hδD' hδ0 (Real.exp_pos L₀).le
    have h2 : |c i l| * (‖Complex.exp (-(δ i : ℂ) * (z - (τ i : ℂ)))‖ * δ i) ≤
        M₀ * (Real.exp L₀ * D₀) :=
      mul_le_mul (hc i l) h1 (mul_nonneg (norm_nonneg _) hδ0) hM0
    have hnorm : ‖(c i l : ℂ) * (Complex.exp (-(δ i : ℂ) * (z - (τ i : ℂ))) * (-(δ i : ℂ)))‖ =
        |c i l| * (‖Complex.exp (-(δ i : ℂ) * (z - (τ i : ℂ)))‖ * δ i) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hδ0]
    rw [hnorm]
    calc |c i l| * (‖Complex.exp (-(δ i : ℂ) * (z - (τ i : ℂ)))‖ * δ i)
        ≤ M₀ * (Real.exp L₀ * D₀) := h2
      _ = D₀ * M₀ * Real.exp L₀ := by ring
      _ ≤ max 0 (D₀ * M₀ * Real.exp L₀) := le_max_right _ _
  exact OrdinaryRoomGrowth.of_deriv_bound test threshold p hp (max 0 (D₀ * M₀ * Real.exp L₀)) hbound

end Hilbert16.Blueprint
