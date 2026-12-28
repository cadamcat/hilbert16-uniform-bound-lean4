import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The integrating factor of the lateral transport operator -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `G.derivative` gives `HasDerivAt (G.logarithm upper q R) w⁻¹ w` on the domain,
so `Φ w = Δ (w + γ L w) + κ L w` has derivative `Δ (1 + γ / w) + κ / w` (`HasDerivAt.add`,
`.const_mul`, `div_eq_mul_inv`). Then `exp ∘ Φ` has derivative `exp (Φ w) * Φ' w`
(`HasDerivAt.cexp`), and the product rule with `ht` gives
`exp (Φ w) * Φ' w * t w + exp (Φ w) * (f w - Φ' w * t w) = exp (Φ w) * f w` (`ring`). -/
open Filter Asymptotics
open scoped Topology

private theorem complexExp_hasDerivAt (x : ℂ) :
    HasDerivAt Complex.exp (Complex.exp x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hn : (1 : ℕ) < 2 := by norm_num
  refine (IsBigO.of_bound ‖Complex.exp x‖ ?_).trans_isLittleO (isLittleO_pow_id hn)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one]
  simp only [Metric.mem_ball, dist_zero_right, norm_pow]
  intro z hz
  exact Complex.exp_bound_sq x z hz.le

private theorem hasDerivAt_comp {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f (g y)) (f' * g') x := by
  have hcomp := HasFDerivAt.comp x hf.hasFDerivAt hg.hasFDerivAt
  have hderiv := hcomp.hasDerivAt
  have hval : (ContinuousLinearMap.toSpanSingleton ℂ f' ∘L
      ContinuousLinearMap.toSpanSingleton ℂ g') 1 = f' * g' := by
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  exact hderiv.congr_deriv hval

private theorem hasDerivAt_cexp {f : ℂ → ℂ} {f' x : ℂ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => Complex.exp (f y)) (Complex.exp (f x) * f') x :=
  hasDerivAt_comp (complexExp_hasDerivAt (f x)) hf

private theorem hasDerivAt_add {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := by
  have h : HasFDerivAt (fun y => f y + g y)
      (ContinuousLinearMap.toSpanSingleton ℂ f' + ContinuousLinearMap.toSpanSingleton ℂ g') x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  have heq : ContinuousLinearMap.toSpanSingleton ℂ (f' + g') =
      ContinuousLinearMap.toSpanSingleton ℂ f' + ContinuousLinearMap.toSpanSingleton ℂ g' := by
    ext
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [← heq] at h
  simpa [ContinuousLinearMap.toSpanSingleton_apply] using h.hasDerivAt

private theorem hasDerivAt_mul {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (f x * g' + f' * g x) x := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hbil : HasFDerivAt (fun y => B (f y) (g y))
      (B.precompR ℂ (f x) (ContinuousLinearMap.toSpanSingleton ℂ g') +
        B.precompL ℂ (ContinuousLinearMap.toSpanSingleton ℂ f') (g x)) x :=
    ContinuousLinearMap.hasFDerivAt_of_bilinear B hf.hasFDerivAt hg.hasFDerivAt
  have hderiv := hbil.hasDerivAt
  have hfun : (fun y => B (f y) (g y)) = (fun y => f y * g y) := by
    funext y
    simp [B, ContinuousLinearMap.mul_apply']
  rw [hfun] at hderiv
  have hval :
      (B.precompR ℂ (f x) (ContinuousLinearMap.toSpanSingleton ℂ g') +
        B.precompL ℂ (ContinuousLinearMap.toSpanSingleton ℂ f') (g x)) 1 =
          f x * g' + f' * g x := by
    simp [B, ContinuousLinearMap.mul_apply', ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply]
  exact hderiv.congr_deriv hval

private theorem hasDerivAt_const_mul (c : ℂ) {f : ℂ → ℂ} {f' x : ℂ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => c * f y) (c * f') x := by
  have hconst : HasDerivAt (fun _ : ℂ => c) 0 x := hasDerivAt_const x c
  have hmul := hasDerivAt_mul hconst hf
  apply hmul.congr_deriv
  ring

/-- The integrating factor `exp (Δ (w + γ log w) + κ log w)` turns the lateral transport
equation into a primitive. Source: `06-additive.tex:333–339`. -/
theorem residual_integrating_factor (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (Δ : ℤ) (κ : ℝ) (γ : ℂ) (t f : ℂ → ℂ)
    (ht : ∀ w ∈ G.domain upper q R,
      HasDerivAt t (f w - ((Δ : ℂ) * (1 + γ / w) + (κ : ℂ) / w) * t w) w) (w : ℂ)
    (hw : w ∈ G.domain upper q R) :
    HasDerivAt (fun w => Complex.exp ((Δ : ℂ) * (w + γ * G.logarithm upper q R w) +
        (κ : ℂ) * G.logarithm upper q R w) * t w)
      (Complex.exp ((Δ : ℂ) * (w + γ * G.logarithm upper q R w) +
        (κ : ℂ) * G.logarithm upper q R w) * f w) w := by
  have hL : HasDerivAt (G.logarithm upper q R) w⁻¹ w := G.derivative upper q R w hq hR hw
  have hid : HasDerivAt (fun z : ℂ => z) 1 w := hasDerivAt_id w
  have hγL : HasDerivAt (fun z => γ * G.logarithm upper q R z) (γ * w⁻¹) w :=
    hasDerivAt_const_mul γ hL
  have hinner : HasDerivAt (fun z => z + γ * G.logarithm upper q R z) (1 + γ * w⁻¹) w :=
    hasDerivAt_add hid hγL
  have hΔterm : HasDerivAt (fun z => (Δ : ℂ) * (z + γ * G.logarithm upper q R z))
      ((Δ : ℂ) * (1 + γ * w⁻¹)) w :=
    hasDerivAt_const_mul (Δ : ℂ) hinner
  have hκterm : HasDerivAt (fun z => (κ : ℂ) * G.logarithm upper q R z)
      ((κ : ℂ) * w⁻¹) w :=
    hasDerivAt_const_mul (κ : ℂ) hL
  have hΦ : HasDerivAt (fun z => (Δ : ℂ) * (z + γ * G.logarithm upper q R z) +
      (κ : ℂ) * G.logarithm upper q R z)
      ((Δ : ℂ) * (1 + γ * w⁻¹) + (κ : ℂ) * w⁻¹) w :=
    hasDerivAt_add hΔterm hκterm
  have hexp : HasDerivAt (fun z => Complex.exp ((Δ : ℂ) * (z + γ * G.logarithm upper q R z) +
      (κ : ℂ) * G.logarithm upper q R z))
      (Complex.exp ((Δ : ℂ) * (w + γ * G.logarithm upper q R w) +
        (κ : ℂ) * G.logarithm upper q R w) *
        ((Δ : ℂ) * (1 + γ * w⁻¹) + (κ : ℂ) * w⁻¹)) w :=
    hasDerivAt_cexp hΦ
  have htw : HasDerivAt t (f w - ((Δ : ℂ) * (1 + γ / w) + (κ : ℂ) / w) * t w) w :=
    ht w hw
  have hprod := hasDerivAt_mul hexp htw
  apply hprod.congr_deriv
  rw [div_eq_mul_inv γ w, div_eq_mul_inv (κ : ℂ) w]
  ring

end Hilbert16.AdditiveB
