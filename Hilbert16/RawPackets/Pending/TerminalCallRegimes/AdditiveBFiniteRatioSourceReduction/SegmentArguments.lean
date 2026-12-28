import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldIdentity
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldReal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Original arguments in the independent local additive model

The endpoint amplitudes are values of the original signed profiles, and
the state is translated by a fixed reference. Source: 10-terminal.tex:530–555,936–945.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
  (C : AdditiveBCertificate K S)

/-- All local controls are exact functions of the old independent tuple. -/
def segmentArguments (x : Space a) (reference s h t z : ℝ) : Args S ℝ :=
  let (q, Q, δ, χ, e, d, _, η) := C.layout x
  let w₀ := additiveBActionPoint C x s
  let w₁ := additiveBActionPoint C x (s + h)
  let χ' := fun i => if S.slow.exponent i < 0 then slowProfiles S.slow q Q w₀ χ i
    else slowProfiles S.slow q Q w₁ χ i
  pack S t (z - reference)
    (layerProfiles S.left h t (additiveLeftProfiles S.left S.leftPower q δ w₀ e))
    (layerProfiles S.right h (1 - t) (additiveRightProfiles S.right S.rightPower q Q δ w₁ d))
    χ' η (δ / (w₀ / q)) (h / w₀)

/-- The full real source of the normalized model is precisely the
reanchored original source, including both signs of every power. -/
theorem segmentArguments_source {x : Space a} (hx : x ∈ K.domain)
    (reference s h t z : ℝ) (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    let (q, Q, δ, χ, e, d, _, η) := C.layout x
    let w₀ := additiveBActionPoint C x s
    let w₁ := additiveBActionPoint C x (s + h)
    let w := additiveBActionPoint C x (s + h * t)
    let χ' := fun i => if S.slow.exponent i < 0 then slowProfiles S.slow q Q w₀ χ i
      else slowProfiles S.slow q Q w₁ χ i
    realSource S reference (segmentArguments C x reference s h t z) =
      Fin.append (Fin.append (Fin.append (Fin.append
        (slowProfiles S.slow w₀ w₁ w χ')
        (fun i => additiveLeftProfiles S.left S.leftPower q δ w₀ e i *
          Real.rpow (w / w₀) (S.leftPower i : ℝ) *
          Real.exp (-(S.left.weight i : ℝ) * h * t)))
        (fun i => additiveRightProfiles S.right S.rightPower q Q δ w₁ d i *
          Real.rpow (w / w₁) (S.rightPower i : ℝ) *
          Real.exp (-(S.right.weight i : ℝ) * h * (1 - t))))
        (fun _ : Fin 1 => z)) η := by
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z₀, η⟩
  let w₀ := additiveBActionPoint C x s
  let w₁ := additiveBActionPoint C x (s + h)
  let w := additiveBActionPoint C x (s + h * t)
  let R := boundedActionTime (δ / (w₀ / q), h / w₀) t
  let R₁ := boundedActionTime (δ / (w₀ / q), h / w₀) 1
  let χ' := fun i => if S.slow.exponent i < 0 then slowProfiles S.slow q Q w₀ χ i
    else slowProfiles S.slow q Q w₁ χ i
  have hw₀ : 0 < w₀ := action_point_positive C hx hs
  have hw₁ : 0 < w₁ := action_point_positive C hx (add_nonneg hs hh)
  have hid : w = w₀ * R := by
    simpa only [hl] using action_point_fraction C hx hs hh ht
  have hend : w₁ = w₀ * R₁ := by
    simpa only [hl, mul_one] using action_point_fraction C hx hs hh zero_le_one
  have hr : w / w₀ = R := by rw [hid, mul_div_cancel_left₀ _ hw₀.ne']
  have hr₁ : w / w₁ = R / R₁ := by
    rw [hid, hend]
    exact mul_div_mul_left _ _ hw₀.ne'
  simp only [hl, segmentArguments, realSource, state_pack, ordinary_pack]
  congr 1
  congr 1
  · congr 1
    · congr 1
      · funext i
        simp only [realSlowProfile, realTimeArgument, slow_pack, control_pack, time_pack,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        change χ' i * (if S.slow.exponent i < 0 then R ^ (S.slow.exponent i : ℝ)
          else (R / R₁) ^ (S.slow.exponent i : ℝ)) =
          χ' i * (if S.slow.exponent i < 0 then w / w₀ else w / w₁) ^ (S.slow.exponent i : ℝ)
        split_ifs <;> simp only [hr, hr₁]
      · funext i
        simp only [realLeftProfile, realTimeArgument, left_pack, control_pack, time_pack,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, layerProfiles]
        change (additiveLeftProfiles S.left S.leftPower q δ w₀ e i *
          Real.exp (-(S.left.weight i : ℝ) * h * t)) * R ^ (S.leftPower i : ℝ) =
          additiveLeftProfiles S.left S.leftPower q δ w₀ e i *
          (w / w₀) ^ (S.leftPower i : ℝ) * Real.exp (-(S.left.weight i : ℝ) * h * t)
        rw [hr]
        ring
    · funext i
      simp only [realRightProfile, realTimeArgument, right_pack, control_pack, time_pack,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, layerProfiles]
      change (additiveRightProfiles S.right S.rightPower q Q δ w₁ d i *
        Real.exp (-(S.right.weight i : ℝ) * h * (1 - t))) * (R / R₁) ^ (S.rightPower i : ℝ) =
        additiveRightProfiles S.right S.rightPower q Q δ w₁ d i *
        (w / w₁) ^ (S.rightPower i : ℝ) * Real.exp (-(S.right.weight i : ℝ) * h * (1 - t))
      rw [hr₁]
      ring
  · funext i
    ring

end Hilbert16.RawPackets.AdditiveBActionNormalization
