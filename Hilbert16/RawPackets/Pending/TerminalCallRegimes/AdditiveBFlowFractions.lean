import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBProfileFractions
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Original additive flows on finite action segments

The segment states are restrictions of the original solution. Their fast
amplitudes are the original full profiles at the segment endpoints, and
the slow amplitudes keep the endpoint required by each exponent sign.
Source: 10-terminal.tex:521–555,936–945; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

/-- Restricting the original action-state to a segment gives its exact
zero-base equation with the signed profiles reanchored at the actual
endpoints. The segment length and endpoints are independent of its time.
Source: 10-terminal.tex:521–555,936–945. -/
theorem additiveB_action_segment_derivative {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    {x : Space a} (hx : x ∈ K.domain) {s h t : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hend : s + h ≤ additiveBActionLength C x)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let (q, Q, δ, χ, e, d, _, η) := C.layout x
    let w₀ := additiveBActionPoint C x s
    let w₁ := additiveBActionPoint C x (s + h)
    let w := additiveBActionPoint C x (s + h * t)
    let y := Hilbert16.TerminalModels.boundedActionTime (δ, (s + h * t) / q) 1
    let χ' := fun i => if S.slow.exponent i < 0 then slowProfiles S.slow q Q w₀ χ i
      else slowProfiles S.slow q Q w₁ χ i
    let e' := additiveLeftProfiles S.left S.leftPower q δ w₀ e
    let d' := additiveRightProfiles S.right S.rightPower q Q δ w₁ d
    HasDerivAt (fun v : ℝ => additiveBActionState C x (s + h * v))
      (h * (y / (y + δ)) * S.field.realValue
        (Fin.append (Fin.append (Fin.append (Fin.append
          (slowProfiles S.slow w₀ w₁ w χ')
          (fun i => e' i * Real.rpow (w / w₀) (S.leftPower i : ℝ) *
            Real.exp (-(S.left.weight i : ℝ) * h * t)))
          (fun i => d' i * Real.rpow (w / w₁) (S.rightPower i : ℝ) *
            Real.exp (-(S.right.weight i : ℝ) * h * (1 - t))))
          (fun _ : Fin 1 => additiveBActionState C x (s + h * t))) η)) t := by
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  have had := (C.admitted x).mp hx
  change C.threshold < (C.layout x).1 ∧ 4 * (C.layout x).1 < (C.layout x).2.1 ∧
    |(C.layout x).2.2.1| < C.amplitude ∧ _ at had
  simp only [hl] at had ⊢
  have hq : 0 < q := lt_trans zero_lt_one (C.threshold_large.trans had.1)
  have hQ : 0 < Q := by linarith [had.2.1]
  have hδ : |δ| < 1 / 4 :=
    had.2.2.1.trans (lt_of_lt_of_le C.amplitude_small (min_le_right _ _))
  have hu : s + h * t ∈ Icc (0 : ℝ) (additiveBActionLength C x) :=
    ⟨add_nonneg hs (mul_nonneg hh ht.1),
      by linarith only [mul_le_of_le_one_right hh ht.2, hend]⟩
  have p₀ := additiveB_action_point_spec q δ s hq hδ hs
  have p₁ := additiveB_action_point_spec q δ (s + h) hq hδ (add_nonneg hs hh)
  have p := additiveB_action_point_spec q δ (s + h * t) hq hδ hu.1
  have hw₀ : 0 < additiveBActionPoint C x s := by
    simpa only [additiveBActionPoint, hl] using hq.trans_le p₀.1
  have hw₁ : 0 < additiveBActionPoint C x (s + h) := by
    simpa only [additiveBActionPoint, hl] using hq.trans_le p₁.1
  have hw : 0 < additiveBActionPoint C x (s + h * t) := by
    simpa only [additiveBActionPoint, hl] using hq.trans_le p.1
  have hA₀ : action q δ (additiveBActionPoint C x s) = q + s := by
    simpa only [additiveBActionPoint, hl] using p₀.2
  have hA₁ : action q δ (additiveBActionPoint C x (s + h)) = q + (s + h) := by
    simpa only [additiveBActionPoint, hl] using p₁.2
  have hA : action q δ (additiveBActionPoint C x (s + h * t)) = q + (s + h * t) := by
    simpa only [additiveBActionPoint, hl] using p.2
  have hleft := additiveB_left_profile_reanchor S.left S.leftPower q δ
    (additiveBActionPoint C x s) (additiveBActionPoint C x (s + h * t)) e hq hw₀ hw
  have hright := additiveB_right_profile_reanchor S.right S.rightPower q Q δ
    (additiveBActionPoint C x (s + h)) (additiveBActionPoint C x (s + h * t)) d hQ hw₁ hw
  have hslow := additiveB_slow_profile_reanchor S.slow q Q
    (additiveBActionPoint C x s) (additiveBActionPoint C x (s + h))
    (additiveBActionPoint C x (s + h * t)) χ hq hQ hw₀ hw₁ hw
  have hdiff₀ : action q δ (additiveBActionPoint C x (s + h * t)) -
      action q δ (additiveBActionPoint C x s) = h * t := by rw [hA, hA₀]; ring
  have hdiff₁ : action q δ (additiveBActionPoint C x (s + h)) -
      action q δ (additiveBActionPoint C x (s + h * t)) = h * (1 - t) := by
    rw [hA₁, hA]; ring
  rw [hdiff₀] at hleft
  rw [hdiff₁] at hright
  simp_rw [← mul_assoc] at hleft hright
  have hd₀ := additiveB_action_state_derivative C hx hu
  simp only [hl] at hd₀
  have hd := hd₀.comp t
    ((hasDerivAt_const t s).add ((hasDerivAt_id t).const_mul h))
  rw [hslow, hleft, hright] at hd
  convert hd using 1
  · funext v
    rfl
  · ring

end Hilbert16.RawPackets
