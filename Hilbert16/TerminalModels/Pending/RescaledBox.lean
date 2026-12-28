import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.TerminalModels.BoxNormalizationBasic
import Hilbert16.TerminalModels.Pending.RescaledFactor
/-! # Renormalizing a framed terminal box by a parameter multiplier -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/- Proof sketch. Take `f'` from `exists_rescaled_factor N.factor hL r`. The new
box keeps `profiles`, `pure_time`, `clockPower`, `profile_small`; factor `f'`;
amplitude `fun p => N.amplitude p / r p` (positive: `r ≥ m > 0` on the
region); `room` from the last clause of `exists_rescaled_factor` and `N.room`;
`identity`: `a τ^λ f = (a / r) τ^λ (r f)` (`field_simp`, `r ≠ 0`). Since
`f'.value p X = fun z => r p * f.value p X z`, `deriv (f'.value p X) w =
r p * deriv (N.factor.value p X) w` (`deriv_const_mul_field'`). Split
`hfit.2.2.2`: nozero branch — same center, `|f'| = r |f| ≥ m * F.regularMargin`;
root branch — same root, zeros stay zeros, derivative margins multiply by
`r p ≥ m`, and `ScalarRootProfileRoom` with the same radius and margin
`m * F.regularMargin`. The box field `alternative` is the same branch with
`c = m * F.regularMargin`. Fit: profiles unchanged (frame lists equal);
`f'.ordinaryCount + count + 1 = (N.factor.ordinaryCount + count + 1) + 1`;
`f'.field.bound ≤ (4L + 1) N.factor.field.bound ≤ (4L + 1) F.analyticBound`;
`F.room ≤ N.factor.radius = f'.radius`. -/

/-- A positive multiple of a margin stays a margin after multiplication by a larger factor. -/
private lemma margin_scale {m c r v : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (hrm : m ≤ r)
    (hv : c ≤ |v|) : m * c ≤ |r * v| := by
  have hr0 : 0 ≤ r := hm.trans hrm
  rw [abs_mul, abs_of_nonneg hr0]
  exact mul_le_mul hrm hv hc hr0

/-- Dividing an amplitude by a nonzero multiplier and multiplying the factor by it cancel. -/
private lemma mul_div_scale_cancel (a t f r : ℝ) (hr : r ≠ 0) :
    a * t * f = (a / r) * t * (r * f) := by
  have hdiv : (a / r) * r = a := div_mul_cancel₀ a hr
  calc
    a * t * f = a * f * t := by rw [mul_right_comm]
    _ = (a / r) * r * f * t := by conv_lhs => rw [← hdiv]
    _ = (a / r) * (r * f) * t := by rw [mul_assoc (a / r) r f]
    _ = (a / r) * t * (r * f) := by rw [mul_right_comm]

/-- A framed terminal box whose factor is multiplied by a parameter function
with values in `[m, L]` on the piece, and whose amplitude is divided by it, is
a terminal box in the rescaled frame. Source: 09-subdivision.tex:50–67,365–401. -/
theorem exists_rescaled_box {Q : ScalarIdentityPiece A} {η : ℝ} {F : TerminalAnalyticFrame}
    (N : TerminalBoxForm Q η) (hfit : N.FitsFrame F) {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (r : Space a → ℝ)
    (hr : ∀ x ∈ Q.region, m ≤ r (fun i => x (Fin.castAdd 2 i)) ∧
      r (fun i => x (Fin.castAdd 2 i)) ≤ L) :
    ∃ N' : TerminalBoxForm Q η, N'.FitsFrame (rescaledFrame F L m hL hm) ∧
      ∀ p, N'.amplitude p = N.amplitude p / r p := by
  obtain ⟨hprof, hfactor, hclock, halt⟩ := hfit
  obtain ⟨f', hcount, hradius, hbound, hval, hball⟩ :=
    exists_rescaled_factor N.factor hL r
  have hm0 : 0 < m * F.regularMargin := mul_pos hm F.regularMargin_positive
  have hr_nonneg : ∀ x ∈ Q.region, 0 ≤ r (fun i => x (Fin.castAdd 2 i)) :=
    fun x hx => hm.le.trans (hr x hx).1
  have hr_pos : ∀ x ∈ Q.region, 0 < r (fun i => x (Fin.castAdd 2 i)) :=
    fun x hx => lt_of_lt_of_le hm (hr x hx).1
  have hderiv : ∀ (p : Space a) (X : Space N.profiles.count) (w : ℝ),
      deriv (f'.value p X) w = r p * deriv (N.factor.value p X) w := by
    intro p X w
    rw [show f'.value p X = fun z => r p * N.factor.value p X z from funext (hval p X)]
    exact deriv_const_mul_field (r p)
  let N' : TerminalBoxForm Q η := {
    profiles := N.profiles
    pure_time := N.pure_time
    factor := f'
    amplitude := fun p => N.amplitude p / r p
    amplitude_positive := fun x hx =>
      div_pos (N.amplitude_positive x hx) (hr_pos x hx)
    clockPower := N.clockPower
    profile_small := N.profile_small
    room := fun x hx =>
      hball (fun i => x (Fin.castAdd 2 i))
        (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x).1 1)
        (Q.coordinate x).2 (hr_nonneg x hx) (hr x hx).2 (N.room x hx)
    identity := fun x hx => by
      have hid := N.identity x hx
      dsimp only at hid ⊢
      rw [hid, hval]
      exact mul_div_scale_cancel _ _ _ _ (hr_pos x hx).ne'
    alternative := by
      rcases halt with ⟨center, hcenter⟩ | ⟨root, hroot, hprofile⟩
      · refine Or.inl ⟨m * F.regularMargin, hm0, fun x hx => ?_⟩
        have hc := hcenter x hx
        rw [hval]
        exact margin_scale hm.le F.regularMargin_positive.le (hr x hx).1 hc.2
      · refine Or.inr ⟨root, m * F.regularMargin, hm0, ?_, ?_⟩
        · intro x hx
          have hx' := hroot x hx
          refine ⟨?_, ?_, hx'.2.2.1, ?_, ?_⟩
          · rw [hval, hx'.1, mul_zero]
          · rw [hderiv]
            exact margin_scale hm.le F.regularMargin_positive.le (hr x hx).1 hx'.2.1
          · rw [hval, hx'.2.2.2.1, mul_zero]
          · rw [hderiv]
            exact margin_scale hm.le F.regularMargin_positive.le (hr x hx).1 hx'.2.2.2.2
        · rcases hprofile with ⟨radius, hradius, hnear⟩
          refine ⟨radius, hradius, fun x hx Y hY => ?_⟩
          have hYspec := hnear x hx
          have h := hYspec Y hY
          refine ⟨?_, ?_⟩
          · rw [hval, h.1, mul_zero]
          · rw [hderiv]
            exact margin_scale hm.le F.regularMargin_positive.le (hr x hx).1 h.2
  }
  refine ⟨N', ?_, fun _ => rfl⟩
  unfold TerminalBoxForm.FitsFrame
  dsimp only [rescaledFrame]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hprof
  · refine ⟨?_, ?_, ?_⟩
    · rw [hcount]
      apply Nat.add_le_add_right
      rw [Nat.add_right_comm]
      exact hfactor.1
    · exact hbound.trans
        (mul_le_mul_of_nonneg_left hfactor.2.1 (by linarith [hL] : 0 ≤ 4 * L + 1))
    · rw [hradius]
      exact hfactor.2.2
  · exact hclock
  · rcases halt with ⟨center, hcenter⟩ | ⟨root, hroot, hprofile⟩
    · refine Or.inl ⟨center, fun x hx => ?_⟩
      have hc := hcenter x hx
      refine ⟨hc.1, ?_⟩
      rw [hval]
      exact margin_scale hm.le F.regularMargin_positive.le (hr x hx).1 hc.2
    · refine Or.inr ⟨root, ?_, ?_⟩
      · intro x hx
        have hx' := hroot x hx
        refine ⟨?_, ?_, hx'.2.2.1, ?_, ?_⟩
        · rw [hval, hx'.1, mul_zero]
        · rw [hderiv]
          exact margin_scale hm.le F.regularMargin_positive.le (hr x hx).1 hx'.2.1
        · rw [hval, hx'.2.2.2.1, mul_zero]
        · rw [hderiv]
          exact margin_scale hm.le F.regularMargin_positive.le (hr x hx).1 hx'.2.2.2.2
      · rcases hprofile with ⟨radius, hradius, hnear⟩
        refine ⟨radius, hradius, fun x hx Y hY => ?_⟩
        have hYspec := hnear x hx
        have h := hYspec Y hY
        refine ⟨?_, ?_⟩
        · rw [hval, h.1, mul_zero]
        · rw [hderiv]
          exact margin_scale hm.le F.regularMargin_positive.le (hr x hx).1 h.2

end Hilbert16.TerminalModels
