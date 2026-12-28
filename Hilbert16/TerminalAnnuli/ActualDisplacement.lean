import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.TerminalAnnuli.ActualDecay
import Hilbert16.TerminalAnnuli.MixedVariation
/-!
# Normalized displacement of actual logarithmic passages

If the factor deviation along a passage is dominated by profiles decaying
exponentially from the two ends, the state differs from the mean drift by at
most `|A| K (c_L + c_R) 2/m`, uniformly in the passage length.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set

/-- Comparison of derivatives on an arbitrary closed interval. -/
theorem displacement_le_Icc {α β : ℝ} (y y' Ψ Ψ' : ℝ → ℝ)
    (hy : ∀ t ∈ Icc α β, HasDerivAt y (y' t) t)
    (hΨ : ∀ t ∈ Icc α β, HasDerivAt Ψ (Ψ' t) t)
    (hb : ∀ t ∈ Icc α β, |y' t| ≤ Ψ' t) :
    ∀ t ∈ Icc α β, |y t - y α| ≤ Ψ t - Ψ α := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) (β - α), s + α ∈ Icc α β := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hshift : ∀ (f f' : ℝ → ℝ), (∀ t ∈ Icc α β, HasDerivAt f (f' t) t) →
      ∀ s ∈ Icc (0 : ℝ) (β - α), HasDerivAt (fun s => f (s + α)) (f' (s + α)) s := by
    intro f f' hf s hs
    have h := (hf (s + α) (hmem s hs)).comp s ((hasDerivAt_id s).add_const α)
    rw [mul_one] at h
    exact h
  have h := displacement_le_of_deriv_le (β - α) (fun s => y (s + α)) (fun s => y' (s + α))
    (fun s => Ψ (s + α)) (fun s => Ψ' (s + α)) (hshift y y' hy) (hshift Ψ Ψ' hΨ)
    (fun s hs => hb (s + α) (hmem s hs))
  intro t ht
  have h1 := h (t - α) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa using h1

/-- Displacement bound under two-sided exponential domination. -/
theorem displacement_bound {W Fv : ℝ → ℝ} {A K m θL θR cl cr : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    (hcl : 0 ≤ cl) (hcr : 0 ≤ cr)
    (hW : ∀ ϑ ∈ Icc θL θR, HasDerivAt W (A * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θL θR, |Fv ϑ - 1| ≤
      K * (cl * Real.exp (-(m / 2) * (ϑ - θL)) + cr * Real.exp (-(m / 2) * (θR - ϑ)))) :
    ∀ ϑ ∈ Icc θL θR, |W ϑ - W θL - A * (ϑ - θL)| ≤ |A| * K * (cl + cr) * (2 / m) := by
  set c := |A| * K with hc
  have hc0 : 0 ≤ c := mul_nonneg (abs_nonneg _) hK
  set Ψ : ℝ → ℝ := fun ϑ => c * (-(2 / m) * cl * Real.exp (-(m / 2) * (ϑ - θL)) +
    (2 / m) * cr * Real.exp (-(m / 2) * (θR - ϑ))) with hΨ
  have hΨd : ∀ ϑ ∈ Icc θL θR, HasDerivAt Ψ
      (c * (cl * Real.exp (-(m / 2) * (ϑ - θL)) + cr * Real.exp (-(m / 2) * (θR - ϑ)))) ϑ := by
    intro ϑ _
    have h1 : HasDerivAt (fun ϑ => Real.exp (-(m / 2) * (ϑ - θL)))
        (Real.exp (-(m / 2) * (ϑ - θL)) * (-(m / 2))) ϑ := by
      have := (((hasDerivAt_id ϑ).sub_const θL).const_mul (-(m / 2))).exp
      simpa using this
    have h2 : HasDerivAt (fun ϑ => Real.exp (-(m / 2) * (θR - ϑ)))
        (Real.exp (-(m / 2) * (θR - ϑ)) * (m / 2)) ϑ := by
      have := (((hasDerivAt_id' ϑ).const_sub θR).const_mul (-(m / 2))).exp
      convert this using 1
      ring
    have h := ((h1.const_mul (-(2 / m) * cl)).add (h2.const_mul ((2 / m) * cr))).const_mul c
    convert h using 1
    field_simp
  have hy : ∀ ϑ ∈ Icc θL θR, HasDerivAt (fun ϑ => W ϑ - A * ϑ) (A * Fv ϑ - A) ϑ := by
    intro ϑ hϑ
    have h := (hW ϑ hϑ).sub ((hasDerivAt_id ϑ).const_mul A)
    rw [mul_one] at h
    exact h
  have hmain := displacement_le_Icc (fun ϑ => W ϑ - A * ϑ) (fun ϑ => A * Fv ϑ - A) Ψ _ hy hΨd
    (fun ϑ hϑ => by
      have h := hF ϑ hϑ
      have : |A * Fv ϑ - A| = |A| * |Fv ϑ - 1| := by rw [← abs_mul]; ring_nf
      rw [this, hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
  intro ϑ hϑ
  have h := hmain ϑ hϑ
  have hrw : W ϑ - A * ϑ - (W θL - A * θL) = W ϑ - W θL - A * (ϑ - θL) := by ring
  rw [hrw] at h
  refine h.trans ?_
  have e1 : Real.exp (-(m / 2) * (ϑ - θL)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ ϑ - θL := by linarith [hϑ.1]
    nlinarith
  have e2 : Real.exp (-(m / 2) * (θR - ϑ)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ θR - ϑ := by linarith [hϑ.2]
    nlinarith
  have e3 : 0 ≤ Real.exp (-(m / 2) * (θR - θL)) := (Real.exp_pos _).le
  have e4 : 0 ≤ Real.exp (-(m / 2) * (ϑ - θL)) := (Real.exp_pos _).le
  simp only [hΨ, sub_self, mul_zero, Real.exp_zero]
  have h2m : 0 < 2 / m := by positivity
  have key : -(2 / m) * cl * Real.exp (-(m / 2) * (ϑ - θL)) +
      2 / m * cr * Real.exp (-(m / 2) * (θR - ϑ)) -
      (-(2 / m) * cl * 1 + 2 / m * cr * Real.exp (-(m / 2) * (θR - θL))) ≤
      (cl + cr) * (2 / m) := by
    nlinarith [mul_nonneg hcl e4, mul_nonneg hcr e3, mul_le_mul_of_nonneg_left e2 hcr]
  calc c * (-(2 / m) * cl * Real.exp (-(m / 2) * (ϑ - θL)) +
        2 / m * cr * Real.exp (-(m / 2) * (θR - ϑ))) -
      c * (-(2 / m) * cl * 1 + 2 / m * cr * Real.exp (-(m / 2) * (θR - θL)))
      = c * (-(2 / m) * cl * Real.exp (-(m / 2) * (ϑ - θL)) +
        2 / m * cr * Real.exp (-(m / 2) * (θR - ϑ)) -
        (-(2 / m) * cl * 1 + 2 / m * cr * Real.exp (-(m / 2) * (θR - θL)))) := by ring
    _ ≤ c * ((cl + cr) * (2 / m)) := mul_le_mul_of_nonneg_left key hc0
    _ = |A| * K * (cl + cr) * (2 / m) := by rw [hc]; ring

#print axioms displacement_le_Icc
#print axioms displacement_bound

end Hilbert16.TerminalAnnuli
