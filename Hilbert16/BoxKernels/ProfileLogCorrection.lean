import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.MovingRootLinearization
import Hilbert16.TerminalModels.StateEuler
/-!
# Profile log-correction from a diagonal package

A diagonal package with nonvanishing center value determines an analytic
logarithmic correction near the profile origin: the joint map in the profile
and logarithm slots vanishes transversely in the logarithm direction, so the
moving-root linearizer applies, and the joint root descends through the zero
logarithm slot to a profile function solving the diagonal power equation.
Source: 10-terminal.tex:275–280.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {n : ℕ}

/-- The logarithmic correction solving the diagonal power equation at the origin. -/
theorem analytic_profile_log_correction
    (H R : Space n → ℝ)
    (hH : AnalyticAt ℝ H 0) (hR : AnalyticAt ℝ R 0)
    (hR0 : R 0 = 0) (hH0 : H 0 ≠ 0)
    (lam : ℝ) (hlam : lam ≠ 0) :
    ∃ Θ : Space n → ℝ, AnalyticAt ℝ Θ 0 ∧ Θ 0 = 0 ∧
      ∀ᶠ X in 𝓝 (0 : Space n),
        H X = H 0 * Real.exp (lam * Θ X) + R X * Θ X := by
  set w₀ : Space (n + 1) := Fin.snoc (0 : Space n) (0 : ℝ) with hw₀
  have hslots : AnalyticAt ℝ (fun w : Space (n + 1) =>
      (fun j : Fin n => w j.castSucc)) w₀ := by
    apply AnalyticAt.pi
    intro j
    exact (ContinuousLinearMap.proj j.castSucc : Space (n + 1) →L[ℝ] ℝ).analyticAt w₀
  have hRw₀ : (fun j : Fin n => w₀ j.castSucc) = (0 : Space n) := by
    funext j
    simp only [hw₀, Fin.snoc_castSucc]
  have hcomp : ∀ G : Space n → ℝ, AnalyticAt ℝ G (0 : Space n) →
      AnalyticAt ℝ (fun w : Space (n + 1) => G (fun j => w j.castSucc)) w₀ := by
    intro G hG
    apply AnalyticAt.comp
      (f := fun w : Space (n + 1) => (fun j : Fin n => w j.castSucc)) (x := w₀)
    · rw [hRw₀]
      exact hG
    · exact hslots
  have hslot : AnalyticAt ℝ (fun w : Space (n + 1) => w (Fin.last n)) w₀ :=
    (ContinuousLinearMap.proj (Fin.last n) : Space (n + 1) →L[ℝ] ℝ).analyticAt w₀
  have hclam : AnalyticAt ℝ (fun _ : Space (n + 1) => lam) w₀ := analyticAt_const
  have hexp : AnalyticAt ℝ (fun w : Space (n + 1) =>
      Real.exp (lam * w (Fin.last n))) w₀ :=
    ((hclam.mul hslot).rexp')
  have hcH : AnalyticAt ℝ (fun _ : Space (n + 1) => H 0) w₀ := analyticAt_const
  have hFan : AnalyticAt ℝ (fun w : Space (n + 1) =>
      H 0 * Real.exp (lam * w (Fin.last n)) +
      R (fun j => w j.castSucc) * w (Fin.last n) -
      H (fun j => w j.castSucc)) w₀ :=
    (((hcH.mul hexp).add ((hcomp R hR).mul hslot)).sub (hcomp H hH))
  have hlast0 : w₀ (Fin.last n) = (0 : ℝ) := by
    simp only [hw₀, Fin.snoc_last]
  have hF0 : (fun w : Space (n + 1) =>
      H 0 * Real.exp (lam * w (Fin.last n)) +
      R (fun j => w j.castSucc) * w (Fin.last n) -
      H (fun j => w j.castSucc)) w₀ = 0 := by
    simp only [hlast0, hRw₀, hR0, Real.exp_zero, mul_one, mul_zero, add_zero,
      sub_self]
  have hv0 : ∀ j : Fin n,
      (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)) j.castSucc = 0 := by
    intro j
    have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    simp [hne]
  have hv1 : (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)) (Fin.last n) = 1 := by
    simp
  have hprofγ : ∀ t : ℝ, (fun j : Fin n => (w₀ + t •
      (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))) j.castSucc)
      = (fun j : Fin n => w₀ j.castSucc) := by
    intro t
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, hv0 j, smul_zero, add_zero]
  have hstγ : ∀ t : ℝ, ((w₀ + t •
      (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))) (Fin.last n))
      = w₀ (Fin.last n) + t := by
    intro t
    simp only [Pi.add_apply, Pi.smul_apply, hv1, smul_eq_mul, mul_one]
  have hγ : HasDerivAt (fun t : ℝ => w₀ + t •
      (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)))
      (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => w₀) 0 (0 : ℝ) :=
      hasDerivAt_const _ _
    have h2 : HasDerivAt (fun t : ℝ => t •
        (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)))
        ((1 : ℝ) • (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))) (0 : ℝ) :=
      (hasDerivAt_id _).smul_const _
    have h3 := h1.add h2
    have hfun : ((fun _ : ℝ => w₀) + (fun t : ℝ => t •
        (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))))
        = (fun t : ℝ => w₀ + t •
          (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))) := by
      funext t
      simp [Pi.add_apply]
    have hder : (0 : Space (n + 1)) + (1 : ℝ) •
        (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))
        = (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)) := by
      simp
    rw [hfun, hder] at h3
    exact h3
  have hγ0 : (fun t : ℝ => w₀ + t •
      (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))) 0 = w₀ := by
    simp
  have hF : HasFDerivAt (fun w : Space (n + 1) =>
      H 0 * Real.exp (lam * w (Fin.last n)) +
      R (fun j => w j.castSucc) * w (Fin.last n) -
      H (fun j => w j.castSucc))
      (fderiv ℝ (fun w : Space (n + 1) =>
        H 0 * Real.exp (lam * w (Fin.last n)) +
        R (fun j => w j.castSucc) * w (Fin.last n) -
        H (fun j => w j.castSucc)) w₀) w₀ :=
    (hFan.differentiableAt).hasFDerivAt
  have hF0' : HasFDerivAt (fun w : Space (n + 1) =>
      H 0 * Real.exp (lam * w (Fin.last n)) +
      R (fun j => w j.castSucc) * w (Fin.last n) -
      H (fun j => w j.castSucc))
      (fderiv ℝ (fun w : Space (n + 1) =>
        H 0 * Real.exp (lam * w (Fin.last n)) +
        R (fun j => w j.castSucc) * w (Fin.last n) -
        H (fun j => w j.castSucc)) w₀)
      ((fun t : ℝ => w₀ + t •
        (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))) 0) := by
    rw [hγ0]
    exact hF
  have hcomp' : HasDerivAt ((fun w : Space (n + 1) =>
        H 0 * Real.exp (lam * w (Fin.last n)) +
        R (fun j => w j.castSucc) * w (Fin.last n) -
        H (fun j => w j.castSucc)) ∘
        (fun t : ℝ => w₀ + t •
          (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))))
      ((fderiv ℝ (fun w : Space (n + 1) =>
        H 0 * Real.exp (lam * w (Fin.last n)) +
        R (fun j => w j.castSucc) * w (Fin.last n) -
        H (fun j => w j.castSucc)) w₀)
        (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))) 0 :=
    hF0'.comp_hasDerivAt 0 hγ
  have E1 : deriv ((fun w : Space (n + 1) =>
        H 0 * Real.exp (lam * w (Fin.last n)) +
        R (fun j => w j.castSucc) * w (Fin.last n) -
        H (fun j => w j.castSucc)) ∘
        (fun t : ℝ => w₀ + t •
          (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)))) 0
      = fderiv ℝ (fun w : Space (n + 1) =>
        H 0 * Real.exp (lam * w (Fin.last n)) +
        R (fun j => w j.castSucc) * w (Fin.last n) -
        H (fun j => w j.castSucc)) w₀
        (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)) :=
    hcomp'.deriv
  have hφ : HasDerivAt (fun t : ℝ => H 0 * Real.exp (lam * t) + R 0 * t - H 0)
      (H 0 * (Real.exp (lam * 0) * lam) + R 0) 0 := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (lam * t))
        (Real.exp (lam * 0) * lam) 0 := by
      have hbase := ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp
      simpa only [id, mul_one] using hbase
    have h1 := he.const_mul (H 0)
    have h2 := (hasDerivAt_id (0 : ℝ)).const_mul (R 0)
    have h3 := h1.add h2 |>.sub_const (H 0)
    simpa only [id, mul_one, Pi.add_apply] using h3
  have efg : ((fun w : Space (n + 1) =>
      H 0 * Real.exp (lam * w (Fin.last n)) +
      R (fun j => w j.castSucc) * w (Fin.last n) -
      H (fun j => w j.castSucc)) ∘
        (fun t : ℝ => w₀ + t •
          (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))))
      = (fun t : ℝ => H 0 * Real.exp (lam * t) + R 0 * t - H 0) := by
    funext t
    simp only [Function.comp_apply]
    rw [hprofγ t, hstγ t, hlast0, hRw₀]
    simp only [zero_add]
  have hE2 : deriv (fun t : ℝ => H 0 * Real.exp (lam * t) + R 0 * t - H 0) 0
      = lam * H 0 := by
    have h := hφ.deriv
    have heq : H 0 * (Real.exp (lam * 0) * lam) + R 0 = lam * H 0 := by
      rw [hR0, mul_zero, Real.exp_zero, one_mul]
      ring
    rw [heq] at h
    exact h
  have hFderiv : fderiv ℝ (fun w : Space (n + 1) =>
      H 0 * Real.exp (lam * w (Fin.last n)) +
      R (fun j => w j.castSucc) * w (Fin.last n) -
      H (fun j => w j.castSucc)) w₀
      (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)) = lam * H 0 := by
    have hE2' : deriv ((fun w : Space (n + 1) =>
        H 0 * Real.exp (lam * w (Fin.last n)) +
        R (fun j => w j.castSucc) * w (Fin.last n) -
        H (fun j => w j.castSucc)) ∘
        (fun t : ℝ => w₀ + t •
          (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)))) 0
        = lam * H 0 := by
      rw [efg]
      exact hE2
    exact E1.symm.trans hE2'
  have hsimple : fderiv ℝ (fun w : Space (n + 1) =>
      H 0 * Real.exp (lam * w (Fin.last n)) +
      R (fun j => w j.castSucc) * w (Fin.last n) -
      H (fun j => w j.castSucc)) w₀
      (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1)) ≠ 0 := by
    rw [hFderiv]
    exact mul_ne_zero hlam hH0
  obtain ⟨root, _ψ, hrootA, _hψA, hroot0, _hignore, _hψiff, hev⟩ :=
    analytic_moving_root_linearization _ (Fin.last n) w₀ hFan hF0 hsimple
  have hev0 : ∀ᶠ x in 𝓝 w₀, (fun w : Space (n + 1) =>
      H 0 * Real.exp (lam * w (Fin.last n)) +
      R (fun j => w j.castSucc) * w (Fin.last n) -
      H (fun j => w j.castSucc)) (Function.update x (Fin.last n) (root x)) = 0 :=
    hev.mono fun x hx => hx.1
  have hS : AnalyticAt ℝ (fun X : Space n =>
      (Fin.snoc X (0 : ℝ) : Space (n + 1))) (0 : Space n) := by
    apply AnalyticAt.pi
    intro k
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_last]
      exact analyticAt_const
    · intro i
      simp only [Fin.snoc_castSucc]
      exact (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).analyticAt _
  have hS0 : (Fin.snoc (0 : Space n) (0 : ℝ) : Space (n + 1)) = w₀ :=
    hw₀.symm
  have hlim : Tendsto (fun X : Space n => (Fin.snoc X (0 : ℝ) : Space (n + 1)))
      (𝓝 (0 : Space n)) (𝓝 w₀) := by
    have ht := hS.continuousAt.tendsto
    rwa [hS0] at ht
  have hΘ : AnalyticAt ℝ (fun X : Space n =>
      root ((Fin.snoc X (0 : ℝ) : Space (n + 1)))) 0 :=
    AnalyticAt.comp (f := fun X : Space n => (Fin.snoc X (0 : ℝ) : Space (n + 1)))
      (x := (0 : Space n)) (by rw [hS0]; exact hrootA) hS
  have hΘ0 : (fun X : Space n =>
      root ((Fin.snoc X (0 : ℝ) : Space (n + 1)))) 0 = 0 := by
    have hbeta : (fun X : Space n =>
        root ((Fin.snoc X (0 : ℝ) : Space (n + 1)))) 0 =
        root ((Fin.snoc (0 : Space n) (0 : ℝ) : Space (n + 1))) := rfl
    rw [hbeta, ← hw₀, hroot0]
    simp only [hw₀, Fin.snoc_last]
  refine ⟨fun X : Space n => root ((Fin.snoc X (0 : ℝ) : Space (n + 1))), hΘ, hΘ0, ?_⟩
  filter_upwards [hlim.eventually hev0] with X hX
  rw [Fin.update_snoc_last] at hX
  show H X = H 0 * Real.exp (lam * root ((Fin.snoc X (0 : ℝ) : Space (n + 1)))) +
    R X * root ((Fin.snoc X (0 : ℝ) : Space (n + 1)))
  have hXe : H 0 * Real.exp (lam * root ((Fin.snoc X (0 : ℝ) : Space (n + 1)))) +
      R X * root ((Fin.snoc X (0 : ℝ) : Space (n + 1))) - H X = 0 := by
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hX
  linarith

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.analytic_profile_log_correction
