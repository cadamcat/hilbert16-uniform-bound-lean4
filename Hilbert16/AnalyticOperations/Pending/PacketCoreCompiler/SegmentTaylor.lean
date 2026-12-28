import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Taylor
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CoordinateJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
/-! # Taylor remainders on actual complex argument segments -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {s : ℕ} {f : ComplexSpace s → ℂ} {y v : ComplexSpace s}

private theorem iteratedDeriv_real_line (p : ℕ) (t : ℝ)
    (hf : AnalyticAt ℝ f (y + t • v)) :
    iteratedDeriv p (fun a : ℝ => f (y + a • v)) t =
      iteratedFDeriv ℝ p f (y + t • v) (fun _ => v) := by
  induction p generalizing t with
  | zero => simp
  | succ p ih =>
    have hline : HasDerivAt (fun a : ℝ => y + a • v) v t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add y
    have hev : iteratedDeriv p (fun a : ℝ => f (y + a • v)) =ᶠ[𝓝 t]
        fun a => iteratedFDeriv ℝ p f (y + a • v) (fun _ => v) := by
      filter_upwards [hline.continuousAt.eventually hf.eventually_analyticAt] with a ha
      exact ih a ha
    have hj : AnalyticAt ℝ (iteratedFDeriv ℝ p f) (y + t • v) :=
      (show AnalyticOnNhd ℝ f {z | AnalyticAt ℝ f z} from fun _ hz => hz).iteratedFDeriv
        p _ hf
    have hd := (hj.differentiableAt.continuousMultilinear_apply_const
      (fun _ : Fin p => v)).hasFDerivAt.comp_hasDerivAt t hline
    simp only [Function.comp_def] at hd
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv,
      fderiv_continuousMultilinear_apply_const_apply hj.differentiableAt]
    rfl

/-- Real differentiation along an actual complex vector segment evaluates
its complex multilinear derivative on the repeated segment velocity. -/
theorem iteratedDeriv_complex_line (p : ℕ) (t : ℝ)
    (hf : AnalyticAt ℂ f (y + t • v)) :
    iteratedDeriv p (fun a : ℝ => f (y + a • v)) t =
      iteratedFDeriv ℂ p f (y + t • v) (fun _ => v) := by
  rw [iteratedDeriv_real_line p t (hf.restrictScalars (𝕜 := ℝ))]
  have hcont : ContDiffAt ℂ p f (y + t • v) := hf.contDiffAt
  rw [← hcont.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  rfl

/-- Taylor's finite colored polynomial has a remainder bounded by the
actual next derivative on the retained argument segment. -/
theorem analytic_colored_taylor_remainder (N : ℕ) (hN : 0 < N) (M : ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f (y + t • v))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℂ N f (y + t • v)‖ ≤ M) :
    ‖f (y + v) - ∑ p ∈ Finset.range N,
      (1 / (p.factorial : ℂ)) *
        ∑ color : Fin p → Fin s, analyticCoordinateJet (List.ofFn color) f y *
          ∏ q : Fin p, v (color q)‖ ≤
      M * ‖v‖ ^ N / ((N - 1).factorial : ℝ) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let g : ℝ → ℂ := fun t => f (y + t • v)
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ g t := by
    intro t ht
    have hline : AnalyticAt ℝ (fun a : ℝ => y + a • v) t := by fun_prop
    exact ((hf t ht).restrictScalars (𝕜 := ℝ)).comp
      (f := fun a : ℝ => y + a • v) hline
  have hwithin (p : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin p g (Icc 0 1) t =
        iteratedFDeriv ℂ p f (y + t • v) (fun _ => v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg t ht).contDiffAt ht]
    exact iteratedDeriv_complex_line p t (hf t ht)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) g (Icc 0 1) t‖ ≤ M * ‖v‖ ^ (n + 1) := by
    intro t ht
    rw [hwithin _ t ht]
    calc
      _ ≤ ‖iteratedFDeriv ℂ (n + 1) f (y + t • v)‖ * ‖v‖ ^ (n + 1) := by
        simpa using (iteratedFDeriv ℂ (n + 1) f (y + t • v)).le_opNorm
          (fun _ => v)
      _ ≤ M * ‖v‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (hM t ht) (by positivity)
  have hpoly : taylorWithinEval g n (Icc (0 : ℝ) 1) 0 1 =
      ∑ p ∈ Finset.range (n + 1), (1 / (p.factorial : ℂ)) *
        ∑ color : Fin p → Fin s, analyticCoordinateJet (List.ofFn color) f y *
          ∏ q : Fin p, v (color q) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [hwithin p 0 (by simp)]
    simp only [zero_smul, add_zero, sub_zero, one_pow, mul_one]
    rw [iteratedFDeriv_repeated_colored (by simpa using hf 0 (by simp)) p v,
      Complex.real_smul]
    simp
  have h := taylor_mean_remainder_bound zero_le_one
    (fun t ht => (hg t ht).contDiffAt.contDiffWithinAt)
    (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1) hbound
  rw [hpoly] at h
  simpa [g] using h

end Hilbert16.AnalyticOperations
