import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
/-!
# Analyticity of the stable field arguments

The map assembling the slow time, the state and the ordinary parameters into
the argument vector of the stable field is analytic.
-/

noncomputable section

namespace Hilbert16.OneRateStable

private lemma analyticOnNhd_coord0 {n : ℕ} (s : Set ((ℂ × (Fin n → ℂ)) × ℂ)) :
    AnalyticOnNhd ℂ (fun y : (ℂ × (Fin n → ℂ)) × ℂ => y.1.1) s :=
  ((ContinuousLinearMap.fst ℂ ℂ (Fin n → ℂ)).comp
    (ContinuousLinearMap.fst ℂ (ℂ × (Fin n → ℂ)) ℂ)).analyticOnNhd s

private lemma analyticOnNhd_coord1 {n : ℕ} (s : Set ((ℂ × (Fin n → ℂ)) × ℂ)) :
    AnalyticOnNhd ℂ (fun y : (ℂ × (Fin n → ℂ)) × ℂ => y.2) s :=
  (ContinuousLinearMap.snd ℂ (ℂ × (Fin n → ℂ)) ℂ).analyticOnNhd s

private lemma analyticOnNhd_coord2 {n : ℕ} (s : Set ((ℂ × (Fin n → ℂ)) × ℂ)) (k : Fin n) :
    AnalyticOnNhd ℂ (fun y : (ℂ × (Fin n → ℂ)) × ℂ => y.1.2 k) s :=
  (((ContinuousLinearMap.proj (R := ℂ) k).comp
    (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).comp
      (ContinuousLinearMap.fst ℂ (ℂ × (Fin n → ℂ)) ℂ)).analyticOnNhd s

/- Proof sketch. Use `AnalyticOnNhd.pi` (or `analyticAt_pi_iff`) to reduce to each coordinate
`i : Fin (1 + 1 + n)`. Split `i` with `Fin.addCases` twice and simplify with
`Fin.append_left`/`Fin.append_right`: every coordinate is `y.1.1`, `y.2` or `y.1.2 k`, which are
continuous linear projections (`ContinuousLinearMap.fst/snd/proj`, `analyticOnNhd`). -/
/-- The argument map of the stable field is analytic. -/
theorem analyticOnNhd_stableArgs {n : ℕ} (s : Set ((ℂ × (Fin n → ℂ)) × ℂ)) :
    AnalyticOnNhd ℂ (fun y : (ℂ × (Fin n → ℂ)) × ℂ =>
      Fin.append (Fin.append (fun _ : Fin 1 => y.1.1) (fun _ : Fin 1 => y.2)) y.1.2) s := by
  refine AnalyticOnNhd.pi (fun i ↦ ?_)
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · simp only [Fin.append_left]
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) i₁
    · simp only [Fin.append_left]
      exact analyticOnNhd_coord0 s
    · simp only [Fin.append_right]
      exact analyticOnNhd_coord1 s
  · simp only [Fin.append_right]
    exact analyticOnNhd_coord2 s i₂

end Hilbert16.OneRateStable
