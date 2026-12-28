import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Algebra.Module.Equiv
import Hilbert16.Preparation.LinearCoordinates
import Hilbert16.Preparation.RegularDirection
import Hilbert16.Preparation.Statements
/-!
# Regularity in the last coordinate

Every nonzero real analytic germ becomes regular in its last coordinate
after an invertible linear change of variables. A regular line is placed
on the last axis by permuting coordinates and applying a linear chart.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A nonzero analytic germ has finite last-axis order in invertible linear coordinates. -/
theorem AnalyticAt.exists_regularLastCoordinates {n : ℕ}
    {f : Space (n + 1) → ℝ} (hf : AnalyticAt ℝ f 0)
    (hne : ¬ f =ᶠ[𝓝 (0 : Space (n + 1))] 0) :
    ∃ (L : Space (n + 1) ≃L[ℝ] Space (n + 1)) (d : ℕ),
      AnalyticAt ℝ (fun z => f (L z)) 0 ∧
      analyticOrderAt (fun t : ℝ => f (L (Fin.snoc (0 : Space n) t))) 0 =
        (d : ℕ∞) := by
  classical
  by_cases hf0 : f 0 = 0
  · obtain ⟨v, _, hvne⟩ := AnalyticAt.exists_nonzeroLine hf hne
    have hv0 : v ≠ 0 := by
      intro h
      apply hvne
      exact Filter.Eventually.of_forall fun t => by simp [h, hf0]
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    let P : Space (n + 1) ≃L[ℝ] Space (n + 1) :=
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (n + 1) => ℝ)
        (Equiv.swap i (Fin.last n))).symm
    have hsnoc (t : ℝ) : Fin.snoc (0 : Space n) t =
        (Pi.single (Fin.last n) t : Space (n + 1)) := by
      ext j
      refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
    have hPaxis (t : ℝ) : P (Fin.snoc (0 : Space n) t) =
        (Pi.single i t : Space (n + 1)) := by
      rw [hsnoc]
      funext j
      change (Pi.single (Fin.last n) t : Space (n + 1))
        ((Equiv.swap i (Fin.last n)) j) = (Pi.single i t : Space (n + 1)) j
      simp only [Pi.single_apply, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_right]
    let L : Space (n + 1) ≃L[ℝ] Space (n + 1) :=
      P.trans (lineCoordinates i v hi)
    have hLaxis (t : ℝ) : L (Fin.snoc (0 : Space n) t) = t • v := by
      change lineCoordinates i v hi (P (Fin.snoc (0 : Space n) t)) = t • v
      rw [hPaxis, lineCoordinates_axis]
    have hLf : AnalyticAt ℝ (fun z => f (L z)) 0 :=
      hf.comp_of_eq (L.toContinuousLinearMap.analyticAt 0) (map_zero L)
    have hfinite : analyticOrderAt (fun t : ℝ => f (t • v)) 0 ≠ ⊤ := by
      intro h
      exact hvne (analyticOrderAt_eq_top.mp h)
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfinite
    refine ⟨L, d, hLf, ?_⟩
    have haxisfun : (fun t : ℝ => f (L (Fin.snoc (0 : Space n) t))) =
        (fun t : ℝ => f (t • v)) := by
      funext t
      rw [hLaxis]
    rw [haxisfun]
    exact hd.symm
  · refine ⟨ContinuousLinearEquiv.refl ℝ (Space (n + 1)), 0, ?_, ?_⟩
    · simpa using hf
    · change analyticOrderAt (fun t : ℝ => f (Fin.snoc (0 : Space n) t)) 0 = 0
      have hzero : Fin.snoc (0 : Space n) (0 : ℝ) = (0 : Space (n + 1)) := by
        ext j
        refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
      exact analyticOrderAt_eq_zero.mpr (.inr (by simpa only [hzero] using hf0))

end Hilbert16.Preparation
