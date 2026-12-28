import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}

/-- Cauchy first in the word-shift variables and then in the small arguments. Apply
`norm_mixedOutputJet_le` to every slice, using its constant for `K₀`. The parameter jet is analytic
on the open joint domain by `analyticOnNhd_mixedOutputJet_param`; pull it back by `x ↦ (x,0)`.
Now `smallTaylorCoeff_norm_le_polydisc` bounds the small-argument coefficient by the slice bound
`K₀*M/r^word.length` divided by `r^(sum β)`. Combine the powers with `pow_add`.
Source: `08-mixed.tex:646–675,1130–1135,1299–1303`. -/
theorem fastTaylorFalse_jointCauchy (C : MixedCertificate K S) (word : List (Fin a)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (p n : ℕ)
      (f : ((Fin p → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
      (V : Set (((Fin p → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S)))
      (hV : IsOpen V) (hf : AnalyticOnNhd ℂ f V)
      (y : (Fin p → ℂ) × ComplexSpace n) (r M : ℝ), 0 < r →
      (∀ x : (Fin p → ℂ) × ComplexSpace n, x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
        ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < r →
          (x, v) ∈ V ∧ ‖f (x, v)‖ ≤ M) →
      ∀ β : Fin p → ℕ,
        ‖smallTaylorCoeff (fun x => mixedOutputJet C (fun v => f (x, v)) word 0) y β‖ ≤
          K₀ * M / r ^ (word.length + ∑ t, β t) := by
  obtain ⟨K₀, hK₀, hjet⟩ := norm_mixedOutputJet_le C word
  refine ⟨K₀, hK₀, ?_⟩
  intro p n f V hV hf y r M hr hbound β
  have hparam := analyticOnNhd_mixedOutputJet_param (X := (Fin p → ℂ) × ComplexSpace n) C word hV hf
  -- For fixed small arguments, the slice in the layout variables is holomorphic on the ball of radius `r`.
  have hslice : ∀ x : (Fin p → ℂ) × ComplexSpace n, x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
      AnalyticOnNhd ℂ (fun v => f (x, v)) (Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r) := by
    intro x hx1 hx2 v hv
    have hfv : AnalyticAt ℂ f (x, v) :=
      hf (x, v) (hbound x hx1 hx2 v (mem_ball_zero_iff.mp hv)).1
    have hφ : AnalyticAt ℂ (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => (x, w)) v :=
      AnalyticAt.prod analyticAt_const analyticAt_id
    exact AnalyticAt.comp (g := f) (f := fun w : (ℂ × ℂ) × MixedCoefficientPoint S => (x, w)) hfv hφ
  -- The origin jet is holomorphic in the small arguments: pull the parameter analyticity back by `x ↦ (x, 0)`.
  have hanal : ∀ x : (Fin p → ℂ) × ComplexSpace n, x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
      AnalyticAt ℂ (fun x : (Fin p → ℂ) × ComplexSpace n =>
        mixedOutputJet C (fun v => f (x, v)) word 0) x := by
    intro x hx1 hx2
    have h0 : (x, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) ∈ V :=
      (hbound x hx1 hx2 0 (by rw [norm_zero]; exact hr)).1
    have hφ : AnalyticAt ℂ (fun z : (Fin p → ℂ) × ComplexSpace n =>
        (z, (0 : (ℂ × ℂ) × MixedCoefficientPoint S))) x :=
      AnalyticAt.prod analyticAt_id analyticAt_const
    exact AnalyticAt.comp
      (g := fun q : ((Fin p → ℂ) × ComplexSpace n) × ((ℂ × ℂ) × MixedCoefficientPoint S) =>
        mixedOutputJet C (fun v => f (q.1, v)) word q.2)
      (f := fun z : (Fin p → ℂ) × ComplexSpace n => (z, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)))
      (hparam (x, 0) h0) hφ
  -- The Cauchy bound on the origin jet, from the slice bound.
  have hbd : ∀ x : (Fin p → ℂ) × ComplexSpace n, x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
      ‖mixedOutputJet C (fun v => f (x, v)) word 0‖ ≤ K₀ * M / r ^ word.length := by
    intro x hx1 hx2
    exact hjet (fun v => f (x, v)) r M hr (hslice x hx1 hx2)
      (fun v hv => (hbound x hx1 hx2 v (mem_ball_zero_iff.mp hv)).2)
  have key := smallTaylorCoeff_norm_le_polydisc
    (f := fun x : (Fin p → ℂ) × ComplexSpace n => mixedOutputJet C (fun v => f (x, v)) word 0)
    (c := y) (ρ := r) (M := K₀ * M / r ^ word.length) hr
    (fun x hx1 hx2 => ⟨hanal x hx1 hx2, hbd x hx1 hx2⟩) β
  refine key.trans (le_of_eq ?_)
  rw [pow_add, div_div]

end Hilbert16.MixedLayers
