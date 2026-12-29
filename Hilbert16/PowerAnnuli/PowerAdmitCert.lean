import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.Blueprint.Elimination.OneRateLibraries.OneRateStableRetestableLibrary
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateLayerNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateLayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateStableNormalization
import Hilbert16.Blueprint.Pending.AdditiveBExplicitFamily
import Hilbert16.TerminalModels.BoundedActionPhysicalField
import Hilbert16.Blueprint.Elimination.OneRateLibraries.OneRateLayerRetestableLibrary
/-!
# Trivial additive certificate: endpoint

The certificate's outer endpoint solves the action equation above `q` on
the admitted box, via the normalized bounded-action time. Existence and
the equation replay the solver with layout projections; analyticity and
the assembly follow.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination
open Hilbert16.TerminalModels
open Set

variable (s e h p : ℕ)

/-- Certificate outer endpoint from layout components. -/
def certOuterEndpoint
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) : ℝ :=
  layClock s e h p x * boundedActionTime
    (layAction s e h p x,
      (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1

/-- The defined endpoint lies above `q` and solves the action equation. -/
theorem certOuterEndpoint_spec
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hq : 1 < layClock s e h p x)
    (hQ : 4 * layClock s e h p x < layOuter s e h p x)
    (hδ : |layAction s e h p x| < 1 / 4) :
    layClock s e h p x < certOuterEndpoint s e h p x ∧
      action (layClock s e h p x) (layAction s e h p x)
        (certOuterEndpoint s e h p x) = layOuter s e h p x := by
  have hq0 : 0 < layClock s e h p x := by linarith
  have hQq : 0 < (layOuter s e h p x - layClock s e h p x) / layClock s e h p x := by
    apply div_pos _ hq0
    linarith
  have hu : 3 / 4 < 1 + (layOuter s e h p x - layClock s e h p x) / layClock s e h p x * 1 := by
    have hQQ : 4 < layOuter s e h p x / layClock s e h p x := by
      rw [lt_div_iff₀ hq0]
      linarith
    have hQM : 1 + (layOuter s e h p x - layClock s e h p x) / layClock s e h p x * 1 =
        layOuter s e h p x / layClock s e h p x := by
      field_simp
      ring
    rw [hQM]
    linarith
  obtain ⟨-, hyeq, -⟩ := boundedActionTime_spec (layAction s e h p x)
    ((layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 hδ hu
  have hy1 : 1 ≤ boundedActionTime (layAction s e h p x,
      (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 :=
    boundedActionTime_ge_one _ _ _ hδ hQq.le zero_le_one
  have hyne1 : boundedActionTime (layAction s e h p x,
      (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 ≠ 1 := by
    intro h1
    rw [h1] at hyeq
    simp only [Real.log_one, mul_zero, add_zero] at hyeq
    have hM0 : (layOuter s e h p x - layClock s e h p x) / layClock s e h p x * 1 = 0 := by
      linarith
    have hM00 : (layOuter s e h p x - layClock s e h p x) / layClock s e h p x = 0 := by
      linarith
    rw [hM00] at hQq
    exact lt_irrefl 0 hQq
  have hygt : 1 < boundedActionTime (layAction s e h p x,
      (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 :=
    lt_of_le_of_ne hy1 (Ne.symm hyne1)
  have hdef : certOuterEndpoint s e h p x = layClock s e h p x *
      boundedActionTime (layAction s e h p x,
        (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hdef]
    nlinarith [hq0, hygt]
  · rw [hdef]
    show layClock s e h p x * boundedActionTime (layAction s e h p x,
        (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 +
        layAction s e h p x * layClock s e h p x *
          Real.log (layClock s e h p x * boundedActionTime (layAction s e h p x,
            (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 /
            layClock s e h p x) = layOuter s e h p x
    have hqy : layClock s e h p x * boundedActionTime (layAction s e h p x,
        (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 /
        layClock s e h p x =
        boundedActionTime (layAction s e h p x,
          (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 :=
      mul_div_cancel_left₀ _ hq0.ne'
    rw [hqy]
    have hfactor : layClock s e h p x * boundedActionTime (layAction s e h p x,
        (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 +
        layAction s e h p x * layClock s e h p x *
          Real.log (boundedActionTime (layAction s e h p x,
            (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1) =
        layClock s e h p x * (boundedActionTime (layAction s e h p x,
          (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1 +
          layAction s e h p x * Real.log (boundedActionTime (layAction s e h p x,
            (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1)) := by
      ring
    rw [hfactor, hyeq]
    have hQq : layClock s e h p x *
        (1 + (layOuter s e h p x - layClock s e h p x) / layClock s e h p x * 1) =
        layOuter s e h p x := by
      field_simp
      ring
    exact hQq

/-- The defined endpoint is analytic on the box. -/
theorem certOuterEndpoint_analytic (threshold amplitude : ℝ)
    (hthr : 0 < threshold) (hamp4 : amplitude ≤ 1 / 4)
    (inputRadius parameterSlack stateCenter : ℝ) (parameterCenter : Space p) :
    AnalyticOnNhd ℝ (certOuterEndpoint s e h p)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) := by
  intro x hx
  have hq0 : ∀ y ∈ admitBox s e h p threshold amplitude inputRadius parameterSlack
      stateCenter parameterCenter, layClock s e h p y ≠ 0 := by
    intro y hy
    exact ne_of_gt (lt_trans hthr hy.1)
  have hnum : AnalyticOnNhd ℝ (fun x => layOuter s e h p x - layClock s e h p x)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) :=
    (layOuter_analytic s e h p _).sub (layClock_analytic s e h p _)
  have hden : AnalyticOnNhd ℝ (layClock s e h p)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) :=
    layClock_analytic s e h p _
  have hM : AnalyticOnNhd ℝ ((fun x => layOuter s e h p x - layClock s e h p x) /
      layClock s e h p)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) :=
    AnalyticOnNhd.div hnum hden hq0
  have hpairInner : AnalyticOnNhd ℝ (fun x => (layAction s e h p x,
      ((fun x => layOuter s e h p x - layClock s e h p x) / layClock s e h p) x))
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) :=
    (layAction_analytic s e h p _).prod hM
  have hpair : AnalyticOnNhd ℝ (fun x => ((layAction s e h p x,
      ((fun x => layOuter s e h p x - layClock s e h p x) / layClock s e h p) x), (1 : ℝ)))
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) :=
    hpairInner.prod analyticOnNhd_const
  have hmaps : Set.MapsTo (fun x => ((layAction s e h p x,
      ((fun x => layOuter s e h p x - layClock s e h p x) / layClock s e h p) x), (1 : ℝ)))
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) boundedActionTimeDomain := by
    intro y hy
    have hyq : threshold < layClock s e h p y := hy.1
    have hyQ : 4 * layClock s e h p y < layOuter s e h p y := hy.2.1
    have hyd : |layAction s e h p y| < amplitude := hy.2.2.1
    have hyqpos : 0 < layClock s e h p y := lt_trans hthr hyq
    have hMnn : 0 ≤ (layOuter s e h p y - layClock s e h p y) / layClock s e h p y := by
      apply div_nonneg _ hyqpos.le
      linarith
    have h1 : |layAction s e h p y| < 1 / 4 := lt_of_lt_of_le hyd hamp4
    have h2 : 3 / 4 < 1 + (layOuter s e h p y - layClock s e h p y) /
        layClock s e h p y * 1 := by
      linarith [hMnn]
    exact ⟨h1, h2⟩
  have hBAT : AnalyticOnNhd ℝ ((fun w : (ℝ × ℝ) × ℝ => boundedActionTime w.1 w.2) ∘
      (fun x => ((layAction s e h p x,
        ((fun x => layOuter s e h p x - layClock s e h p x) / layClock s e h p) x), (1 : ℝ))))
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) :=
    analyticOnNhd_boundedActionTime.comp hpair hmaps
  have hBATx : AnalyticAt ℝ (fun x => boundedActionTime (layAction s e h p x,
      (layOuter s e h p x - layClock s e h p x) / layClock s e h p x) 1) x :=
    hBAT x hx
  exact (layClock_analytic s e h p _ x hx).mul hBATx

end Hilbert16.PowerAnnuli
