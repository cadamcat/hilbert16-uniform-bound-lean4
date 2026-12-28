import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.DriftAnalytic
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Regularity of the reduced drift field
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- The reduced drift is analytic in the slow point, the bounded arguments and
the inverse clock on the normalization box.  Hence, after inserting the fixed
slow time `σ ∈ [0,1]`, the parameter coordinate and the input state, and after
multiplying by the coordinate `Q`, it is holomorphic in the reduced variables
on the doubled state and parameter box.  Inserting a real slow time as well
gives a jointly continuous function: the time interval sits strictly inside
the time interval of the normalization box, and analyticity implies continuity.
-/
/-- The reduced drift field, as a function of the reduced variables, the bounded arguments and the state, is holomorphic at each slow time of the unit interval and jointly continuous in slow time. -/
theorem reducedDriftField_regular {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) :
    (∀ σ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        x.1.1.2.1 * chargeDrift N K J x.1.2 ((σ : ℂ), x.2, x.1.2.2.2.2) x.1.1.1 x.1.1.2.2)
      {x | ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius ∧
        ‖x.2 - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius}) ∧
    ContinuousOn (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℝ × ℂ =>
        x.1.1.2.1 * chargeDrift N K J x.1.2 ((x.2.1 : ℂ), x.2.2, x.1.2.2.2.2) x.1.1.1 x.1.1.2.2)
      {x | ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius ∧
        x.2.1 ∈ Icc (0 : ℝ) 1 ∧ ‖x.2.2 - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius} := by
  constructor
  · intro σ hσ
    set U : Set (((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ) :=
      {x | ‖x.1.2.2.2.2 - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius ∧
          ‖x.2 - (S.base.stateCenter : ℂ)‖ < 2 * N.stateRadius}
    have hA := analyticOnNhd_chargeDrift (S := S) (R := R) N K J
    have hΦ : AnalyticOnNhd ℂ (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        (((σ : ℂ), x.2, x.1.2.2.2.2), x.1.2, x.1.1.1, x.1.1.2.2)) U := by
      intro x _
      have hσ' : AnalyticAt ℂ
          (fun _ : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => (σ : ℂ)) x := analyticAt_const
      have hstate : AnalyticAt ℂ
          (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.2) x := analyticAt_snd
      have hparam : AnalyticAt ℂ
          (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.2.2.2.2) x :=
        analyticAt_snd.comp (analyticAt_snd.comp
          (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)))
      have hslow : AnalyticAt ℂ
          (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
            ((σ : ℂ), y.2, y.1.2.2.2.2)) x := hσ'.prod (hstate.prod hparam)
      have hw : AnalyticAt ℂ
          (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.2) x :=
        analyticAt_snd.comp analyticAt_fst
      have hζ : AnalyticAt ℂ
          (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.1.1) x :=
        analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
      have hh : AnalyticAt ℂ
          (fun y : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ => y.1.1.2.2) x :=
        analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst))
      exact hslow.prod (hw.prod (hζ.prod hh))
    have hmap : MapsTo (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        (((σ : ℂ), x.2, x.1.2.2.2.2), x.1.2, x.1.1.1, x.1.1.2.2)) U
        (oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
          (4 * N.stateRadius) (4 * N.parameterRadius) ×ˢ Set.univ) := by
      rintro x ⟨hp, hs⟩
      refine ⟨⟨⟨σ, hσ, ?_⟩, ?_, ?_⟩, trivial⟩
      · simp only [sub_self, norm_zero]
        have := N.time_positive
        linarith
      · have := N.state_positive; linarith
      · have := N.parameter_positive; linarith
    have hcomp := hA.comp hΦ hmap
    have hQ : AnalyticOnNhd ℂ (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℂ =>
        x.1.1.2.1) U := fun _ _ =>
      analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst))
    exact hQ.mul hcomp
  · intro x hx
    rcases hx with ⟨hp, ht, hs⟩
    let Φ : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℝ × ℂ →
        OneRatePoint S.ordinaryDimension × LayerBoundedPoint S × ℂ × ℂ :=
      fun x => (((x.2.1 : ℂ), x.2.2, x.1.2.2.2.2), x.1.2, x.1.1.1, x.1.1.2.2)
    have hΦ : ContinuousAt Φ x := by
      dsimp [Φ]
      fun_prop
    have hbox : Φ x ∈
        oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
          (4 * N.stateRadius) (4 * N.parameterRadius) ×ˢ Set.univ := by
      simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, oneRateBox, Φ]
      refine ⟨⟨x.2.1, ht, ?_⟩, ?_, ?_⟩
      · simp only [sub_self, norm_zero]
        have := N.time_positive
        linarith
      · have := N.state_positive; linarith
      · have := N.parameter_positive; linarith
    have hcontg : ContinuousAt
        (fun z : OneRatePoint S.ordinaryDimension × LayerBoundedPoint S × ℂ × ℂ =>
          chargeDrift N K J z.2.1 z.1 z.2.2.1 z.2.2.2)
        (((x.2.1 : ℂ), x.2.2, x.1.2.2.2.2), x.1.2, x.1.1.1, x.1.1.2.2) :=
      (analyticOnNhd_chargeDrift (S := S) (R := R) N K J _ hbox).continuousAt
    have hcomp : ContinuousAt (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℝ × ℂ =>
        chargeDrift N K J x.1.2 ((x.2.1 : ℂ), x.2.2, x.1.2.2.2.2) x.1.1.1 x.1.1.2.2) x :=
      hcontg.comp (f := Φ) hΦ
    have hQ : ContinuousAt (fun x : ((ℂ × ℂ × ℂ) × LayerBoundedPoint S) × ℝ × ℂ =>
        x.1.1.2.1) x := by fun_prop
    exact (hQ.mul hcomp).continuousWithinAt

end Hilbert16.OneRateLayers
