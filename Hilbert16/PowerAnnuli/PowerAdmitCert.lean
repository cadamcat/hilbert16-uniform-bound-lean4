import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBLibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.PowerAnnuli.PowerLibraryChain
import Hilbert16.PowerAnnuli.PowerSpecData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionPhysicalField
import Hilbert16.TerminalModels.BoundedActionTime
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

/-- Trivial additive certificate over a rate split: admitted-box kernel
against the trivial spec, with the solved endpoint. Feeds the frozen
library chain. -/
def trivialAdditiveCertificate (R : AdditiveRateSplit) (p : ℕ) :
    AdditiveBCertificate
      (admitBoxKernel R.slow.count R.left.count R.right.count p 2 (1 / 8) (1 / 2) (1 / 2)
        0 0 (by norm_num) (by norm_num) (by norm_num))
      (additiveBSpecOfSplit R p) where
  kind_eq := rfl
  layout := additiveLayout R.slow.count R.left.count R.right.count p
  threshold := 2
  threshold_large := by norm_num
  amplitude := 1 / 8
  amplitude_positive := by norm_num
  amplitude_small := by
    show (1 / 8 : ℝ) < min 1 (1 / 4)
    norm_num
  inputRadius := 1 / 2
  inputRadius_positive := by norm_num
  inputRadius_small := by
    show (1 / 2 : ℝ) < 1
    norm_num
  parameterSlack := 1 / 2
  parameterSlack_positive := by norm_num
  parameterSlack_small := by
    show (1 / 2 : ℝ) < 1
    norm_num
  outerEndpoint := certOuterEndpoint R.slow.count R.left.count R.right.count p
  endpoint_analytic := by
    have h := certOuterEndpoint_analytic R.slow.count R.left.count R.right.count p
      (2 : ℝ) (1 / 8 : ℝ) (by norm_num) (by norm_num) (1 / 2 : ℝ) (1 / 2 : ℝ) (0 : ℝ)
      (0 : Space p)
    exact h
  endpoint := by
    intro x hx
    simp only [additiveLayout_outer, additiveLayout_action]
    have hq : (2 : ℝ) < layClock R.slow.count R.left.count R.right.count p x := hx.1
    have hQ : 4 * layClock R.slow.count R.left.count R.right.count p x <
        layOuter R.slow.count R.left.count R.right.count p x := hx.2.1
    have hd : |layAction R.slow.count R.left.count R.right.count p x| < 1 / 8 := hx.2.2.1
    have h1 : (1 : ℝ) < layClock R.slow.count R.left.count R.right.count p x := by
      linarith
    have hd4 : |layAction R.slow.count R.left.count R.right.count p x| < 1 / 4 := by
      linarith
    exact certOuterEndpoint_spec R.slow.count R.left.count R.right.count p x h1 hQ hd4
  admitted := by
    intro x
    simp only [additiveLayout_clock, additiveLayout_outer, additiveLayout_action,
      additiveLayout_slow, additiveLayout_left, additiveLayout_right,
      additiveLayout_state, additiveLayout_param]
    exact Iff.rfl
  input_identity := by
    intro x _
    simp only [additiveLayout_state]
    rfl
  trajectory_room := by
    intro x hx t _
    have hz : |layState R.slow.count R.left.count R.right.count p x - 0| < 1 / 2 :=
      hx.2.2.2.2.2.2.1
    show |layState R.slow.count R.left.count R.right.count p x - 0| < 1
    linarith
  field_identity := by
    intro x t z _ _
    have hK : (admitBoxKernel R.slow.count R.left.count R.right.count p 2 (1 / 8)
        (1 / 2) (1 / 2) 0 0 (by norm_num) (by norm_num) (by norm_num)).field
        (x, t, z) = 0 := rfl
    rw [hK]
    simp only [additiveBSpecOfSplit, zeroAnalyticField,
      Hilbert16.Blueprint.BoundedAnalyticField.realValue, Complex.zero_re, mul_zero]

/-- The admitted-box kernel has a uniform state room (its state domain
is everything). Feeds primitive certificates alongside the library. -/
theorem admitBoxKernel_stateRoom (R : AdditiveRateSplit) (p : ℕ) :
    UniformKernelStateRoom
      (admitBoxKernel R.slow.count R.left.count R.right.count p 2 (1 / 8) (1 / 2)
        (1 / 2) 0 0 (by norm_num) (by norm_num) (by norm_num)) :=
  ⟨1, one_pos, fun _ _ _ _ _ _ => Set.mem_univ _⟩

/-- Primitive certificate from a rate split, conditional on library
compatibility (whose size bounds live behind the frozen chain). Packages
the chain, the trivial certificate and the state room for letters. -/
theorem trivialPrimitiveCertificate (R : AdditiveRateSplit) (p : ℕ) :
    ∃ (T : AdditiveBResidualTransformation (additiveBSpecOfSplit R p))
      (A : AdditiveBSlowCoefficientLibrary T)
      (P : AdditiveBCommonPrimitives A)
      (B : AdditiveBLibrarySize P),
      B.Compatible (trivialAdditiveCertificate R p) →
        Nonempty (TerminalKernelCertificate
          (admitBoxKernel R.slow.count R.left.count R.right.count p 2 (1 / 8) (1 / 2)
            (1 / 2) 0 0 (by norm_num) (by norm_num) (by norm_num))) := by
  obtain ⟨T, A, P, B, hB⟩ := additiveB_library_of_spec (additiveBSpecOfSplit R p)
  exact ⟨T, A, P, B, fun hC => (hB _ _ _ hC).elim (fun lib =>
    ⟨TerminalKernelCertificate.primitive _ lib (admitBoxKernel_stateRoom R p)⟩)⟩

end Hilbert16.PowerAnnuli

#print axioms Hilbert16.PowerAnnuli.certOuterEndpoint_spec
#print axioms Hilbert16.PowerAnnuli.certOuterEndpoint_analytic
#print axioms Hilbert16.PowerAnnuli.trivialAdditiveCertificate
#print axioms Hilbert16.PowerAnnuli.admitBoxKernel_stateRoom
#print axioms Hilbert16.PowerAnnuli.trivialPrimitiveCertificate
