import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ArgumentAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockJacobian
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.PhysicalFlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # The original branch of the scalar action-clock equations

All physical points and both action cuts depend on the full independent
old arguments. Strict physical guards select their original inverse roots.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def largeInnerClockCuts (c : ℝ) (x : Space a) : Space 2 :=
  ![multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c,
    multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c]

def largeInnerClockActions (c T : ℝ) (x : Space a) : Space 4 :=
  ![T, largeInnerClockCuts C c x 1, additiveBActionLength C x - T, additiveBActionLength C x]

theorem largeInnerClockActions_positive {c T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 4) :
    0 < largeInnerClockActions C c T x j := by
  have h₁ : 0 < largeInnerClockCuts C c x 1 := hT.trans (hx.2.1.trans hx.2.2.1)
  have h₂ : 0 < additiveBActionLength C x - T := h₁.trans hx.2.2.2
  have h₃ : 0 < additiveBActionLength C x := by linarith only [h₂, hT]
  fin_cases j <;> assumption

theorem largeInnerClockActions_analytic (c T : ℝ) (x : Space a) (j : Fin 4) :
    AnalyticAt ℝ (fun y => largeInnerClockActions C c T y j) x := by
  fin_cases j
  · exact analyticAt_const
  · exact multiplicativeRightCut_analytic C c x
  · exact (largeInnerActionLength_analytic C x).sub analyticAt_const
  · exact largeInnerActionLength_analytic C x

def largeInnerClockBranch (c T : ℝ) (x : Space a) : Space 8 :=
  ![largeInnerClockCuts C c x 0, largeInnerClockCuts C c x 1,
    Real.log (C.layout x).1, Real.log (C.layout x).2.1,
    Real.log (additiveBActionPoint C x T),
    Real.log (additiveBActionPoint C x (largeInnerClockCuts C c x 1)),
    Real.log (additiveBActionPoint C x (additiveBActionLength C x - T)),
    Real.log (additiveBActionPoint C x (additiveBActionLength C x))]

theorem largeInnerClockBranch_analytic (c T : ℝ) (hT : 0 < T) :
    AnalyticOnNhd ℝ (largeInnerClockBranch C c T) (fivePieceClockDomain C c T) := by
  intro x hx
  have hm := additiveB_admitted_action_ratio C hx.1
  have hQ : 0 < (C.layout x).2.1 := by
    have hb := (lt_div_iff₀ hm.1).mp hm.2.2
    linarith only [hb, hm.1]
  have ha (j : Fin 4) := action_point_analytic C hx.1
    (largeInnerClockActions_analytic C c T x j) (largeInnerClockActions_positive C hT hx j).le
  have hp (j : Fin 4) := action_point_positive C hx.1 (largeInnerClockActions_positive C hT hx j).le
  apply AnalyticAt.pi
  intro j
  fin_cases j
  · exact multiplicativeLeftCut_analytic C c x
  · exact multiplicativeRightCut_analytic C c x
  · exact (analyticAt_log hm.1).comp (f := fun y : Space a => (C.layout y).1) ((innerMap C).analyticAt x)
  · exact (analyticAt_log hQ).comp (f := fun y : Space a => (C.layout y).2.1) ((outerMap C).analyticAt x)
  · exact (analyticAt_log (hp 0)).comp
      (f := fun y : Space a => additiveBActionPoint C y (T)) (ha 0)
  · exact (analyticAt_log (hp 1)).comp
      (f := fun y : Space a => additiveBActionPoint C y (largeInnerClockCuts C c y 1)) (ha 1)
  · exact (analyticAt_log (hp 2)).comp
      (f := fun y : Space a => additiveBActionPoint C y (additiveBActionLength C y - T)) (ha 2)
  · exact (analyticAt_log (hp 3)).comp
      (f := fun y : Space a => additiveBActionPoint C y (additiveBActionLength C y)) (ha 3)

theorem largeInnerActionLog_tie {x : Space a} (hx : x ∈ K.domain) {u : ℝ} (hu : 0 ≤ u) :
    additiveBActionPoint C x u + (C.layout x).2.2.1 * (C.layout x).1 *
      (Real.log (additiveBActionPoint C x u) - Real.log (C.layout x).1) = (C.layout x).1 + u := by
  have hm := additiveB_admitted_action_ratio C hx
  have hp := (additiveB_action_point_spec _ _ u hm.1 hm.2.1 hu).2
  change action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x u) = _ at hp
  simpa only [action, Real.log_div (action_point_positive C hx hu).ne' hm.1.ne'] using hp

theorem largeInnerActionPoint_strict {x : Space a} (hx : x ∈ K.domain)
    {u : ℝ} (hu : 0 < u) : (C.layout x).1 < additiveBActionPoint C x u := by
  have hm := additiveB_admitted_action_ratio C hx
  have hp := additiveB_action_point_spec _ _ u hm.1 hm.2.1 hu.le
  change (C.layout x).1 ≤ additiveBActionPoint C x u ∧
    action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x u) = _ at hp
  apply lt_of_le_of_ne hp.1
  intro he
  rw [← he] at hp
  have hb : action (C.layout x).1 (C.layout x).2.2.1 (C.layout x).1 = (C.layout x).1 := by
    simp [action, hm.1.ne']
  linarith only [hp.2, hb, hu]

theorem largeInnerClockBranch_tied (c T : ℝ) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) :
    largeInnerClockEquation (C.layout x).1 (C.layout x).2.1
      ((C.layout x).2.2.1 * (C.layout x).1) T (largeInnerClockCuts C c x)
      (largeInnerClockBranch C c T x) = 0 := by
  have hm := additiveB_admitted_action_ratio C hx.1
  have hQ : 0 < (C.layout x).2.1 := by
    have hb := (lt_div_iff₀ hm.1).mp hm.2.2
    linarith only [hb, hm.1]
  have hp (j : Fin 4) := action_point_positive C hx.1 (largeInnerClockActions_positive C hT hx j).le
  have ht (j : Fin 4) := largeInnerActionLog_tie C hx.1 (largeInnerClockActions_positive C hT hx j).le
  ext j
  fin_cases j <;> dsimp only [largeInnerClockBranch, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · simp [largeInnerClockEquation, largeInnerClockBranch]
  · simp [largeInnerClockEquation, largeInnerClockBranch]
  · exact sub_eq_zero.mpr (Real.exp_log hm.1)
  · exact sub_eq_zero.mpr (Real.exp_log hQ)
  · change Real.exp (Real.log (additiveBActionPoint C x T)) + _ - _ = 0
    rw [Real.exp_log (show 0 < additiveBActionPoint C x (T) from hp 0)]
    exact sub_eq_zero.mpr (ht 0)
  · change Real.exp (Real.log (additiveBActionPoint C x (largeInnerClockCuts C c x 1))) + _ - _ = 0
    rw [Real.exp_log (show 0 < additiveBActionPoint C x (largeInnerClockCuts C c x 1) from hp 1)]
    exact sub_eq_zero.mpr (ht 1)
  · change Real.exp (Real.log (additiveBActionPoint C x (additiveBActionLength C x - T))) + _ - _ = 0
    rw [Real.exp_log (show 0 < additiveBActionPoint C x (additiveBActionLength C x - T) from hp 2)]
    have hh : additiveBActionPoint C x (additiveBActionLength C x - T) +
        (C.layout x).2.2.1 * (C.layout x).1 *
          (Real.log (additiveBActionPoint C x (additiveBActionLength C x - T)) -
            Real.log (C.layout x).1) = (C.layout x).1 + (additiveBActionLength C x - T) := ht 2
    change additiveBActionPoint C x (additiveBActionLength C x - T) +
      (C.layout x).2.2.1 * (C.layout x).1 *
        (Real.log (additiveBActionPoint C x (additiveBActionLength C x - T)) -
          Real.log (C.layout x).1) - ((C.layout x).2.1 - T) = 0
    dsimp [additiveBActionLength] at hh ⊢
    linarith only [hh]
  · change Real.exp (Real.log (additiveBActionPoint C x (additiveBActionLength C x))) + _ - _ = 0
    rw [Real.exp_log (show 0 < additiveBActionPoint C x (additiveBActionLength C x) from hp 3)]
    have hh : additiveBActionPoint C x (additiveBActionLength C x) +
        (C.layout x).2.2.1 * (C.layout x).1 *
          (Real.log (additiveBActionPoint C x (additiveBActionLength C x)) -
            Real.log (C.layout x).1) = (C.layout x).1 + additiveBActionLength C x := ht 3
    change additiveBActionPoint C x (additiveBActionLength C x) +
      (C.layout x).2.2.1 * (C.layout x).1 *
        (Real.log (additiveBActionPoint C x (additiveBActionLength C x)) -
          Real.log (C.layout x).1) - (C.layout x).2.1 = 0
    dsimp [additiveBActionLength] at hh ⊢
    linarith only [hh]

theorem largeInnerClockBranch_unique (c T : ℝ) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (y : Space 8)
    (hg : ∀ j : Fin 4, (C.layout x).1 < Real.exp (y (![4, 5, 6, 7] j)))
    (hz : largeInnerClockEquation (C.layout x).1 (C.layout x).2.1
      ((C.layout x).2.2.1 * (C.layout x).1) T (largeInnerClockCuts C c x) y = 0) :
    y = largeInnerClockBranch C c T x := by
  have hm := additiveB_admitted_action_ratio C hx.1
  have hy₀ : y 0 = largeInnerClockCuts C c x 0 := sub_eq_zero.mp (congrFun hz 0)
  have hy₁ : y 1 = largeInnerClockCuts C c x 1 := sub_eq_zero.mp (congrFun hz 1)
  have he₂ : Real.exp (y 2) = (C.layout x).1 := sub_eq_zero.mp (congrFun hz 2)
  have he₃ : Real.exp (y 3) = (C.layout x).2.1 := sub_eq_zero.mp (congrFun hz 3)
  have hy₂ : y 2 = Real.log (C.layout x).1 := by rw [← he₂, Real.log_exp]
  have hy₃ : y 3 = Real.log (C.layout x).2.1 := by rw [← he₃, Real.log_exp]
  have ht (j : Fin 4) : Real.exp (y (![4, 5, 6, 7] j)) +
      (C.layout x).2.2.1 * (C.layout x).1 * (y (![4, 5, 6, 7] j) - y 2) =
        (C.layout x).1 + largeInnerClockActions C c T x j := by
    fin_cases j
    · exact sub_eq_zero.mp (congrFun hz 4)
    · have hh := sub_eq_zero.mp (congrFun hz 5)
      change Real.exp (y 5) + (C.layout x).2.2.1 * (C.layout x).1 * (y 5 - y 2) =
        (C.layout x).1 + y 1 at hh
      change Real.exp (y 5) + (C.layout x).2.2.1 * (C.layout x).1 * (y 5 - y 2) =
        (C.layout x).1 + largeInnerClockCuts C c x 1
      rwa [hy₁] at hh
    · have hh := sub_eq_zero.mp (congrFun hz 6)
      change _ = (C.layout x).2.1 - T at hh
      change _ = (C.layout x).1 + (additiveBActionLength C x - T)
      dsimp [additiveBActionLength]
      linarith only [hh]
    · have hh := sub_eq_zero.mp (congrFun hz 7)
      change _ = (C.layout x).2.1 at hh
      change _ = (C.layout x).1 + additiveBActionLength C x
      dsimp [additiveBActionLength]
      linarith only [hh]
  have hp (j : Fin 4) : y (![4, 5, 6, 7] j) =
      Real.log (additiveBActionPoint C x (largeInnerClockActions C c T x j)) := by
    have ha : action (C.layout x).1 (C.layout x).2.2.1
        (Real.exp (y (![4, 5, 6, 7] j))) = (C.layout x).1 + largeInnerClockActions C c T x j := by
      simpa only [action, Real.log_div (Real.exp_ne_zero _) hm.1.ne', Real.log_exp, ← hy₂] using ht j
    have hi := original_physical_as_action C hx.1 (hg j).le
    rw [ha, add_sub_cancel_left] at hi
    rw [hi, Real.log_exp]
  ext j
  fin_cases j
  · exact hy₀
  · exact hy₁
  · exact hy₂
  · exact hy₃
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 3

theorem largeInnerClockBranch_regular (c T : ℝ) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) :
    Function.Bijective (fderiv ℝ (largeInnerClockEquation (C.layout x).1 (C.layout x).2.1
      ((C.layout x).2.2.1 * (C.layout x).1) T (largeInnerClockCuts C c x))
      (largeInnerClockBranch C c T x)) := by
  have hm := additiveB_admitted_action_ratio C hx.1
  have hp (j : Fin 4) := action_point_positive C hx.1 (largeInnerClockActions_positive C hT hx j).le
  have hs (j : Fin 4) : 0 < additiveBActionPoint C x (largeInnerClockActions C c T x j) +
      (C.layout x).2.2.1 * (C.layout x).1 := by
    have hb := (additiveB_action_point_spec _ _ _ hm.1 hm.2.1
      (largeInnerClockActions_positive C hT hx j).le).1
    change (C.layout x).1 ≤ additiveBActionPoint C x (largeInnerClockActions C c T x j) at hb
    have hd := (abs_lt.mp hm.2.1).1
    nlinarith only [hb, hd, hm.1]
  rw [(largeInnerClockEquation_hasFDerivAt _ _ _ _ _ _).fderiv]
  apply largeInnerClockJacobian_bijective
  · exact Real.exp_ne_zero _
  · exact Real.exp_ne_zero _
  · change Real.exp (Real.log (additiveBActionPoint C x T)) + _ ≠ 0
    rw [Real.exp_log (show 0 < additiveBActionPoint C x (T) from hp 0)]
    exact (hs 0).ne'
  · change Real.exp (Real.log (additiveBActionPoint C x (largeInnerClockCuts C c x 1))) + _ ≠ 0
    rw [Real.exp_log (show 0 < additiveBActionPoint C x (largeInnerClockCuts C c x 1) from hp 1)]
    exact (hs 1).ne'
  · change Real.exp (Real.log (additiveBActionPoint C x (additiveBActionLength C x - T))) + _ ≠ 0
    rw [Real.exp_log (show 0 < additiveBActionPoint C x (additiveBActionLength C x - T) from hp 2)]
    exact (hs 2).ne'
  · change Real.exp (Real.log (additiveBActionPoint C x (additiveBActionLength C x))) + _ ≠ 0
    rw [Real.exp_log (show 0 < additiveBActionPoint C x (additiveBActionLength C x) from hp 3)]
    exact (hs 3).ne'

end Hilbert16.RawPackets.AdditiveBActionNormalization
