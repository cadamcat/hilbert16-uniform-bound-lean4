import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogJacobian
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.PhysicalStateRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Exact branches of the logarithmic action cut equations

The physical endpoint inequalities select the original positive inverse.
All equations hold on an open set of the full old independent arguments.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem original_action_log_tie {x : Space a} (hx : x ∈ K.domain) {u : ℝ} (hu : 0 ≤ u) :
    additiveBActionPoint C x u + (C.layout x).2.2.1 * (C.layout x).1 *
      (Real.log (additiveBActionPoint C x u) - Real.log (C.layout x).1) = (C.layout x).1 + u := by
  have hm := additiveB_admitted_action_ratio C hx
  have hp := (additiveB_action_point_spec _ _ u hm.1 hm.2.1 hu).2
  change action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x u) = _ at hp
  simpa only [action, Real.log_div (action_point_positive C hx hu).ne' hm.1.ne'] using hp

theorem cutLogBranch_tied (k : ℕ) (T : ℝ) (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) :
    cutLogEquation (C.layout x).1 (C.layout x).2.1 ((C.layout x).2.2.1 * (C.layout x).1)
      (cutActions k T (additiveBActionLength C x)) (additiveBActionLength C x / k - T)
      (cutLogBranch C k T x) = 0 := by
  have hm := additiveB_admitted_action_ratio C hx.1
  have hQ : 0 < (C.layout x).2.1 := by
    have h := ((C.admitted _).mp hx.1).2.1
    change 4 * (C.layout x).1 < (C.layout x).2.1 at h
    linarith only [h, hm.1]
  have hw (j : Fin 4) := action_point_positive C hx.1 (cutActions_positive C hT hx j).le
  have hw₀ : 0 < additiveBActionPoint C x T := hw 0
  have hw₁ : 0 < additiveBActionPoint C x (additiveBActionLength C x / k) := hw 1
  have hw₂ : 0 < additiveBActionPoint C x (additiveBActionLength C x - T) := hw 2
  have hw₃ : 0 < additiveBActionPoint C x (additiveBActionLength C x) := hw 3
  have ht (j : Fin 4) := original_action_log_tie C hx.1 (cutActions_positive C hT hx j).le
  have hR : 0 < additiveBActionPoint C x T + additiveBActionLength C x / k - T := by
    have hp := hw 0
    change 0 < additiveBActionPoint C x T at hp
    linarith only [hp, hx.2.1]
  ext j
  fin_cases j
  · exact sub_eq_zero.mpr (Real.exp_log hm.1)
  · exact sub_eq_zero.mpr (Real.exp_log hQ)
  · change Real.exp (Real.log (additiveBActionPoint C x T)) + _ - _ = 0
    rw [Real.exp_log hw₀]
    exact sub_eq_zero.mpr (ht 0)
  · change Real.exp (Real.log (additiveBActionPoint C x (additiveBActionLength C x / k))) + _ - _ = 0
    rw [Real.exp_log hw₁]
    exact sub_eq_zero.mpr (ht 1)
  · change Real.exp (Real.log (additiveBActionPoint C x (additiveBActionLength C x - T))) + _ - _ = 0
    rw [Real.exp_log hw₂]
    exact sub_eq_zero.mpr (ht 2)
  · change Real.exp (Real.log (additiveBActionPoint C x (additiveBActionLength C x))) + _ - _ = 0
    rw [Real.exp_log hw₃]
    exact sub_eq_zero.mpr (ht 3)
  · change Real.exp (Real.log (additiveBActionPoint C x T + additiveBActionLength C x / k - T)) -
      Real.exp (Real.log (additiveBActionPoint C x T)) - _ = 0
    rw [Real.exp_log hR, Real.exp_log hw₀]
    ring

/-- The open physical guards determine the actual inverse action roots,
including the branch of the reanchored action endpoint. -/
theorem cutLogBranch_unique (k : ℕ) (T : ℝ) (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (y : Space 7)
    (hguard : ∀ j : Fin 4, (C.layout x).1 < Real.exp (y (![2, 3, 4, 5] j)))
    (hz : cutLogEquation (C.layout x).1 (C.layout x).2.1 ((C.layout x).2.2.1 * (C.layout x).1)
      (cutActions k T (additiveBActionLength C x)) (additiveBActionLength C x / k - T) y = 0) :
    y = cutLogBranch C k T x := by
  have hm := additiveB_admitted_action_ratio C hx.1
  have he₀ : Real.exp (y 0) = (C.layout x).1 := sub_eq_zero.mp (congrFun hz 0)
  have he₁ : Real.exp (y 1) = (C.layout x).2.1 := sub_eq_zero.mp (congrFun hz 1)
  have hy₀ : y 0 = Real.log (C.layout x).1 := by rw [← he₀, Real.log_exp]
  have hy₁ : y 1 = Real.log (C.layout x).2.1 := by rw [← he₁, Real.log_exp]
  have ht (j : Fin 4) : Real.exp (y (![2, 3, 4, 5] j)) +
      (C.layout x).2.2.1 * (C.layout x).1 * (y (![2, 3, 4, 5] j) - y 0) =
        (C.layout x).1 + cutActions k T (additiveBActionLength C x) j := by
    fin_cases j
    · exact sub_eq_zero.mp (congrFun hz 2)
    · exact sub_eq_zero.mp (congrFun hz 3)
    · exact sub_eq_zero.mp (congrFun hz 4)
    · exact sub_eq_zero.mp (congrFun hz 5)
  have ha (j : Fin 4) : action (C.layout x).1 (C.layout x).2.2.1
      (Real.exp (y (![2, 3, 4, 5] j))) = (C.layout x).1 + cutActions k T (additiveBActionLength C x) j := by
    simpa only [action, Real.log_div (Real.exp_ne_zero _) hm.1.ne', Real.log_exp, ← hy₀] using ht j
  have hp (j : Fin 4) : y (![2, 3, 4, 5] j) =
      Real.log (additiveBActionPoint C x (cutActions k T (additiveBActionLength C x) j)) := by
    have hi := original_physical_action_inverse C hx.1 (hguard j).le
    rw [ha j, add_sub_cancel_left] at hi
    rw [hi, Real.log_exp]
  have he₆ := congrFun hz 6
  change Real.exp (y 6) - Real.exp (y 2) - (additiveBActionLength C x / k - T) = 0 at he₆
  have he₂ : Real.exp (y 2) = additiveBActionPoint C x T := by
    have hp₀ : y 2 = Real.log (additiveBActionPoint C x T) := hp 0
    rw [hp₀, Real.exp_log (action_point_positive C hx.1 hT.le)]
  have heR : Real.exp (y 6) = additiveBActionPoint C x T + additiveBActionLength C x / k - T := by
    rw [he₂] at he₆
    linarith only [he₆]
  ext j
  fin_cases j
  · exact hy₀
  · exact hy₁
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 3
  · change y 6 = Real.log (additiveBActionPoint C x T + additiveBActionLength C x / k - T)
    rw [← heR, Real.log_exp]

theorem cutLogBranch_regular (k : ℕ) (T : ℝ) (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) :
    Function.Bijective (fderiv ℝ
      (cutLogEquation (C.layout x).1 (C.layout x).2.1 ((C.layout x).2.2.1 * (C.layout x).1)
        (cutActions k T (additiveBActionLength C x)) (additiveBActionLength C x / k - T))
      (cutLogBranch C k T x)) := by
  have hm := additiveB_admitted_action_ratio C hx.1
  have hw (j : Fin 4) := action_point_positive C hx.1 (cutActions_positive C hT hx j).le
  have hw₀ : 0 < additiveBActionPoint C x T := hw 0
  have hw₁ : 0 < additiveBActionPoint C x (additiveBActionLength C x / k) := hw 1
  have hw₂ : 0 < additiveBActionPoint C x (additiveBActionLength C x - T) := hw 2
  have hw₃ : 0 < additiveBActionPoint C x (additiveBActionLength C x) := hw 3
  have hs (j : Fin 4) : 0 < additiveBActionPoint C x (cutActions k T (additiveBActionLength C x) j) +
      (C.layout x).2.2.1 * (C.layout x).1 := by
    have hp := (additiveB_action_point_spec _ _ _ hm.1 hm.2.1 (cutActions_positive C hT hx j).le).1
    change (C.layout x).1 ≤ additiveBActionPoint C x (cutActions k T (additiveBActionLength C x) j) at hp
    have hd := (abs_lt.mp hm.2.1).1
    nlinarith only [hp, hd, hm.1]
  rw [(cutLogEquation_hasFDerivAt _ _ _ _ _ _).fderiv]
  apply cutLogJacobian_bijective
  · exact Real.exp_ne_zero _
  · exact Real.exp_ne_zero _
  · change Real.exp (Real.log (additiveBActionPoint C x T)) + _ ≠ 0
    rw [Real.exp_log hw₀]
    exact (hs 0).ne'
  · change Real.exp (Real.log (additiveBActionPoint C x (additiveBActionLength C x / k))) + _ ≠ 0
    rw [Real.exp_log hw₁]
    exact (hs 1).ne'
  · change Real.exp (Real.log (additiveBActionPoint C x (additiveBActionLength C x - T))) + _ ≠ 0
    rw [Real.exp_log hw₂]
    exact (hs 2).ne'
  · change Real.exp (Real.log (additiveBActionPoint C x (additiveBActionLength C x))) + _ ≠ 0
    rw [Real.exp_log hw₃]
    exact (hs 3).ne'
  · exact Real.exp_ne_zero _

end Hilbert16.RawPackets.AdditiveBActionNormalization
