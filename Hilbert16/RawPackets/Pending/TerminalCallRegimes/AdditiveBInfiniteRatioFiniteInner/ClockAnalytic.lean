import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceActionPoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Analytic original action cuts on an open independent domain

All cut coordinates depend on the original independent arguments before
any source call or state equation is imposed.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem action_length_analytic (x : Space a) : AnalyticAt ℝ (additiveBActionLength C) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  exact ((analyticAt_fst.comp analyticAt_snd).comp hl).sub (analyticAt_fst.comp hl)

/-- The same positive action inverse is analytic in all old arguments
and in every analytic nonnegative action cut. -/
theorem original_action_point_analytic {x : Space a} (hx : x ∈ K.domain)
    (u : Space a → ℝ) (hu : AnalyticAt ℝ u x) (hun : 0 ≤ u x) :
    AnalyticAt ℝ (fun y => additiveBActionPoint C y (u y)) x := by
  have hm := additiveB_admitted_action_ratio C hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hp : AnalyticAt ℝ (fun y => (((C.layout y).2.2.1, u y / (C.layout y).1), (1 : ℝ))) x :=
    (hd.prod (hu.div hq hm.1.ne')).prod analyticAt_const
  have ht : (((C.layout x).2.2.1, u x / (C.layout x).1), (1 : ℝ)) ∈
      boundedActionTimeDomain := by
    change |(C.layout x).2.2.1| < 1 / 4 ∧ 3 / 4 < 1 + u x / (C.layout x).1 * 1
    exact ⟨hm.2.1, by have hn := div_nonneg hun hm.1.le; linarith only [hn]⟩
  exact hq.mul ((analyticOnNhd_boundedActionTime _ ht).comp
    (f := fun y : Space a => (((C.layout y).2.2.1, u y / (C.layout y).1), (1 : ℝ))) hp)

def cutActions (k : ℕ) (T L : ℝ) : Space 4 := ![T, L / k, L - T, L]

def cutDomain (k : ℕ) (T : ℝ) : Set (Space a) :=
  {x | x ∈ K.domain ∧ T < additiveBActionLength C x / k ∧
    additiveBActionLength C x / k < additiveBActionLength C x - T}

theorem cutDomain_open (k : ℕ) (T : ℝ) : IsOpen (cutDomain C k T) := by
  have hL : Continuous (additiveBActionLength C) :=
    continuous_iff_continuousAt.mpr fun x => (action_length_analytic C x).continuousAt
  exact K.domain_open.inter ((isOpen_lt continuous_const (hL.div_const _)).inter
    (isOpen_lt (hL.div_const _) (hL.sub continuous_const)))

theorem cutActions_positive {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (j : Fin 4) :
    0 < cutActions k T (additiveBActionLength C x) j := by
  have h₁ := hT.trans hx.2.1
  have h₂ := h₁.trans hx.2.2
  have h₃ : 0 < additiveBActionLength C x := by linarith only [h₂, hT]
  fin_cases j <;> assumption

theorem cutActions_analytic (k : ℕ) (T : ℝ) (x : Space a) (j : Fin 4) :
    AnalyticAt ℝ (fun y => cutActions k T (additiveBActionLength C y) j) x := by
  fin_cases j
  · exact analyticAt_const
  · exact (action_length_analytic C x).div_const
  · exact (action_length_analytic C x).sub analyticAt_const
  · exact action_length_analytic C x

def cutLogBranch (k : ℕ) (T : ℝ) (x : Space a) : Space 7 :=
  let w := fun j => additiveBActionPoint C x (cutActions k T (additiveBActionLength C x) j)
  ![Real.log (C.layout x).1, Real.log (C.layout x).2.1,
    Real.log (w 0), Real.log (w 1), Real.log (w 2), Real.log (w 3),
    Real.log (w 0 + additiveBActionLength C x / k - T)]

theorem cutLogBranch_analytic (k : ℕ) (T : ℝ) (hT : 0 < T) :
    AnalyticOnNhd ℝ (cutLogBranch C k T) (cutDomain C k T) := by
  intro x hx
  have hm := additiveB_admitted_action_ratio C hx.1
  have hQ : 0 < (C.layout x).2.1 := by
    have h := ((C.admitted _).mp hx.1).2.1
    change 4 * (C.layout x).1 < (C.layout x).2.1 at h
    linarith only [h, hm.1]
  have hw (j : Fin 4) := action_point_positive C hx.1 (cutActions_positive C hT hx j).le
  have ha (j : Fin 4) := original_action_point_analytic C hx.1
    (fun y => cutActions k T (additiveBActionLength C y) j)
    (cutActions_analytic C k T x j) (cutActions_positive C hT hx j).le
  have hR : 0 < additiveBActionPoint C x T + additiveBActionLength C x / k - T := by
    have hp := hw 0
    change 0 < additiveBActionPoint C x T at hp
    linarith only [hp, hx.2.1]
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  apply AnalyticAt.pi
  intro j
  fin_cases j
  · exact (analyticAt_log hm.1).comp (f := fun y : Space a => (C.layout y).1)
      (analyticAt_fst.comp hl)
  · exact (analyticAt_log hQ).comp (f := fun y : Space a => (C.layout y).2.1)
      ((analyticAt_fst.comp analyticAt_snd).comp hl)
  · exact (analyticAt_log (hw 0)).comp
      (f := fun y : Space a => additiveBActionPoint C y T) (ha 0)
  · exact (analyticAt_log (hw 1)).comp
      (f := fun y : Space a => additiveBActionPoint C y (additiveBActionLength C y / k)) (ha 1)
  · exact (analyticAt_log (hw 2)).comp
      (f := fun y : Space a => additiveBActionPoint C y (additiveBActionLength C y - T)) (ha 2)
  · exact (analyticAt_log (hw 3)).comp
      (f := fun y : Space a => additiveBActionPoint C y (additiveBActionLength C y)) (ha 3)
  · exact (analyticAt_log hR).comp
      (f := fun y : Space a => additiveBActionPoint C y T + additiveBActionLength C y / k - T)
      (((ha 0).add ((action_length_analytic C x).div_const)).sub analyticAt_const)

end Hilbert16.RawPackets.AdditiveBActionNormalization
