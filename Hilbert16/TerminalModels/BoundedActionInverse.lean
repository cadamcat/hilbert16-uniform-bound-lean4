import Hilbert16.Flows.AnalyticReturn
import Hilbert16.Rotation.ParameterImplicit
import Hilbert16.TerminalModels.BoundedActionRoot
/-! # A joint analytic positive inverse for the bounded-action equation -/

noncomputable section

namespace Hilbert16.TerminalModels

open Filter Set
open scoped Topology

def boundedActionDomain : Set (ℝ × ℝ) := {p | |p.1| < 1 / 4 ∧ 3 / 4 < p.2}

theorem boundedActionDomain_open : IsOpen boundedActionDomain :=
  (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_const continuous_snd)

def boundedActionLogCoordinate (p : ℝ × ℝ) : ℝ := boundedLogActionRoot p.1 p.2

def boundedActionCoordinate (p : ℝ × ℝ) : ℝ := Real.exp (boundedActionLogCoordinate p)

/-- The canonical branch is jointly analytic on a fixed open independent
domain. The implicit-function germ agrees with that SAME canonical branch
by uniqueness; no new branch is selected at a nearby point.
Source: 10-terminal.tex:333–347. -/
theorem analyticAt_boundedActionLogCoordinate (p : ℝ × ℝ) (hp : p ∈ boundedActionDomain) :
    AnalyticAt ℝ boundedActionLogCoordinate p := by
  let t₀ := boundedActionLogCoordinate p
  have hspec : -Real.log 2 < t₀ ∧ boundedLogAction p.1 t₀ = p.2 :=
    boundedLogActionRoot_spec p.1 p.2 hp.1 hp.2
  let q : (ℝ × ℝ) × ℝ → ℝ := fun w => Real.exp w.2 + w.1.1 * w.2 - w.1.2
  have hparam : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ => w.1) (p, t₀) := analyticAt_fst
  have hdelta : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ => w.1.1) (p, t₀) :=
    (analyticAt_fst (𝕜 := ℝ) (p := p)).comp hparam
  have hu : AnalyticAt ℝ (fun w : (ℝ × ℝ) × ℝ => w.1.2) (p, t₀) :=
    (analyticAt_snd (𝕜 := ℝ) (p := p)).comp hparam
  have hq : AnalyticAt ℝ q (p, t₀) :=
    (analyticAt_snd.rexp' |>.add (hdelta.mul analyticAt_snd)).sub hu
  have hqzero : q (p, t₀) = 0 := by
    change boundedLogAction p.1 (boundedActionLogCoordinate p) - p.2 = 0
    exact sub_eq_zero.mpr hspec.2
  have hline : HasDerivAt (fun t => q (p, t)) (Real.exp t₀ + p.1) t₀ := by
    simpa only [q, boundedLogAction] using! (hasDerivAt_boundedLogAction p.1 t₀).sub_const p.2
  let A := fderiv ℝ q (p, t₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have hcomp : HasFDerivAt (fun t => q (p, t)) A t₀ := by
    simpa only [A, Function.comp_def] using
      hq.differentiableAt.hasFDerivAt.comp t₀ (hasFDerivAt_prodMk_right p t₀)
  have hA : A 1 = Real.exp t₀ + p.1 := hcomp.hasDerivAt.unique hline
  have hinv : A.IsInvertible := by
    apply Hilbert16.Flows.ContinuousLinearMap.isInvertible_of_apply_one_ne_zero
    rw [hA]
    exact (lt_trans (by norm_num) (boundedLogAction_derivative_lower p.1 t₀ hp.1 hspec.1)).ne'
  obtain ⟨τ, hτ, hτp, heq⟩ := Hilbert16.Rotation.exists_analytic_parameter_root hq hinv hqzero
  have hdomain : ∀ᶠ s in 𝓝 p, s ∈ boundedActionDomain := boundedActionDomain_open.mem_nhds hp
  have hlower : ∀ᶠ s in 𝓝 p, -Real.log 2 < τ s := by
    apply hτ.continuousAt.tendsto.eventually
    apply Ioi_mem_nhds
    simpa only [hτp] using! hspec.1
  have hagree : τ =ᶠ[𝓝 p] boundedActionLogCoordinate := by
    filter_upwards [hdomain, hlower, heq] with s hs hlow hqs
    have hsspec := boundedLogActionRoot_spec s.1 s.2 hs.1 hs.2
    apply (strictMonoOn_boundedLogAction s.1 hs.1).injOn hlow hsspec.1
    have hroot : boundedLogAction s.1 (τ s) = s.2 := sub_eq_zero.mp hqs
    exact hroot.trans hsspec.2.symm
  exact hτ.congr hagree

theorem analyticOnNhd_boundedActionCoordinate :
    AnalyticOnNhd ℝ boundedActionCoordinate boundedActionDomain :=
  fun p hp => (analyticAt_boundedActionLogCoordinate p hp).rexp'

/-- The fixed independent-domain inverse has positive state room and a
uniformly nonzero implicit divisor. Source: 10-terminal.tex:333–347. -/
theorem boundedActionCoordinate_spec (p : ℝ × ℝ) (hp : p ∈ boundedActionDomain) :
    (1 / 2 : ℝ) < boundedActionCoordinate p ∧
      boundedActionCoordinate p + p.1 * Real.log (boundedActionCoordinate p) = p.2 ∧
      (1 / 4 : ℝ) < boundedActionCoordinate p + p.1 := by
  have hspec := boundedLogActionRoot_spec p.1 p.2 hp.1 hp.2
  have hlower : (1 / 2 : ℝ) < boundedActionCoordinate p := by
    simpa only [boundedActionCoordinate, boundedActionLogCoordinate, exp_neg_log_two] using
      Real.exp_lt_exp.mpr hspec.1
  refine ⟨hlower, ?_, ?_⟩
  · simpa only [boundedActionCoordinate, boundedActionLogCoordinate, Real.log_exp,
      boundedLogAction] using hspec.2
  · exact boundedLogAction_derivative_lower p.1 _ hp.1 hspec.1

theorem boundedActionCoordinate_one (delta : ℝ) (hd : |delta| < 1 / 4) :
    boundedActionCoordinate (delta, 1) = 1 := by
  simp only [boundedActionCoordinate, boundedActionLogCoordinate, boundedLogActionRoot_one delta hd,
    Real.exp_zero]

theorem boundedActionCoordinate_ge_one (delta u : ℝ) (hd : |delta| < 1 / 4) (hu : 1 ≤ u) :
    1 ≤ boundedActionCoordinate (delta, u) := by
  have hspec := boundedLogActionRoot_spec delta u hd (by linarith only [hu])
  have hzero : -Real.log 2 < (0 : ℝ) := by
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith only [hlog]
  have ht : 0 ≤ boundedLogActionRoot delta u := by
    by_contra! hneg
    have hlt := strictMonoOn_boundedLogAction delta hd hspec.1 hzero hneg
    rw [hspec.2] at hlt
    simp only [boundedLogAction, Real.exp_zero, mul_zero, add_zero] at hlt
    linarith only [hu, hlt]
  simpa only [boundedActionCoordinate, boundedActionLogCoordinate, Real.exp_zero] using
    Real.exp_le_exp.mpr ht

#print axioms analyticAt_boundedActionLogCoordinate
#print axioms boundedActionCoordinate_spec

end Hilbert16.TerminalModels
