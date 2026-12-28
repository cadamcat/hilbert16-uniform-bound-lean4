import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialFreeCalibration
import Hilbert16.ChartRoomContinuation.ReferenceRates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.LeftCompleteReferences
import Hilbert16.OneRateLayers.PathSupply.Pending.FlagLogReal
import Hilbert16.OneRateLayers.PathSupply.Pending.FlagLogSmoothReal
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
/-! # Triangular references on an earlier real range -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- The entire free logarithms and the smooth real backgrounds determine
reference logarithms at earlier real arguments. The old forward reference
values and their rates persist, including at the former endpoint.
Source: `02-flags.tex:288–364` and `04-calculus.tex:751–812`. -/
theorem initialChartPath_extend_real_range {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (entire : P.domain = Set.univ) (rules : FollowsFreeRules P)
    (diverges : ∀ l, Tendsto (P.referenceLog (F.freeNode l)) atTop atTop)
    (s : ℝ) (earlier : s ≤ P.start) :
    ∃ Q : FreePath F, Q.domain = Set.univ ∧ Q.start = s ∧ Q.anchor = P.anchor ∧
      Q.freeLog = P.freeLog ∧ Q.uncappedAnchor = P.uncappedAnchor ∧
      Q.referenceBackground = P.referenceBackground ∧ FollowsFreeRules Q ∧
      ∀ j u, P.start ≤ u → Q.referenceLog j u = P.referenceLog j u ∧ Q.rate j u = P.rate j u := by
  have real := followsFreeRules_freeLog_real_global P rules
  let β (u : ℝ) : ComplexSpace m := fun j => (P.referenceBackground u j : ℂ)
  let lam (u : ℝ) : ComplexSpace k := fun l => ((P.freeLog u l).re : ℂ)
  let L (j : Fin m) (u : ℝ) := (flagLogVector F (β u) (lam u) j).re
  have βSmooth : ContDiff ℝ (⊤ : ℕ∞) β := contDiff_pi.2 fun j =>
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 P.referenceBackground_smooth j)
  have freeAnalytic : AnalyticOnNhd ℂ P.freeLog Set.univ := entire ▸ P.freeLog_analytic
  have complexSmooth : ContDiff ℂ (⊤ : ℕ∞) P.freeLog :=
    contDiffOn_univ.mp freeAnalytic.contDiffOn_of_completeSpace
  have freeSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => P.freeLog (u : ℂ)) :=
    (complexSmooth.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have lamSmooth : ContDiff ℝ (⊤ : ℕ∞) lam := contDiff_pi.2 fun l =>
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (contDiff_pi.1 freeSmooth l))
  have smooth (j : Fin m) : ContDiff ℝ (⊤ : ℕ∞) (L j) :=
    Complex.reCLM.contDiff.comp (flagLogVector_contDiff F βSmooth lamSmooth j)
  have free (l : Fin k) (u : ℝ) : L (F.freeNode l) u = (P.freeLog u l).re := by
    simp only [L, lam, flagLogVector_free, Complex.ofReal_re]
  have logReal (j : Fin m) (u : ℝ) : (L j u : ℂ) = flagLogVector F (β u) (lam u) j := by
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im]
      exact (flagLogVector_im_eq_zero F (P.referenceBackground u) (fun l => (P.freeLog u l).re) j).symm
  have dep (j : Fin m) (u : ℝ) (hj : j ∉ Set.range F.freeNode) :
      L j u = ∑ l, F.coefficient j l * Real.exp (L l u) + P.referenceBackground u j := by
    have h := flagLogVector_dependent F (β u) (lam u) hj
    rw [← logReal j u] at h
    simp_rw [← logReal _ u] at h
    have hr := congrArg Complex.re h
    simp only [β, Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hr
    rw [hr]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨l₀, smallest, formula⟩ := followsFreeRules_smallest_global P rules
  let Q : FreePath F := { P with
    start := s
    anchor_after_start := earlier.trans_lt P.anchor_after_start
    ray := fun u _ => by rw [entire]; exact Set.mem_univ _
    freeLog_real := fun u _ => real u
    referenceLog := L
    referenceLog_smooth := smooth
    free_agreement := fun l u _ => free l u
    dependent_agreement := fun j u _ => dep j u
    smallest_log := fun u _ => by rw [← smallest, free, formula, ← Complex.ofReal_exp, Complex.ofReal_re] }
  have agreement (j : Fin m) (u : ℝ) (past : P.start < u) :
      Q.referenceLog j u = P.referenceLog j u ∧ Q.rate j u = P.rate j u :=
    referenceLogs_rates_eq_at_sample Q P (earlier.trans_lt past) past rfl rfl (fun _ => rfl) j
  refine ⟨Q, entire, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · apply followsFreeRules_of_retained_free_formulas P Q rules rfl rfl (fun _ => rfl)
    intro l
    apply (diverges l).congr'
    filter_upwards [eventually_gt_atTop P.start] with u hu
    exact (agreement (F.freeNode l) u hu).1.symm
  · intro j u hu
    have mem : u ∈ closure (Ioi P.start) := by rwa [closure_Ioi]
    have logs : Set.EqOn (Q.referenceLog j) (P.referenceLog j) (Ioi P.start) :=
      fun v hv => (agreement j v hv).1
    have rates : Set.EqOn (Q.rate j) (P.rate j) (Ioi P.start) :=
      fun v hv => (agreement j v hv).2
    exact ⟨logs.closure (Q.referenceLog_smooth j).continuous (P.referenceLog_smooth j).continuous mem,
      rates.closure ((Q.referenceLog_smooth j).continuous_deriv (by simp))
        ((P.referenceLog_smooth j).continuous_deriv (by simp)) mem⟩

#print axioms initialChartPath_extend_real_range

end Hilbert16.FramePolynomial.ChartRoomAssembly
