import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
/-!
Free logarithms and scales retain their original holomorphic path values
under the actual collar interpolation, lateral gluing and area correction.
Their terminal representatives are analytic throughout the original outer
room. Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- A holomorphic function has identically zero extended defect. -/
theorem zeroExtendedPathDefect_eq_zero_of_differentiableOn {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    zeroExtendedPathDefect U f = 0 := by
  classical
  funext z
  by_cases hz : z ∈ U
  · rw [zeroExtendedPathDefect, indicator_of_mem hz]
    exact pathDefect_eq_zero_of_differentiableAt
      ((hf z hz).differentiableAt (hU.mem_nhds hz))
  · simp only [zeroExtendedPathDefect, indicator_of_notMem hz, Pi.zero_apply]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every retained free scale survives all actual joins and lateral gluing
as the exponential of its original free-path logarithm. -/
theorem fullCoupledRate_free_eqOn (Q : CoupledQuantitativeControl G)
    (i : ι) (r : Fin k) (hr : p ≤ F.freeNode r) :
    EqOn (fullCoupledRate G i (F.freeNode r))
      (fun z => Complex.exp ((A.test i).path.freeLog z r))
      (fullCoupledDomain (A.test i).geometry p) := by
  rintro z ⟨sign, hz⟩
  rw [fullCoupledRate_eqOn Q i sign _ hr hz]
  have hfree {j : Fin m} (hband : z ∈ ((A.test i).geometry.room sign j).domain) :
      ((A.test i).geometry.determination sign j).scale (F.freeNode r) z =
        Complex.exp ((A.test i).path.freeLog z r) := by
    rw [BandDetermination.scale, ((A.test i).geometry.determination sign j).free_identity
      z ((A.test i).geometry.domain_inside sign j hband) r]
  rcases (G.packet i sign).cover z hz with ⟨j, hj, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((G.packet i sign).closed_rate_local j hj _ z hr hpiece hz).eq_of_nhds]
    exact hfree hpiece.1
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    rw [(G.packet i sign).rate_interpolation j hj _ z hr hcollar hz,
      hfree hcollar.1, hfree hnext]
    ring

/-- The actual interpolated free logarithm is unchanged, even when its
index precedes the coupling. -/
theorem fullRawLog_free_eqOn (G : CoupledFamily A E p ell) (i : ι) (r : Fin k) :
    EqOn (fullRawLog G i (F.freeNode r)) (fun z => (A.test i).path.freeLog z r)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p) := by
  rintro z ⟨sign, hz⟩
  have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hz
  have hfree {j : Fin m} (hband : z ∈ ((A.test i).geometry.room sign j).domain) :
      ((A.test i).geometry.determination sign j).logarithm (F.freeNode r) z =
        (A.test i).path.freeLog z r :=
    ((A.test i).geometry.determination sign j).free_identity z
      ((A.test i).geometry.domain_inside sign j hband) r
  rcases (G.packet i sign).cover z horiginal with ⟨j, hj, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [fullRawLog_eqOn G i sign _ hz,
      (rawLateralLog_eventuallyEq_on_closed_piece G hj hpiece _).eq_of_nhds]
    exact hfree hpiece.1
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    rw [fullRawLog_on_collar G hj hcollar hz _, hfree hcollar.1, hfree hnext]
    ring

/-- A retained free rate is holomorphic on the full original coupled
domain, before any forward cut is imposed. -/
theorem differentiableOn_fullCoupledRate_free (Q : CoupledQuantitativeControl G)
    (i : ι) (r : Fin k) (hr : p ≤ F.freeNode r) :
    DifferentiableOn ℂ (fullCoupledRate G i (F.freeNode r))
      (fullCoupledDomain (A.test i).geometry p) := by
  intro z hz
  have hpath : z ∈ (A.test i).path.domain := by
    obtain ⟨sign, j, _, hband, _⟩ := hz
    exact (A.test i).geometry.path_domain sign j hband
  have hfree := (analyticAt_pi_iff.mp ((A.test i).path.freeLog_analytic z hpath) r).cexp
  have heq : fullCoupledRate G i (F.freeNode r) =ᶠ[𝓝 z]
      (fun w => Complex.exp ((A.test i).path.freeLog w r)) := by
    filter_upwards [(fullCoupledDomain_isOpen Q i).mem_nhds hz] with w hw
    exact fullCoupledRate_free_eqOn Q i r hr hw
  exact (hfree.differentiableAt.congr_of_eventuallyEq heq).differentiableWithinAt

/-- Every free raw logarithm is holomorphic on the full clipped union,
including a free index immediately before the coupling. -/
theorem differentiableOn_fullRawLog_free (Q : CoupledQuantitativeControl G)
    (i : ι) (r : Fin k) :
    DifferentiableOn ℂ (fullRawLog G i (F.freeNode r))
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p) := by
  intro z hz
  have hpath : z ∈ (A.test i).path.domain := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ :=
      (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign
    exact (A.test i).geometry.path_domain sign j hband
  have hfree := analyticAt_pi_iff.mp ((A.test i).path.freeLog_analytic z hpath) r
  have heq : fullRawLog G i (F.freeNode r) =ᶠ[𝓝 z]
      (fun w => (A.test i).path.freeLog w r) := by
    filter_upwards [(rootClipped_fullCoupledDomain_isOpen Q i).mem_nhds hz] with w hw
    exact fullRawLog_free_eqOn G i r hw
  exact (hfree.differentiableAt.congr_of_eventuallyEq heq).differentiableWithinAt

/-- The actual full-rate area correction vanishes identically at every
retained free index, for every forward cut. -/
theorem fullCoupledRateCorrection_free_eq_zero (Q : CoupledQuantitativeControl G)
    (i : ι) (ub : ℝ) (r : Fin k) (hr : p ≤ F.freeNode r) :
    fullCoupledRateCorrection G i ub (F.freeNode r) = 0 := by
  have hzero : zeroExtendedPathDefect
      (fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re})
      (fullCoupledRate G i (F.freeNode r)) = 0 :=
    zeroExtendedPathDefect_eq_zero_of_differentiableOn
      ((fullCoupledDomain_isOpen Q i).inter (isOpen_lt continuous_const Complex.continuous_re))
      ((differentiableOn_fullCoupledRate_free Q i r hr).mono inter_subset_left)
  funext z
  simp [fullCoupledRateCorrection, hzero, areaCauchyTransform]

/-- Actual corrected retained free scales equal their original free-path
exponentials, with no cut or readiness restrictions. -/
theorem correctedFullCoupledRate_free_eqOn (Q : CoupledQuantitativeControl G)
    (i : ι) (ub : ℝ) (r : Fin k) (hr : p ≤ F.freeNode r) :
    EqOn (correctedFullCoupledRate G i ub (F.freeNode r))
      (fun z => Complex.exp ((A.test i).path.freeLog z r))
      (fullCoupledDomain (A.test i).geometry p) := by
  intro z hz
  change fullCoupledRate G i (F.freeNode r) z -
    fullCoupledRateCorrection G i ub (F.freeNode r) z = _
  rw [fullCoupledRateCorrection_free_eq_zero Q i ub r hr, Pi.zero_apply, sub_zero]
  exact fullCoupledRate_free_eqOn Q i r hr hz

/-- The independently corrected free logarithm is also unchanged. This
includes free indices before the coupling. -/
theorem correctedFullRawLog_free_eqOn (Q : CoupledQuantitativeControl G)
    (i : ι) (ub : ℝ) (r : Fin k) :
    EqOn (correctedFullRawLog G i ub (F.freeNode r))
      (fun z => (A.test i).path.freeLog z r)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p) := by
  have hzero : zeroExtendedPathDefect
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re})
      (fullRawLog G i (F.freeNode r)) = 0 :=
    zeroExtendedPathDefect_eq_zero_of_differentiableOn
      ((rootClipped_fullCoupledDomain_isOpen Q i).inter
        (isOpen_lt continuous_const Complex.continuous_re))
      ((differentiableOn_fullRawLog_free Q i r).mono inter_subset_left)
  intro z hz
  simpa [correctedFullRawLog, hzero, areaCauchyTransform] using fullRawLog_free_eqOn G i r hz

/-- The actual chosen corrected logarithm at any free index is exactly
the original free logarithm, using either branch of its definition. -/
theorem correctedCoupledLogarithm_free_eqOn (Q : CoupledQuantitativeControl G)
    (i : ι) (ub : ℝ) (r : Fin k) :
    EqOn (correctedCoupledLogarithm G i ub (F.freeNode r))
      (fun z => (A.test i).path.freeLog z r)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p) := by
  intro z hz
  by_cases hr : p ≤ F.freeNode r
  · rw [correctedCoupledLogarithm, ite_eq_left hr]
    have horiginal : z ∈ fullCoupledDomain (A.test i).geometry p := by
      obtain ⟨sign, hsign⟩ := hz
      exact ⟨sign, (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign⟩
    change fullRawLog G i (F.freeNode r) z + Complex.log
      (correctedFullCoupledRate G i ub (F.freeNode r) z /
        Complex.exp (fullRawLog G i (F.freeNode r) z)) = _
    rw [fullRawLog_free_eqOn G i r hz, correctedFullCoupledRate_free_eqOn Q i ub r hr horiginal]
    simp only [div_self (Complex.exp_ne_zero _), Complex.log_one, add_zero]
  · rw [correctedCoupledLogarithm, ite_eq_right hr]
    exact correctedFullRawLog_free_eqOn Q i ub r hz

/-- A free logarithm other than the current one is unchanged even in the
inward-biased family; in particular this applies to a free predecessor. -/
theorem inwardBiasedCoupledLogarithm_free_eqOn_of_ne (Q : CoupledQuantitativeControl G)
    (i : ι) (ub : ℝ) (bias : ℂ → ℂ) (r : Fin k) (hr : F.freeNode r ≠ p) :
    EqOn (inwardBiasedCoupledLogarithm G i ub bias (F.freeNode r))
      (fun z => (A.test i).path.freeLog z r)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p) := by
  intro z hz
  rw [inwardBiasedCoupledLogarithm, ite_eq_right hr]
  exact correctedCoupledLogarithm_free_eqOn Q i ub r hz

/-- The terminal free scale equals its original holomorphic exponential
on the whole original outer room, including the old side. -/
theorem terminalCoupledRate_free_eqOn (Q : CoupledQuantitativeControl G)
    (i : ι) (sign : Bool) (ub : ℝ) (r : Fin k) (hr : p ≤ F.freeNode r) :
    EqOn (terminalCoupledRate G i sign ub (F.freeNode r))
      (fun z => Complex.exp ((A.test i).path.freeLog z r))
      (((A.test i).geometry.room sign p).domain) := by
  intro z hz
  rw [terminalCoupledRate, fullCoupledRateCorrection_free_eq_zero Q i ub r hr,
    Pi.zero_apply, sub_zero, BandDetermination.scale,
    ((A.test i).geometry.determination sign p).free_identity z
      ((A.test i).geometry.domain_inside sign p hz) r]

/-- The terminal free lift equals its original free logarithm on the
whole original outer room, with no boundary limiting argument. -/
theorem terminalCoupledLogarithm_free_eqOn (Q : CoupledQuantitativeControl G)
    (i : ι) (sign : Bool) (ub : ℝ) (r : Fin k) (hr : p ≤ F.freeNode r) :
    EqOn (terminalCoupledLogarithm G i sign ub (F.freeNode r))
      (fun z => (A.test i).path.freeLog z r)
      (((A.test i).geometry.room sign p).domain) := by
  intro z hz
  rw [terminalCoupledLogarithm, fullCoupledRateCorrection_free_eq_zero Q i ub r hr,
    Pi.zero_apply, subtractiveLogLift]
  simp only [zero_div, sub_zero, Complex.log_one, add_zero]
  exact ((A.test i).geometry.determination sign p).free_identity z
    ((A.test i).geometry.domain_inside sign p hz) r

/-- Retained terminal free scales have an actual analytic continuation
through the old side inside its full original outer room. -/
theorem analyticOnNhd_terminalCoupledRate_free (Q : CoupledQuantitativeControl G)
    (i : ι) (sign : Bool) (ub : ℝ) (r : Fin k) (hr : p ≤ F.freeNode r) :
    AnalyticOnNhd ℂ (terminalCoupledRate G i sign ub (F.freeNode r))
      (((A.test i).geometry.room sign p).domain) := by
  apply AnalyticOnNhd.congr (bandRoom_domain_isOpen _)
    (g := terminalCoupledRate G i sign ub (F.freeNode r))
    (f := fun z => Complex.exp ((A.test i).path.freeLog z r))
  · intro z hz
    exact (analyticAt_pi_iff.mp ((A.test i).path.freeLog_analytic z
      ((A.test i).geometry.path_domain sign p hz)) r).cexp
  · intro z hz
    exact (terminalCoupledRate_free_eqOn Q i sign ub r hr hz).symm

/-- Retained terminal free logarithms are analytic on the full original
outer room, not only on the open clipped working domain. -/
theorem analyticOnNhd_terminalCoupledLogarithm_free (Q : CoupledQuantitativeControl G)
    (i : ι) (sign : Bool) (ub : ℝ) (r : Fin k) (hr : p ≤ F.freeNode r) :
    AnalyticOnNhd ℂ (terminalCoupledLogarithm G i sign ub (F.freeNode r))
      (((A.test i).geometry.room sign p).domain) := by
  apply AnalyticOnNhd.congr (bandRoom_domain_isOpen _)
    (g := terminalCoupledLogarithm G i sign ub (F.freeNode r))
    (f := fun z => (A.test i).path.freeLog z r)
  · intro z hz
    exact analyticAt_pi_iff.mp ((A.test i).path.freeLog_analytic z
      ((A.test i).geometry.path_domain sign p hz)) r
  · intro z hz
    exact (terminalCoupledLogarithm_free_eqOn Q i sign ub r hr hz).symm

end Hilbert16.Separation

#print axioms Hilbert16.Separation.zeroExtendedPathDefect_eq_zero_of_differentiableOn
#print axioms Hilbert16.Separation.fullCoupledRate_free_eqOn
#print axioms Hilbert16.Separation.fullRawLog_free_eqOn
#print axioms Hilbert16.Separation.differentiableOn_fullCoupledRate_free
#print axioms Hilbert16.Separation.differentiableOn_fullRawLog_free
#print axioms Hilbert16.Separation.fullCoupledRateCorrection_free_eq_zero
#print axioms Hilbert16.Separation.correctedFullCoupledRate_free_eqOn
#print axioms Hilbert16.Separation.correctedFullRawLog_free_eqOn
#print axioms Hilbert16.Separation.correctedCoupledLogarithm_free_eqOn
#print axioms Hilbert16.Separation.inwardBiasedCoupledLogarithm_free_eqOn_of_ne
#print axioms Hilbert16.Separation.terminalCoupledRate_free_eqOn
#print axioms Hilbert16.Separation.terminalCoupledLogarithm_free_eqOn
#print axioms Hilbert16.Separation.analyticOnNhd_terminalCoupledRate_free
#print axioms Hilbert16.Separation.analyticOnNhd_terminalCoupledLogarithm_free
