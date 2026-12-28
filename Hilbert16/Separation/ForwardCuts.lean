import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
/-!
Forward cuts for the actual Cauchy corrections retain eligible backstep
windows. Common numerical thresholds and error moduli precede every
member, while the chosen cuts preserve the full requested real ray.
Source: §3, lines 91–112 and 321–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A common comparison threshold allows a cut above any fixed floor. For an
eligible member the cut is the beginning of the window, and the next unit
contains a strictly later start. See 03-separation.tex:91–112,321–343 and
04-calculus.tex:46–57. -/
theorem exists_coupled_ready_cuts (base : CoupledFarThreshold G) (cutFloor : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ cut start : ℝ,
        cutFloor ≤ cut ∧ (A.test i).geometry.commonStart < start ∧ cut < start ∧
        (∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u) ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep ∧
          start < (A.test i).workingAnchor - R.backstep + 1) := by
  classical
  obtain ⟨far, hbase, hfloor⟩ := exists_coupled_threshold_real_floor base (cutFloor + 1)
  refine ⟨far, hbase, ?_⟩
  intro i
  by_cases heligible : (A.test i).BackstepEligible far.threshold
  · let endpoint := (A.test i).workingAnchor - R.backstep
    have hgeometry : (A.test i).geometry.commonStart = endpoint := (A.test i).geometry_backstep
    have hpath : (A.test i).path.start ≤ endpoint :=
      (A.test i).geometry.path_start.trans hgeometry.le
    have hclock : cutFloor + 1 < endpoint :=
      hfloor i endpoint hpath (heligible.2 endpoint (by dsimp only [endpoint]; linarith))
    let cut := endpoint
    let start := endpoint + 1 / 2
    have hendpoint : start < endpoint + 1 := by dsimp only [start]; linarith
    refine ⟨cut, start, ?_, ?_, ?_, ?_, fun _ => ⟨rfl, hendpoint⟩⟩
    · dsimp only [cut]
      linarith
    · rw [hgeometry]
      dsimp only [start]
      linarith
    · dsimp only [cut, start]
      linarith
    · intro u hu
      exact heligible.2 u ((sub_le_self endpoint zero_le_one).trans hu)
  · obtain ⟨readyStart, hreadyStart⟩ :=
      eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
    let cut := max cutFloor readyStart
    let start := max (A.test i).geometry.commonStart cut + 1
    have hstart : max (A.test i).geometry.commonStart cut < start := by
      dsimp only [start]
      linarith
    refine ⟨cut, start, le_max_left _ _, (le_max_left _ _).trans_lt hstart,
      (le_max_right _ _).trans_lt hstart, ?_, ?_⟩
    · intro u hu
      exact hreadyStart u ((le_max_right _ _).trans hu)
    · intro h
      exact (heligible h).elim

/-- The Cauchy correction uses only the forward part of the window. An
eligible member has the full open ray after its boundary. Each member
also has a closed ray starting strictly inside the domain. The error
estimate uses the same cut. See 03-separation.tex:91–112,321–343,426–432
and 04-calculus.tex:46–57. -/
theorem exists_coupled_proxy_corrections_with_forward_cuts (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ) (error : VanishingModulus)
      (cut start : ι → ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i, 0 ≤ cut i ∧ (A.test i).geometry.commonStart < start i ∧ cut i < start i) ∧
      (∀ i u, cut i ≤ u → far.threshold.Ready (A.test i).path u) ∧
      (∀ i, (A.test i).BackstepEligible far.threshold →
        cut i = (A.test i).workingAnchor - R.backstep ∧
        start i < (A.test i).workingAnchor - R.backstep + 1) ∧
      ∀ i,
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | cut i < z.re}
        (∀ u : ℝ, start i ≤ u → (u : ℂ) ∈ U) ∧
        (∀ u : ℝ, (A.test i).BackstepEligible far.threshold →
          (A.test i).workingAnchor - R.backstep < u → (u : ℂ) ∈ U) ∧
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (correctedFullCoupledRate G i (cut i) r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (correctedCoupledLogarithm G i (cut i) r) U) ∧
        (∀ r z, p ≤ r → z ∈ U →
          Complex.exp (correctedCoupledLogarithm G i (cut i) r z) =
            correctedFullCoupledRate G i (cut i) r z) ∧
        (∀ r z, p ≤ r → z ∈ U →
          ‖correctedFullCoupledRate G i (cut i) r z - fullCoupledRate G i r z‖ ≤
            error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ U →
          ‖correctedCoupledLogarithm G i (cut i) r z - fullRawLog G i r z‖ ≤
            error.value z.re) ∧
        (∀ r z, p ≤ r →
          ‖correctedFullCoupledRate G i (cut i) r z - fullCoupledRate G i r z‖ ≤
            K * Real.exp (-cut i)) := by
  classical
  obtain ⟨base, K, error, cutFloor, hK, hcutFloor, hQ, hcorrection⟩ :=
    exists_coupled_proxy_corrections_on_ready_cuts G Q
  obtain ⟨far, hbase, hcuts⟩ := exists_coupled_ready_cuts base cutFloor
  choose cut₀ start₀ hfloor hgeometry hcut hready hforward using hcuts
  let cut : ι → ℝ := fun i => max (cut₀ i) ((A.test i).workingAnchor - R.backstep)
  have hcutStart (i : ι) : cut i < start₀ i := by
    refine max_lt (hcut i) ?_
    rw [← (A.test i).geometry_backstep]
    exact hgeometry i
  have hcutReady (i : ι) (u : ℝ) (hu : cut i ≤ u) : far.threshold.Ready (A.test i).path u :=
    hready i u ((le_max_left _ _).trans hu)
  have heligibleCut (i : ι) (heligible : (A.test i).BackstepEligible far.threshold) :
      cut i = (A.test i).workingAnchor - R.backstep ∧
        start₀ i < (A.test i).workingAnchor - R.backstep + 1 := by
    obtain ⟨hc, hs⟩ := hforward i heligible
    exact ⟨max_eq_right hc.le, hs⟩
  refine ⟨far, K, error, cut, start₀, hK, fun i u h => hQ i u (hbase i u h),
    fun i => ⟨(hcutFloor.trans (hfloor i)).trans (le_max_left _ _),
      hgeometry i, hcutStart i⟩, hcutReady, heligibleCut, ?_⟩
  intro i
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
    {z : ℂ | cut i < z.re}
  have openRay (u : ℝ) (hu : cut i < u) : (u : ℂ) ∈ U := by
    refine ⟨⟨true, real_mem_rootClipped_coupledDomain (A.test i).geometry true p ?_⟩, hu⟩
    rw [(A.test i).geometry_backstep]
    exact lt_of_le_of_lt (le_max_right _ _) hu
  have hreal (u : ℝ) (hu : start₀ i ≤ u) : (u : ℂ) ∈ U :=
    openRay u ((hcutStart i).trans_le hu)
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hbound⟩ :=
    hcorrection i (cut i) ((hfloor i).trans (le_max_left _ _)) (le_max_right _ _)
      (fun u hu => hbase i u (hcutReady i u hu))
  refine ⟨hreal, ?_, fun z hz => hcutReady i z.re hz.2.le,
    hscale, hlog, hidentity, hscaleError, hlogError, hbound⟩
  intro u heligible hu
  exact openRay u ((heligibleCut i heligible).1.trans_lt hu)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_coupled_ready_cuts
#print axioms Hilbert16.Separation.exists_coupled_proxy_corrections_with_forward_cuts
