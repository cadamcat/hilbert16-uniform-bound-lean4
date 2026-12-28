import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyAnchorProduct.CouplingReindex
import Hilbert16.Separation.BarrierAdmission
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.ProxyCutFrontierCommon
import Hilbert16.Separation.Pending.ProxyRegularOfReady
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.Separation.UniformFamilies
/-! # Shifted columns beyond a prescribed initial tail

Source: `03-separation.tex:91–112,799–817,825–848,1380–1392`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

open Hilbert16.PackageProofs.FirstLeafProbeFamilies

variable {D : PacketData C} {κ : Type}

/-- The proxy logarithms stay in the positive real half-plane on a common late cut. -/
theorem exists_proxy_logarithm_positive_threshold_clockWithin (G : CoupledFamily A E p ell)
    (B : CoupledProxyFamily G) {v : ℝ} (clock : ClockValuesAtMost B.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → B.far.threshold.Ready (A.test i).path u) ∧
      ∀ i r z, p ≤ r → z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        1 ≤ (B.logarithm i r z).re := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((A.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one)).and
      (B.error.tends_zero.eventually (gt_mem_nhds zero_lt_one)))
  let level := max 4 (Real.exp U)
  let far := enlargeCoupledFarThresholdClockFree B.far level
  refine ⟨far, clock.enlargeClockFree _,
    fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i r z hpr hz hready
  obtain ⟨sign, hsign⟩ := hz
  have hdom : z ∈ B.domain i := ⟨sign, hsign⟩
  have hpath := path_start_lt_of_coupledDomain_mem (B.narrowing i).geometry hsign
  let P := (A.test i).path
  have hu : U ≤ z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
    have hclock := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at hclock
    change level ≤ P.referenceLog P.smallestNode z.re at hclock
    rw [P.smallest_log z.re hpath] at hclock
    exact Real.exp_le_exp.mp ((le_max_right _ _).trans hclock)
  have hcut : (A.test i).workingAnchor - R.backstep ≤ z.re := by
    rw [← (A.test i).geometry_backstep]
    exact ((A.test i).geometry.commonStart_lt_of_mem_coupledDomain
      ((B.narrowing i).coupled_subset sign hsign)).le
  have hgeom := (A.geometry_error_bound i z.re hcut).trans (hU z.re hu).1.le
  have herr := (hU z.re hu).2.le
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons r
  have href := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at href
  change level ≤ P.referenceLog r z.re at href
  have hf : 4 ≤ P.referenceLog r z.re := (le_max_left _ _).trans href
  have hlog := proxy_logarithm_re_lower B hpr hdom
  linarith

/-- The barrier is regular on a cut on which the common threshold is ready. -/
theorem proxy_barrier_regular_of_ready_clockWithin (B : CoupledProxyFamily G) {v : ℝ} (clock : ClockValuesAtMost B.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      ∀ i left,
      (∀ u, left ≤ u → far.threshold.Ready (A.test i).path u) →
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  obtain ⟨far, clocks, _, hpositive⟩ := exists_proxy_logarithm_positive_threshold_clockWithin G B clock
  refine ⟨far, clocks, ?_⟩
  intro i left hready
  apply diffContOnCl_proxy_barrier_cut_of_log_re_pos B i left
  intro z hz
  have hdomain_cl : z ∈ closure (B.domain i) :=
    closure_mono inter_subset_left hz
  have hlogcont : ContinuousOn (fun w => (B.logarithm i p w).re) (closure (B.domain i)) :=
    Complex.continuous_re.comp_continuousOn
      (B.logarithm_holomorphic i p (Or.inl le_rfl)).continuousOn
  have hge : 1 ≤ (B.logarithm i p z).re := by
    apply ContinuousWithinAt.closure_le hz continuousWithinAt_const
      ((hlogcont z hdomain_cl).mono (inter_subset_left.trans subset_closure))
    intro w hw
    rcases hw with ⟨hwdom, hwcut⟩
    exact hpositive i p w le_rfl hwdom (hready w.re hwcut.le)
  exact zero_lt_one.trans_le hge

/-- Reuse the same proxy at each selected member. -/
def terminalProxyOnMembers (B : CoupledProxyFamily G) (index : κ → ι) :
    CoupledProxyFamily (probeCoupledReindex G index) where
  far := probeFarReindex B.far index
  narrowing := fun q => B.narrowing (index q)
  domain_open := fun q => B.domain_open (index q)
  ready := fun q => B.ready (index q)
  full_forward := fun q => B.full_forward (index q)
  sideWeight := B.sideWeight
  side_weight_bound := fun q => B.side_weight_bound (index q)
  value := fun q => B.value (index q)
  value_continuous := fun q => B.value_continuous (index q)
  value_smooth := fun q => B.value_smooth (index q)
  value_on := fun q => B.value_on (index q)
  rawRate := fun q => B.rawRate (index q)
  rate_on := fun q => B.rate_on (index q)
  rawLog := fun q => B.rawLog (index q)
  raw_log_piece := fun q => B.raw_log_piece (index q)
  raw_log_join := fun q => B.raw_log_join (index q)
  scale := fun q => B.scale (index q)
  logarithm := fun q => B.logarithm (index q)
  scale_holomorphic := fun q => B.scale_holomorphic (index q)
  logarithm_holomorphic := fun q => B.logarithm_holomorphic (index q)
  lifted_identity := fun q => B.lifted_identity (index q)
  error := B.error
  scale_approximation := fun q => B.scale_approximation (index q)
  logarithm_approximation := fun q => B.logarithm_approximation (index q)
  comparison := B.comparison
  comparison_positive := B.comparison_positive
  scale_real_bound := fun q => B.scale_real_bound (index q)
  barrier_bound := fun q => B.barrier_bound (index q)
  side_defining := fun q => B.side_defining (index q)
  positive := fun q => B.positive (index q)
  side_fringe := fun q => B.side_fringe (index q)

/-- Reuse the growth estimate and the safe columns at the selected members. -/
def terminalProxyGrowthOnMembers {B : CoupledProxyFamily G} (g : CoupledProxyGrowth G B) (index : κ → ι) :
    CoupledProxyGrowth _ (terminalProxyOnMembers B index) where
  far := probeFarReindex g.far index
  proxy_ready := fun q => g.proxy_ready (index q)
  backstep := g.backstep
  backstep_nonnegative := g.backstep_nonnegative
  backstep_root := g.backstep_root
  backstep_pos := g.backstep_pos
  constant := g.constant
  constant_positive := g.constant_positive
  growth := fun q => g.growth (index q)
  side_growth := fun q => g.side_growth (index q)
  safe_columns := fun q => g.safe_columns (index q)

/-- The initial discarded members can be prescribed before taking the shifted window. -/
theorem exists_tail_shift_window_after (P : UniformPrefixFamily D p ell)
    (B : CoupledProxyFamily P.coupling.coupled) (g : CoupledProxyGrowth _ B) (first : ℕ)
    {V width : ℝ} (proxyClock : ClockValuesAtMost B.far.threshold V)
    (growthClock : ClockValuesAtMost g.far.threshold V) (growthWidth : g.backstep ≤ width) :
    let back := max P.request.backstep
      (P.request.safeIntervalLength + D.uniform_forward_anchors.rateConstant * Real.log 4 + 1)
    let shift := back + (max 0 V + max 0 width + 4)
    ∃ N : ℕ, first ≤ N ∧ CoupledShiftWindow (probeCoupledReindex P.coupling.coupled (fun q : ℕ => q + N))
      (terminalProxyOnMembers B (fun q : ℕ => q + N)) (terminalProxyGrowthOnMembers g (fun q : ℕ => q + N)) back shift := by
  intro back shift
  let A := P.source.family
  let extra := max 0 V
  have hExtra : 0 ≤ extra := le_max_left _ _
  have hWidth : 0 ≤ max 0 width := le_max_left _ _
  have hshift : back ≤ shift := by dsimp [shift, extra]; linarith
  obtain ⟨regular, hregularClock, hRegular⟩ :=
    proxy_barrier_regular_of_ready_clockWithin B (proxyClock.mono (le_max_right 0 V))
  let H : RateThreshold m := ⟨B.far.threshold.comparisons ++
    (g.far.threshold.comparisons ++ regular.threshold.comparisons)⟩
  have gate : familyGate A H :=
    gate_append B.far.expressions (gate_append g.far.expressions regular.expressions)
  have clocks : ClockValuesAtMost H extra := by
    have h := clockValuesAtMost_append (proxyClock.mono (le_max_right 0 V))
      (clockValuesAtMost_append (growthClock.mono (le_max_right 0 V)) hregularClock)
    simpa only [H, extra, max_self] using h
  obtain ⟨Nready, hReady⟩ := eventually_ready_of_clockValuesAtMost A P.source.forward
    P.source.clock_split H gate clocks
  obtain ⟨T, hFrontier⟩ := proxy_cut_frontier_clean_common B
  obtain ⟨Nfloor, hFloor⟩ := eventually_atTop.1 (P.source.anchors_far.eventually_ge_atTop T)
  let N := max first (max Nready Nfloor)
  have ready (q : ℕ) (hq : N ≤ q) (u : ℝ)
      (hu : (A.test q).workingAnchor + extra + 1 ≤ u) :
      B.far.threshold.Ready (A.test q).path u ∧
        g.far.threshold.Ready (A.test q).path u ∧ regular.threshold.Ready (A.test q).path u := by
    have hall := hReady q (((le_max_left _ _).trans (le_max_right _ _)).trans hq) u (by
      dsimp [extra] at hExtra hu ⊢
      rw [max_eq_right hExtra]
      linarith)
    obtain ⟨proxy, rest⟩ := (ready_append (H₁ := B.far.threshold)
      (H₂ := ⟨g.far.threshold.comparisons ++ regular.threshold.comparisons⟩)).mp hall
    exact ⟨proxy, (ready_append (H₁ := g.far.threshold) (H₂ := regular.threshold)).mp rest⟩
  have narrow (q : ℕ) (hq : N ≤ q) :
      (B.narrowing q).geometry.commonStart < (A.test q).workingAnchor + extra + 3 := by
    let a := (A.test q).workingAnchor + extra + 2
    have hstart : (A.test q).geometry.commonStart ≤ a := by
      have h := (A.test q).commonStart_lt_workingAnchor
      dsimp [a]
      linarith
    have hray : ∀ u, a - 1 ≤ u → B.far.threshold.Ready (A.test q).path u := by
      intro u hu
      exact (ready q hq u (by dsimp [a] at hu; linarith)).1
    have hmem := B.full_forward q a hstart hray ((A.test q).workingAnchor + extra + 3)
      (by dsimp [a]; linarith)
    exact (real_mem_fullCoupledDomain_iff _ _ _).mp hmem
  have tail (q : ℕ) : N ≤ q + N := by omega
  have lead (q : ℕ) : (A.test (q + N)).workingAnchor + extra + 4 ≤
      (A.test (q + N)).workingAnchor + shift - back := by
    dsimp [shift, extra]
    linarith
  refine ⟨N, le_max_left _ _, {
    backstep_le := le_max_left _ _
    width := ⟨fun _ => D.uniform_forward_anchors.rateConstant,
      fun _ => D.uniform_forward_anchors.rateConstant_positive,
      fun q u hu => P.source.rate (q + N) p u hu, fun _ => le_max_right _ _⟩
    shift_le := hshift
    ordinary_start := ?_
    path_start := ?_
    room_start := ?_
    narrowing_start := ?_
    growth_start := ?_
    ready := ?_
    regular := ?_
    frontier_clean := ?_ }⟩
  · intro q
    change (A.test (q + N)).ordinary.start ≤ (A.test (q + N)).workingAnchor + shift - back
    exact (A.test (q + N)).backstep_room.trans (by linarith [P.request.backstep_nonnegative, lead q])
  · intro q
    change (A.test (q + N)).path.start ≤ (A.test (q + N)).workingAnchor + shift - back
    exact (A.test (q + N)).path_backstep.trans (by linarith [P.request.backstep_nonnegative, lead q])
  · intro q sign j
    change ((A.test (q + N)).geometry.room sign j).start <
      (A.test (q + N)).workingAnchor + shift - back
    rw [(A.test (q + N)).geometry.common_start]
    exact (A.test (q + N)).commonStart_lt_workingAnchor.trans_le (by linarith [lead q])
  · intro q
    change (B.narrowing (q + N)).geometry.commonStart < (A.test (q + N)).workingAnchor + shift - back
    exact (narrow (q + N) (tail q)).trans_le (by linarith [lead q])
  · intro q
    change (A.test (q + N)).geometry.commonStart + g.backstep ≤
      (A.test (q + N)).workingAnchor + shift - back
    rw [(A.test (q + N)).geometry_backstep]
    dsimp [shift, extra]
    linarith [P.request.backstep_nonnegative, le_max_right 0 width]
  · intro q u hu
    change (A.test (q + N)).workingAnchor + shift - back - 1 ≤ u at hu
    exact (ready (q + N) (tail q) u (by linarith [lead q])).2.1
  · intro q a ha
    change (A.test (q + N)).workingAnchor + shift - back ≤ a at ha
    exact hRegular (q + N) a fun u hu => (ready (q + N) (tail q) u (by linarith [lead q])).2.2
  · intro q a ha z hz
    change (A.test (q + N)).workingAnchor + shift - back ≤ a at ha
    refine hFrontier (q + N) a ?_ ?_ z hz
    · have h := hFloor _ (((le_max_right _ _).trans (le_max_right _ _)).trans (tail q))
      exact h.trans (by linarith [lead q])
    · have h := narrow (q + N) (tail q)
      linarith [lead q]

#print axioms exists_proxy_logarithm_positive_threshold_clockWithin
#print axioms proxy_barrier_regular_of_ready_clockWithin
#print axioms exists_tail_shift_window_after

end Hilbert16.CleanRoom
