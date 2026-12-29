import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.Separation.Pending.ProxyCutFrontierCommon
import Hilbert16.Separation.Pending.ProxyRegularOfReady
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyAnchorProduct.CouplingReindex
import Hilbert16.Separation.ShiftedCopies
/-! # Shifted columns beyond a prescribed initial tail

Source: `03-separation.tex:91–112,799–817,825–848,1380–1392`. -/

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

end Hilbert16.CleanRoom
