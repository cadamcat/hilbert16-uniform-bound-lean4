import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Common numerical thresholds

Increasing the numerical levels of existing comparisons imposes absolute
real floors and angular bounds without changing the comparison expressions.
Source: 03-separation.tex:91–112,321–433,1376–1379.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Retain a threshold and raise the levels of the reference comparisons. -/
def raiseComparisonThreshold {m : ℕ}
    (base reference : RateThreshold m) (level : ℝ) : RateThreshold m :=
  ⟨base.comparisons ++ reference.comparisons.map (fun e => (e.1, max e.2 level))⟩

theorem raiseComparisonThreshold_ready_base {m k : ℕ} {F : FlagSignature m k}
    {base reference : RateThreshold m} {level : ℝ} {P : FreePath F} {u : ℝ}
    (h : (raiseComparisonThreshold base reference level).Ready P u) : base.Ready P u := by
  intro e he
  exact h e (List.mem_append_left _ he)

theorem raiseComparisonThreshold_level {m k : ℕ} {F : FlagSignature m k}
    {base reference : RateThreshold m} {level : ℝ} {P : FreePath F} {u : ℝ}
    (h : (raiseComparisonThreshold base reference level).Ready P u)
    {e : RateExpression m × ℝ} (he : e ∈ reference.comparisons) :
    level ≤ e.1.eval P u := by
  have hmem : (e.1, max e.2 level) ∈ (raiseComparisonThreshold base reference level).comparisons :=
    List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  exact (le_max_right _ _).trans (h _ hmem)

/-- Smoothness extends the smallest-logarithm clock to the path endpoint. -/
theorem smallest_log_of_start_le {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) {u : ℝ} (hu : P.start ≤ u) :
    P.referenceLog P.smallestNode u = Real.exp u := by
  have h : EqOn (P.referenceLog P.smallestNode) Real.exp (Ioi P.start) :=
    fun v hv => P.smallest_log v hv
  apply h.closure (P.referenceLog_smooth P.smallestNode).continuous Real.continuous_exp
  simpa only [closure_Ioi, mem_Ici] using hu

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A finite common increase retains both packet and angular readiness. -/
def enlargeCoupledFarThreshold (base : CoupledFarThreshold G) (level : ℝ) :
    CoupledFarThreshold G where
  threshold := raiseComparisonThreshold base.threshold A.threshold level
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact base.expressions e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, ht, rfl⟩
  packet_ready := fun i u h => base.packet_ready i u (raiseComparisonThreshold_ready_base h)

/-- Each member eventually satisfies every permitted finite threshold. -/
theorem eventually_ready_coupledFarThreshold (far : CoupledFarThreshold G) (i : ι) :
    ∀ᶠ u in atTop, far.threshold.Ready (A.test i).path u := by
  change ∀ᶠ u in atTop, ∀ e ∈ far.threshold.comparisons, e.2 ≤ e.1.eval (A.test i).path u
  apply (eventually_all_finite (List.finite_toSet far.threshold.comparisons)).mpr
  intro e he
  obtain ⟨t, ht, hexpr⟩ := far.expressions e he
  have hb := (A.comparisons_diverge i t ht).eventually (eventually_ge_atTop e.2)
  rw [← hexpr] at hb
  exact hb

/-- The existing smallest-logarithm comparison imposes an absolute real
floor, uniformly even at the endpoint of the original path ray. -/
theorem exists_coupled_threshold_real_floor (base : CoupledFarThreshold G) (U : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).path.start ≤ u →
        far.threshold.Ready (A.test i).path u → U < u := by
  let far := enlargeCoupledFarThreshold base (Real.exp (U + 1))
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i u hstart hready
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
  have hclock := raiseComparisonThreshold_level hready he
  rw [hexpr] at hclock
  change Real.exp (U + 1) ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode u at hclock
  rw [smallest_log_of_start_le (A.test i).path hstart] at hclock
  have hu := Real.exp_le_exp.mp hclock
  linarith

/-- The common error modulus and existing speed comparisons impose an
arbitrary error tolerance and a unit strip on every actual angular room. -/
theorem exists_coupled_threshold_error_and_height (base : CoupledFarThreshold G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ δ ∧
        ∀ sign j z, z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1 := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds hδ))
  let level := max (Real.exp U) A.commonBound
  let far := enlargeCoupledFarThreshold base level
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i u hready hstart
  let P := (A.test i).path
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
  have hclock := raiseComparisonThreshold_level hready he
  rw [hexpr] at hclock
  change level ≤ P.referenceLog P.smallestNode u at hclock
  rw [P.smallest_log u ((A.test i).geometry.path_start.trans_lt hstart)] at hclock
  have hu : U ≤ u := Real.exp_le_exp.mp ((le_max_left _ _).trans hclock)
  have hcut : (A.test i).workingAnchor - R.backstep ≤ u := by
    have h := far.room_ready i u hstart hready true P.smallestNode
    rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep] at h
    exact h.le
  refine ⟨(A.geometry_error_bound i u hcut).trans (hU u hu).le, ?_⟩
  intro sign j z hzu hz
  obtain ⟨e, he, hexpr⟩ := A.speed_comparisons j
  have hspeed := raiseComparisonThreshold_level hready he
  rw [hexpr] at hspeed
  change level ≤ P.rate j u at hspeed
  have hpos := (A.test i).geometry.rates_positive sign j u (far.room_ready i u hstart hready sign j)
  have hconstant : (A.test i).geometry.constant ≤ P.rate j u :=
    (A.geometry_bound i).trans ((le_max_right _ _).trans hspeed)
  have hwidth := (A.test i).geometry.angular_width sign j z hz
  rw [hzu] at hwidth
  exact hwidth.trans ((div_le_one hpos).mpr hconstant)

/-- One permitted threshold supplies absolute real and logarithmic floors
on every original room, together with a common angular error and strip. -/
theorem exists_coupled_threshold_room_bounds (base : CoupledFarThreshold G)
    (U L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re →
        U < z.re ∧ (A.test i).geometry.error.value z.re ≤ δ ∧ |z.im| ≤ 1 ∧
        ∀ l, j ≤ l → L ≤ (((A.test i).geometry.determination sign j).logarithm l z).re := by
  obtain ⟨floorFar, hbase, hfloor⟩ := exists_coupled_threshold_real_floor base U
  obtain ⟨heightFar, hfloorFar, hheight⟩ :=
    exists_coupled_threshold_error_and_height floorFar hδ
  let far := enlargeCoupledFarThreshold heightFar (L + δ)
  refine ⟨far, fun i u h => hbase i u (hfloorFar i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j z hz hready
  have hstart : (A.test i).path.start < z.re := by
    apply (A.test i).geometry.path_start.trans_lt
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hreadyHeight := raiseComparisonThreshold_ready_base hready
  obtain ⟨herror, hstrip⟩ := hheight i z.re hreadyHeight
    (by simpa only [(A.test i).geometry.common_start] using hz.1)
  refine ⟨hfloor i z.re hstart.le (hfloorFar i z.re hreadyHeight), herror,
    hstrip sign j z rfl hz, ?_⟩
  intro l hl
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons l
  have hlog := raiseComparisonThreshold_level hready he
  rw [hexpr] at hlog
  change L + δ ≤ (A.test i).path.referenceLog l z.re at hlog
  have hreal := (abs_le.mp ((A.test i).geometry.angular_real sign j l z hl hz)).1
  linarith

end Hilbert16.PackageProofs.HolomorphicProxies
