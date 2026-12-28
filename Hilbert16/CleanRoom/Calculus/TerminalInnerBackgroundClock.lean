import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalJoinClock
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.DefectPropagation
import Hilbert16.Separation.InnerBackgroundDecay
import Hilbert16.Separation.InnerProxyControl
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.InnerSourceCosts
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.InnerProxiesExist
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.SecondaryCosine
/-! # Clock bounds in the inner band defects

Inward cutoff and join costs absorb the exponential rate loss of the
background derivatives. The finitely many background terms share a defect
bound at each inner level, on thresholds with the original clock allowance.
Source: `03-separation.tex:379–412,630–704,765–794`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

/-- The inward cutoff paths pay the rate loss and retain the double-exponential lower cost. -/
theorem exists_inward_cutoff_absorption_threshold_at_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) (q : Fin m) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) {v : ℝ}
    (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → j ≤ q → ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < j)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < j → F.coefficient r l = 0)
        (cosineNode : Option (Fin m)) (hlater : ∀ l, cosineNode = some l → j ≤ l),
        s.mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          D * (A.test i).path.referenceLog q z.re ≤ (c / 2) * s.cost z ∧
            Real.exp (Real.exp z.re) ≤ s.cost z := by
  obtain ⟨base, baseClock, hbase, hcost⟩ := exists_inward_cutoff_cost_threshold_inputs_clockWithin G I hc clock
  obtain ⟨K, hK, hreference⟩ := exists_secondary_reference_log_bound A
  let level := max 1 (2 * D * K / c)
  have hlevel : 1 ≤ level := le_max_left _ _
  let far := enlargeCoupledFarThresholdClockFree base level
  refine ⟨far, baseClock.enlargeClockFree _, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j s hcomparison hjp rule r hrj hr hbefore cosineNode hlater hmechanism
    z hband hside hready hnonzero
  obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
  have hcost' := hcost i sign j s hcomparison rule r hrj hr hbefore cosineNode hlater
    hmechanism child hpositive hchildbefore z hband hside
    (raiseComparisonThreshold_ready_base hready) hnonzero
  let f := (A.test i).path.referenceLog child z.re
  let fp := (A.test i).path.referenceLog q z.re
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
  have hf := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at hf
  change level ≤ f at hf
  have hf1 : 1 ≤ f := hlevel.trans hf
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have horder := referenceLog_antitone_of_clockFree_enlargement base (zero_le_one.trans hlevel) hready
  have hlog := hreference i r child q z.re hstart hr (hrj.le.trans hjp) hchildbefore horder
  have hfp := (A.test i).geometry.reference_positive sign j q z.re hband.1
  have hupper : fp ≤ K * Real.exp f := by
    have h := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by linarith : 0 < 1 + fp), Real.exp_add,
      Real.exp_log (zero_lt_one.trans hK)] at h
    change 1 + fp ≤ Real.exp f * K at h
    nlinarith
  have hscalar : D * K ≤ c / 2 * Real.exp f := by
    have hraw : 2 * D * K / c ≤ f := (le_max_right _ _).trans hf
    have hmul := (div_le_iff₀ hc).mp hraw
    have hexp : f ≤ Real.exp f := by linarith [Real.add_one_le_exp f]
    have hpay := mul_le_mul_of_nonneg_left hexp hc.le
    nlinarith
  have habsorb : D * fp ≤ c / 2 * s.cost z := by
    calc
      _ ≤ D * (K * Real.exp f) := mul_le_mul_of_nonneg_left hupper hD
      _ = (D * K) * Real.exp f := by ring
      _ ≤ (c / 2 * Real.exp f) * Real.exp f :=
        mul_le_mul_of_nonneg_right hscalar (Real.exp_pos f).le
      _ = c / 2 * Real.exp (2 * f) := by
        rw [mul_assoc, ← Real.exp_add, show f + f = 2 * f by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost' (by positivity)
  have hclock := exp_le_referenceLog_of_clockFree_enlargement base (zero_le_one.trans hlevel) hready
    (path_start_lt_of_band_mem (A.test i).geometry hband) child
  exact ⟨habsorb, (Real.exp_le_exp.mpr (by change Real.exp z.re ≤ 2 * f; linarith)).trans hcost'⟩

/-- Any actual join source in an earlier original band absorbs a fixed
exponential rate loss, with a common double-exponential cost remaining. -/
theorem exists_join_source_absorption_threshold_at_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) (q : Fin m) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) {v : ℝ}
    (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → j ≤ q → ∀ t (ht : t < j), s.mechanism = .join t ht → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          D * (A.test i).path.referenceLog q z.re ≤ (c / 2) * s.cost z ∧
            Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ s.cost z := by
  let Q := CoupledQuantitativeControl.ofInputs I
    (fun positive => Classical.choice (exists_coupled_inner_proxies G I positive))
  obtain ⟨base, baseClock, hbase, hcost⟩ := exists_joinCost_reference_threshold_clockWithin G Q clock hc
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine (c / 2) 1 (2 * D) 0 0
    (by positivity) zero_lt_one
  let far := enlargeCoupledFarThresholdClockFree base (2 * T)
  have hlevel : 0 ≤ 2 * T := by linarith
  refine ⟨far, baseClock.enlargeClockFree _, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j s hcomparison hjp t ht hmechanism z hband hready hnonzero
  let f := (A.test i).path.referenceLog t z.re
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons t
  have hf := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at hf
  change 2 * T ≤ f at hf
  have hscalar : D * f ≤ c / 2 * Real.exp (f / 2) := by
    have h := hT (f / 2) (by linarith)
    norm_num at h
    nlinarith
  have hcomp := s.cost_comparison z hband (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcomp
  change s.costLower * (A.test i).path.joinCost t z.re ≤ s.cost z at hcomp
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hband
  have hnonneg : 0 ≤ (A.test i).path.joinCost t z.re :=
    div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign t z.re (far.room_ready i z.re hstart hready sign t)).le
  have hU : Real.exp (f / 2) ≤ s.cost z :=
    (hcost i t z.re (raiseComparisonThreshold_ready_base hready) hstart).trans
      ((mul_le_mul_of_nonneg_right hcomparison hnonneg).trans hcomp)
  have horder := referenceLog_antitone_of_clockFree_enlargement base hlevel hready
  have hfp := horder (ht.le.trans hjp)
  have hclock := exp_le_referenceLog_of_clockFree_enlargement base hlevel hready ((A.test i).geometry.path_start.trans_lt hstart) t
  constructor
  · exact (mul_le_mul_of_nonneg_left hfp hD).trans
      (hscalar.trans (mul_le_mul_of_nonneg_left hU (by positivity)))
  · exact (Real.exp_le_exp.mpr (by linarith)).trans hU

/-- One common permitted threshold absorbs the rate loss for either actual
source mechanism, retaining its original-band inward restriction. -/
theorem exists_inward_source_absorption_threshold_at_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) (q : Fin m) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) {v : ℝ}
    (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → j ≤ q → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          D * (A.test i).path.referenceLog q z.re ≤ (c / 2) * s.cost z ∧
            Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ s.cost z := by
  obtain ⟨cutoff, cutoffClock, hbase, hcutoff⟩ := exists_inward_cutoff_absorption_threshold_at_clockWithin G I q hc hD clock
  obtain ⟨join, joinClock, _, hjoin⟩ := exists_join_source_absorption_threshold_at_clockWithin G I q hc hD clock
  let threshold : RateThreshold m := ⟨cutoff.threshold.comparisons ++ join.threshold.comparisons⟩
  have hleft {i : ι} {u : ℝ} (h : threshold.Ready (A.test i).path u) :
      cutoff.threshold.Ready (A.test i).path u :=
    fun e he => h e (List.mem_append_left _ he)
  have hright {i : ι} {u : ℝ} (h : threshold.Ready (A.test i).path u) :
      join.threshold.Ready (A.test i).path u :=
    fun e he => h e (List.mem_append_right _ he)
  let far : CoupledFarThreshold G := {
    threshold := threshold
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact cutoff.expressions e he
      · exact join.expressions e he
    packet_ready := fun i u h => cutoff.packet_ready i u (hleft h) }
  refine ⟨far, clockValuesAtMost_combine cutoffClock joinClock, fun i u h => hbase i u (hleft h), ?_⟩
  intro i sign j s hcomparison hjp z hband hside hready hnonzero
  cases hmechanism : s.mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨habsorb, hcost⟩ := hcutoff i sign j s hcomparison hjp rule r hrj hr hbefore
      cosineNode hlater hmechanism z hband hside (hleft hready) hnonzero
    exact ⟨habsorb, (Real.exp_le_exp.mpr (by linarith [Real.exp_pos z.re])).trans hcost⟩
  | join t ht =>
    exact hjoin i sign j s hcomparison hjp t ht hmechanism z hband (hright hready) hnonzero

/-- The actual estimate of an individual source decays uniformly after
multiplication by a fixed exponential rate loss. -/
theorem exists_inward_source_decay_threshold_at_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) (q : Fin m) {D : ℝ} (hD : 0 ≤ D) {v : ℝ}
    (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        G.bounds.sourcePrecision ≤ s.costLower → G.bounds.sourcePrecision ≤ s.precision →
        s.prefactor ≤ G.bounds.constant → j ≤ q → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re →
          Real.exp (D * (A.test i).path.referenceLog q z.re) * ‖s.value z‖ ≤ K * Real.exp (-z.re) := by
  let c := G.bounds.sourcePrecision
  have hc : 0 < c := G.bounds.sourcePrecision_positive
  obtain ⟨far, farClock, hbase, habsorb⟩ := exists_inward_source_absorption_threshold_at_clockWithin G I q hc hD clock
  let amplitude := ((c / 2) * (1 / 2 : ℝ))⁻¹
  have ha : 0 < amplitude := inv_pos.mpr (mul_pos (by positivity) (by norm_num))
  let K := G.bounds.constant * amplitude
  refine ⟨far, K, mul_pos G.bounds.constant_positive ha, farClock, hbase, ?_⟩
  intro i sign j s hcomparison hprecision hprefactor hjp z hband hside hready
  by_cases hzero : s.value z = 0
  · rw [hzero, norm_zero, mul_zero]
    exact mul_nonneg (mul_pos G.bounds.constant_positive ha).le (Real.exp_pos _).le
  have hU := s.cost_positive z hband (far.packet_ready i z.re hready) hzero
  obtain ⟨hloss, hcost⟩ := habsorb i sign j s hcomparison hjp z hband hside hready hzero
  have hspare : Real.exp (-(c / 2) * s.cost z) ≤ amplitude * Real.exp (-z.re) :=
    spare_cost_le_exp_neg_of_double_exponential (by positivity) (by norm_num) hcost
  have hprecisionU := mul_le_mul_of_nonneg_right hprecision hU.le
  calc
    _ ≤ Real.exp (D * (A.test i).path.referenceLog q z.re) *
        (s.prefactor * Real.exp (-s.precision * s.cost z)) :=
      mul_le_mul_of_nonneg_left (s.estimate z hband (far.packet_ready i z.re hready)) (Real.exp_pos _).le
    _ = s.prefactor * Real.exp (D * (A.test i).path.referenceLog q z.re + -s.precision * s.cost z) := by
      rw [Real.exp_add]
      ring
    _ ≤ s.prefactor * Real.exp (-(c / 2) * s.cost z) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by change c * s.cost z ≤ _ at hprecisionU; linarith))
        s.prefactor_positive.le
    _ ≤ G.bounds.constant * (amplitude * Real.exp (-z.re)) :=
      mul_le_mul hprefactor hspare (Real.exp_pos _).le G.bounds.constant_positive.le
    _ = K * Real.exp (-z.re) := by dsimp only [K]; ring

/-- Each actual current background has a uniform decaying defect after the
same rate loss, using the supplied finite source count and precision. -/
theorem exists_band_background_decay_threshold_at_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) (q : Fin m) {D : ℝ} (hD : 0 ≤ D) {v : ℝ}
    (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re → j ≤ q →
        (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        Real.exp (D * (A.test i).path.referenceLog q z.re) *
          ‖pathDefect (fun w => ((A.test i).geometry.determination sign j).background w r) z‖ ≤
          K * Real.exp (-z.re) := by
  obtain ⟨far, K, hK, farClock, hbase, hsource⟩ := exists_inward_source_decay_threshold_at_clockWithin G I q hD clock
  refine ⟨far, (G.bounds.sourceCount + 1 : ℝ) * K, mul_pos (by positivity) hK, farClock, hbase, ?_⟩
  intro i sign j r z hband hside hjp hanchor hready
  let S := backgroundPathSources_inputs G I i sign j r
  have hcount : S.count ≤ G.bounds.sourceCount :=
    G.bounds.source_count i sign j (.background sign j r) _ [] I.zeroth .path
  have hterm (a : Fin S.count) :
      Real.exp (D * (A.test i).path.referenceLog q z.re) * ‖(S.source a).value z‖ ≤
        K * Real.exp (-z.re) :=
    hsource i sign j (S.source a)
      (G.bounds.source_cost_lower i sign j (.background sign j r) _ [] I.zeroth .path a)
      (G.bounds.source_precision i sign j (.background sign j r) _ [] I.zeroth .path a)
      (G.bounds.source_prefactor i sign j (.background sign j r) _ [] I.zeroth .path a)
      hjp z hband hside hready
  rw [band_background_defect_eq_sources_inputs G I ⟨hband, hside⟩
    ⟨hanchor, far.packet_ready i z.re hready⟩]
  change Real.exp _ * ‖∑ a, (S.source a).value z‖ ≤ _
  calc
    _ ≤ Real.exp (D * (A.test i).path.referenceLog q z.re) * ∑ a, ‖(S.source a).value z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ a, Real.exp (D * (A.test i).path.referenceLog q z.re) * ‖(S.source a).value z‖ :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ _a : Fin S.count, K * Real.exp (-z.re) := Finset.sum_le_sum fun a _ => hterm a
    _ = (S.count : ℝ) * (K * Real.exp (-z.re)) := by simp
    _ ≤ (G.bounds.sourceCount + 1 : ℝ) * (K * Real.exp (-z.re)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hcount)
        (mul_nonneg hK.le (Real.exp_pos _).le)
    _ = _ := by ring

/-- One common exponential envelope controls actual retained logarithms,
actual retained scales, and the immediately preceding logarithm. -/
theorem exists_inward_band_defect_decay_threshold_at_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) (q : Fin m) {v : ℝ}
    (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j base r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re → j ≤ q →
        q.val ≤ base.val + 1 → base ≤ r → (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (((A.test i).geometry.determination sign j).logarithm r) z‖ ≤
            K * Real.exp (-z.re) ∧
          (q ≤ r → ‖pathDefect (((A.test i).geometry.determination sign j).scale r) z‖ ≤
            K * Real.exp (-z.re)) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_defect_multiplier F
  obtain ⟨background, K, hK, backgroundClock, hbase, hbackground⟩ :=
    exists_band_background_decay_threshold_at_clockWithin G I q hD.le clock
  obtain ⟨control, controlClock, hcontrol, herror⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin background backgroundClock zero_lt_one
  let far := enlargeCoupledFarThresholdClockFree control 1
  refine ⟨far, (m + 1 : ℝ) * K, mul_pos (by positivity) hK,
    controlClock.enlargeClockFree _, fun i u h => hbase i u (hcontrol i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j base r z hband hside hjp hpbase hbr hanchor hready
  have hready0 := raiseComparisonThreshold_ready_base hready
  have hreadyBackground := hcontrol i z.re hready0
  have horder := referenceLog_antitone_of_clockFree_enlargement control zero_le_one hready
  have herr := (herror i z.re hready0
    ( (A.test i).geometry.commonStart_lt_of_mem_room hband)).1
  have hpoint (l : Fin m) := hbackground i sign j l z hband hside hjp hanchor hreadyBackground
  have hsum : Real.exp (D * (A.test i).path.referenceLog q z.re) *
      backgroundDefectMass (A.test i).geometry sign j base z ≤
        ((m + 1 : ℝ) * K) * Real.exp (-z.re) := by
    classical
    unfold backgroundDefectMass
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _l ∈ Finset.univ.filter (base ≤ ·), K * Real.exp (-z.re) :=
        Finset.sum_le_sum fun l _ => hpoint l
      _ ≤ ∑ _l : Fin m, K * Real.exp (-z.re) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg hK.le (Real.exp_pos _).le)
      _ = (m : ℝ) * (K * Real.exp (-z.re)) := by simp
      _ ≤ (m + 1 : ℝ) * (K * Real.exp (-z.re)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK.le (Real.exp_pos _).le)
      _ = _ := by ring
  obtain ⟨hlog, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign j q base r z
    hband hjp hpbase hbr horder herr
  exact ⟨hlog.trans hsum, fun hpr => (hscale hpr).trans hsum⟩

#print axioms exists_inward_band_defect_decay_threshold_at_clockWithin

end Hilbert16.CleanRoom
