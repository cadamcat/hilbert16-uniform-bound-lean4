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
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalJoinClock
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.InnerCollarDefects
import Hilbert16.Separation.InnerProxyControl
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.InnerProxiesExist
import Hilbert16.Separation.SourceGeometry
/-! # Clock bounds in the inner comparison estimates

The growth and join comparisons at intermediate bands use the reference
logarithms and their gaps. They preserve the clock allowance of the
coupling before the holomorphic correction.
Source: `03-separation.tex:321–433,630–704,765–794`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- A numerical enlargement with nonnegative gap thresholds bounds every
reference logarithm below by the smallest logarithm. -/
theorem exp_le_referenceLog_of_clockFree_enlargement (base : CoupledFarThreshold G)
    {level : ℝ} (nonnegative : 0 ≤ level) {i : ι} {u : ℝ}
    (ready : (enlargeCoupledFarThresholdClockFree base level).threshold.Ready (A.test i).path u)
    (started : (A.test i).path.start < u) (j : Fin m) :
    Real.exp u ≤ (A.test i).path.referenceLog j u := by
  let P := (A.test i).path
  have last : j ≤ P.smallestNode := by
    have := j.isLt
    have := P.smallest_last
    change j.val ≤ P.smallestNode.val
    omega
  rw [← P.smallest_log u started]
  exact referenceLog_antitone_of_clockFree_enlargement base nonnegative ready last

/-- Two permitted thresholds with the same clock allowance retain it under combination. -/
theorem clockValuesAtMost_combine {base other : CoupledFarThreshold G} {v : ℝ}
    (left : ClockValuesAtMost base.threshold v) (right : ClockValuesAtMost other.threshold v) :
    ClockValuesAtMost (combineCoupledFarThreshold base other).threshold v := by
  change ClockValuesAtMost ⟨base.threshold.comparisons ++ other.threshold.comparisons⟩ v
  simpa only [max_self] using clockValuesAtMost_append left right

/-- Combining the finitely many levels also keeps the common clock allowance. -/
theorem clockValuesAtMost_combineLevels {base : CoupledFarThreshold G} {family : Fin m → CoupledFarThreshold G}
    {v : ℝ} (left : ClockValuesAtMost base.threshold v)
    (right : ∀ q, ClockValuesAtMost (family q).threshold v) :
    ClockValuesAtMost (combineCoupledFarThresholds base family).threshold v := by
  intro e he clock
  rcases List.mem_append.mp he with he | he
  · exact left e he clock
  · obtain ⟨q, _, he⟩ := List.mem_flatMap.mp he
    exact right q e he clock

/-- The exponential join-error comparisons preserve the clock allowance. -/
theorem exists_adjacent_band_join_estimate_at_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) (q : Fin m) {v : ℝ}
    (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (D : ℝ), 0 < D ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < q) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → q.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog q z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) ∧
        (q ≤ r → ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog q z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  obtain ⟨base, baseClock, hbase, herror⟩ := exists_coupled_threshold_error_and_height_clockWithin I.far clock zero_lt_one
  let far := enlargeCoupledFarThresholdClockFree base 1
  refine ⟨far, D, hD, baseClock.enlargeClockFree _, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hjnext : j.val + 1 < m := by have := q.isLt; change j.val < q.val at hj; omega
  let next : Fin m := ⟨j.val + 1, hjnext⟩
  have hnext : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain := by
    apply (A.test i).geometry.entering_overlap sign next hnext
    simpa only [hprev] using hz
  have hnextp : next ≤ q := by
    change j.val + 1 ≤ q.val
    exact Nat.succ_le_of_lt hj
  have hbackground (l : Fin m) (_hrl : r ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).geometry.determination sign next).background z l‖ ≤
      G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) := by
    have h := G.bounds.background_join i sign j hjnext l z hz (far.packet_ready i z.re hready)
    rw [(E i).background_identity sign j l z hz.1,
      (E i).background_identity sign next l z hz'] at h
    exact h
  obtain ⟨hlog, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign sign j next q r r z
    (G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re))
    hz.1 hz' hj.le hnextp hpr le_rfl
    (referenceLog_antitone_of_clockFree_enlargement base zero_le_one hready)
    (herror i z.re (raiseComparisonThreshold_ready_base hready)
      ((A.test i).geometry.commonStart_lt_of_mem_room hz.1)).1
    (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le) hbackground
  have heq : Real.exp (D * (A.test i).path.referenceLog q z.re) *
      (G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) =
      G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog q z.re -
        G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) := by
    rw [sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  exact ⟨hlog.trans_eq heq, fun h => (hscale h).trans_eq heq⟩

/-- Damping of the common cutoff derivative loss uses an absolute numerical threshold. -/
theorem exists_join_damping_threshold_at_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) (q : Fin m) (base : CoupledFarThreshold G) {D v : ℝ} (hD : 0 ≤ D)
    (clock : ClockValuesAtMost I.far.threshold v) (baseClock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, j ≤ q → far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp (D * (A.test i).path.referenceLog q u - G.bounds.joinPrecision * (A.test i).path.joinCost j u +
          I.cutoffLoss.value u * (A.test i).path.joinCost j u) ≤ 2 * Real.exp (-u) := by
  have hbeta : 0 < G.bounds.joinPrecision / 4 := div_pos G.bounds.joinPrecision_positive (by norm_num)
  let Q := CoupledQuantitativeControl.ofInputs I
    (fun hp => Classical.choice (exists_coupled_inner_proxies G I hp))
  obtain ⟨join, joinClock, _, hjoin⟩ := exists_joinCost_reference_threshold_clockWithin G Q clock hbeta
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine 1 1 (2 * D) 0 0 zero_lt_one zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp (I.cutoffLoss.tends_zero.eventually (gt_mem_nhds hbeta))
  let combined := combineCoupledFarThreshold base join
  let level := max (2 * T) (Real.exp U)
  have hlevel : 0 ≤ level := (Real.exp_pos U).le.trans (le_max_right _ _)
  let far := enlargeCoupledFarThresholdClockFree combined level
  refine ⟨far, (clockValuesAtMost_combine baseClock joinClock).enlargeClockFree _, fun _ _ h => (combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base h)).1, ?_⟩
  intro i j u hjp hready hstart
  have hcombined := raiseComparisonThreshold_ready_base hready
  have hjoinReady := (combineCoupledFarThreshold_ready hcombined).2
  let P := (A.test i).path
  let f := P.referenceLog j u
  let J := P.joinCost j u
  let V := (G.bounds.joinPrecision / 4) * J
  have hscalar : D * f ≤ Real.exp (f / 2) := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have hf := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at hf
    change level ≤ f at hf
    have h := hT (f / 2) (by have := (le_max_left _ _).trans hf; linarith)
    norm_num at h
    nlinarith
  have hclock := exp_le_referenceLog_of_clockFree_enlargement combined hlevel hready ((A.test i).geometry.path_start.trans_lt hstart) j
  have hupper := hjoin i j u hjoinReady hstart
  have horder := referenceLog_antitone_of_clockFree_enlargement combined hlevel hready
  have hfixed : D * P.referenceLog q u ≤ V :=
    (mul_le_mul_of_nonneg_left (horder hjp) hD).trans (hscalar.trans hupper)
  have hu : U ≤ u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
    have heval := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at heval
    change level ≤ P.referenceLog P.smallestNode u at heval
    rw [P.smallest_log u ((A.test i).geometry.path_start.trans_lt hstart)] at heval
    exact Real.exp_le_exp.mp ((le_max_right _ _).trans heval)
  have hloss := (hU u hu).le
  have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive true j u (far.room_ready i u hstart hready true j)).le
  have hV : 0 ≤ V := mul_nonneg hbeta.le hJ
  have hspare : Real.exp (-V) ≤ 2 * Real.exp (-u) := by
    have hcost : Real.exp ((1 / 2 : ℝ) * Real.exp u) ≤ V :=
      (Real.exp_le_exp.mpr (by change (1 / 2 : ℝ) * Real.exp u ≤ f / 2; linarith)).trans hupper
    have h := spare_cost_le_exp_neg_of_double_exponential zero_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hcost
    norm_num at h
    exact h
  apply (Real.exp_le_exp.mpr ?_).trans hspare
  have hpay := mul_le_mul_of_nonneg_right hloss hJ
  change D * P.referenceLog q u - G.bounds.joinPrecision * J + I.cutoffLoss.value u * J ≤ -V
  dsimp only [V] at *
  nlinarith

/-- Both smallness bounds for adjacent logarithms hold with the same clock allowance. -/
theorem exists_adjacent_logarithm_decay_at_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) (q : Fin m) {v : ℝ}
    (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < q) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → q.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            K * Real.exp (-z.re) ∧
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤ 1 := by
  obtain ⟨comparison, D, hD, comparisonClock, hQ, hcomparison⟩ :=
    exists_adjacent_band_join_estimate_at_clockWithin G I q clock
  obtain ⟨damping, dampingClock, hdampingBase, hdamping⟩ :=
    exists_join_damping_threshold_at_clockWithin G I q comparison hD.le clock comparisonClock
  let K := 2 * G.bounds.constant
  let far := enlargeCoupledFarThresholdClockFree damping K
  have hK : 0 < K := mul_pos (by norm_num) G.bounds.constant_positive
  refine ⟨far, K, hK, dampingClock.enlargeClockFree _, fun i u h => hQ i u
    (hdampingBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hbase := raiseComparisonThreshold_ready_base hready
  have hcompare := hdampingBase i z.re hbase
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hz.1
  have hcost : 0 ≤ (A.test i).path.joinCost j z.re := div_nonneg (Real.exp_pos _).le
    (((A.test i).geometry.rates_positive sign j z.re
      (far.room_ready i z.re hstart hready sign j)).le)
  have hloss : 0 ≤ I.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re :=
    mul_nonneg (I.cutoffLoss.nonnegative _) hcost
  have hbound : ‖((A.test i).geometry.determination sign j).logarithm r z -
      ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
        K * Real.exp (-z.re) := by
    calc
      _ ≤ G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog q z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) :=
        (hcomparison i sign j hj r z hz hpr hcompare).1
      _ ≤ G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog q z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost j z.re +
            I.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right hloss))
          G.bounds.constant_positive.le
      _ ≤ G.bounds.constant * (2 * Real.exp (-z.re)) :=
        mul_le_mul_of_nonneg_left (hdamping i j z.re hj.le hbase hstart)
          G.bounds.constant_positive.le
      _ = _ := by dsimp only [K]; ring
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
  have heval := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at heval
  change K ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode z.re at heval
  rw [(A.test i).path.smallest_log z.re ((A.test i).geometry.path_start.trans_lt hstart)] at heval
  have hsmall : K * Real.exp (-z.re) ≤ 1 := by
    simpa only [Real.exp_neg, div_eq_mul_inv] using
      (div_le_one (Real.exp_pos z.re)).mpr heval
  exact ⟨hbound, hbound.trans hsmall⟩

/-- The original inward cutoff sources have a numerical cost lower bound. -/
theorem exists_inward_cutoff_cost_threshold_inputs_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) {c v : ℝ} (hc : 0 < c)
    (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < j)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < j → F.coefficient r l = 0)
        (cosineNode : Option (Fin m)) (hlater : ∀ l, cosineNode = some l → j ≤ l),
        s.mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          Real.exp (2 * (A.test i).path.referenceLog child z.re) ≤ s.cost z := by
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  let Q := CoupledQuantitativeControl.ofInputs I
    (fun hp => Classical.choice (exists_coupled_inner_proxies G I hp))
  obtain ⟨base, baseClock, hbase, _, hlog⟩ := exists_inward_cutoff_log_threshold_clockWithin G Q clock
  obtain ⟨base', K, hK, baseClock', hbase', hcosine⟩ := exists_secondary_cosine_threshold_clockWithin base Q baseClock
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine a (2 * (A.commonBound + 1))
    (2 + (I.bufferPower : ℝ))
    ((R.taylorOrder + 2 : ℝ) * A.commonBound + 1 +
      (I.bufferPower : ℝ) * Real.log K - Real.log c)
    (I.bufferPower + 5) ha (by linarith [A.commonBound_positive])
  let far := enlargeCoupledFarThresholdClockFree base' T
  refine ⟨far, baseClock'.enlargeClockFree _, fun i u h => hbase i u (hbase' i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j s hcomparison rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore z hband hside hready hnonzero
  have hjchild := cutoff_leading_at_or_after_band hpositive hbefore
  have hready' := raiseComparisonThreshold_ready_base hready
  have hready0 := hbase' i z.re hready'
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
  have hfT := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog child z.re at hfT
  let f := (A.test i).path.referenceLog child z.re
  let g := (((A.test i).geometry.determination sign j).logarithm r z).re
  let H := -1 - (I.bufferPower : ℝ) * (f + Real.log K)
  have hf1 : 1 ≤ f := hT1.trans hfT
  have hH : H ≤ 0 := by
    have hlogK := Real.log_nonneg hK.le
    have hproduct : 0 ≤ (I.bufferPower : ℝ) * (f + Real.log K) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    dsimp only [H]
    linarith
  have hleading := hlog i sign j r child z hband hside hready0 hr hrj hjchild
    hpositive hchildbefore
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (I.bufferPower + 5) :=
    mul_pos (by linarith [A.commonBound_positive]) (pow_pos (by linarith) _)
  have hnum := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcoeff r child hpositive) (Real.exp_pos f).le) hden.le
  have hloglower : a * Real.exp f /
      (2 * (A.commonBound + 1) * (1 + f) ^ (I.bufferPower + 5)) -
        (R.taylorOrder + 2 : ℝ) * A.commonBound ≤ g :=
    (sub_le_sub_right hnum _).trans hleading
  have hscalar := hT f hfT
  have hlogcost : 2 * f ≤ Real.log c + g + H := by
    dsimp only [H]
    linarith
  have hcost := s.cost_comparison z hband (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcost
  have hbaseline : Real.exp (2 * f) ≤ c *
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change Real.exp (2 * f) ≤ c * Real.exp g
      calc
        _ ≤ Real.exp (Real.log c + g) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log hc]
    | some l =>
      have hcos := hcosine i sign j r child l z hband hready' hr hrj (hlater l rfl) hchildbefore
      change Real.exp H ≤ Real.cos _ at hcos
      change Real.exp (2 * f) ≤ c * (Real.exp g * Real.cos _)
      calc
        _ ≤ Real.exp (Real.log c + g + H) := Real.exp_le_exp.mpr hlogcost
        _ = c * (Real.exp g * Real.exp H) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hc]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) hc.le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    have hproduct := (Real.exp_pos (2 * f)).trans_le hbaseline
    exact ((mul_pos_iff_of_pos_left hc).mp hproduct).le
  exact hbaseline.trans ((mul_le_mul_of_nonneg_right hcomparison hbasenonneg).trans hcost)

#print axioms exists_adjacent_logarithm_decay_at_clockWithin
#print axioms exists_inward_cutoff_cost_threshold_inputs_clockWithin

end Hilbert16.CleanRoom
