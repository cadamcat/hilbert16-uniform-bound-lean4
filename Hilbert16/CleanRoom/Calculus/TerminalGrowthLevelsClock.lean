import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.InnerFinal
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoupledPieceGrowth
import Hilbert16.Separation.Pending.CoupledValueNearBand
import Hilbert16.Separation.Pending.InnerGoodBandPiece
import Hilbert16.Separation.Pending.InnerGoodProxyDomain
import Hilbert16.Separation.Pending.InnerPriorFirst
import Hilbert16.Separation.Pending.InnerPriorNext
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.UniformFamilies
/-! # The initial and successive growth bounds with clock allowances

The estimates at each level carry both their horizontal widths and
the clock values of their readiness comparisons. At the first level
the raw packet gives the bound. Going to the next level appends a
numerical threshold for the proxy error and retains the other clocks.
Source: `03-separation.tex:435–500,1376–1394`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

open private eventually_poly_le_exp logPlusNorm_add_le_bound from Hilbert16.Separation.Pending.InnerPriorFirst
open private logPlusNorm_nonneg absorb_log_constant from Hilbert16.Separation.Pending.InnerPriorNext

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

/-- The prior growth at an inner level past a width at most `S` from the window start (`InnerPriorGrowth` with its
width bounded). Source: 03-separation.tex:91–112, 443–447, 450–458. -/
def InnerPriorGrowthAtClock (G : CoupledFamily A E p ell) (M : CoupledInnerProxies G)
    (q : Fin m) (S v : ℝ) : Prop :=
  ∃ (K s : ℝ) (H : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ S ∧ ClockValuesAtMost H v ∧
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    (∀ i z, z ∈ innerGoodDomain (A.test i).geometry q →
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → H.Ready (A.test i).path z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * (M.scale i q z).re + K * (1 + (A.test i).path.enteringExceptional q)) ∧
    (∀ i u, (A.test i).workingAnchor - R.backstep + s ≤ u → H.Ready (A.test i).path u →
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u →
      ∀ z ∈ innerGoodDomain (A.test i).geometry q, z.re = u →
        logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i q z).re + K)

/-- The propagated growth at an inner level past a width at most `S` from the window start (`InnerLevelGrowth` with
its width bounded). Source: 03-separation.tex:91–112, 450–481. -/
def InnerLevelGrowthAtClock (G : CoupledFamily A E p ell) (M : CoupledInnerProxies G)
    (q : Fin m) (hq : q < p) (S v : ℝ) : Prop :=
  ∃ (K s : ℝ) (H : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ S ∧ ClockValuesAtMost H v ∧
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∀ i z, z ∈ innerGoodDomain (A.test i).geometry q →
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → H.Ready (A.test i).path z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * (M.scale i (innerNext p q hq) z).re + K * (A.test i).path.exceptional q

/-- The safe-column improvement at an inner level past a width at most `S` from the window start (`InnerLevelSafe`
with its width bounded). Source: 03-separation.tex:91–112, 483–497. -/
def InnerLevelSafeAtClock (G : CoupledFamily A E p ell) (M : CoupledInnerProxies G)
    (q : Fin m) (hq : q < p) (S v : ℝ) : Prop :=
  ∃ (K s : ℝ) (H : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ S ∧ ClockValuesAtMost H v ∧
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∀ i u, (A.test i).workingAnchor - R.backstep + s ≤ u → H.Ready (A.test i).path u →
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u →
      ∀ z ∈ innerGoodDomain (A.test i).geometry q, z.re = u →
        logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i (innerNext p q hq) z).re

/-- The first band's growth needs only the proxy clock allowance. -/
theorem innerPriorGrowth_within_first_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq0 : q.val = 0) {v : ℝ}
    (clock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v) :
    InnerPriorGrowthAtClock G (Q.inner_proxies hp) q 0 v := by
  have hq : q < p := by have hp' := hp; omega
  let M := Q.inner_proxies hp
  let B : ℝ := G.bounds.constant + ∑ l, |ell l|
  have hsum : 0 ≤ ∑ l, |ell l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 < B := by dsimp [B]; linarith [G.bounds.constant_positive]
  have hlog : 0 ≤ Real.log (1 + G.commonBound) :=
    Real.log_nonneg (by linarith [G.commonBound_positive])
  let K : ℝ := 2 * B + Real.log (1 + G.commonBound) + 1
  have hK : 0 < K := by dsimp [K]; linarith
  have hKB : B ≤ K := by dsimp [K]; linarith
  have hKbuffer : 2 * B + Real.log (1 + G.commonBound) ≤ K := by
    dsimp [K]
    linarith
  have hKadd : B + Real.log (1 + G.commonBound) ≤ K := by
    dsimp [K]
    linarith


  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp 2 Q.bufferPower)
  let T : ℝ := max 1 T₀
  have hTone : 1 ≤ T := le_max_left _ _
  have hpoly : ∀ f : ℝ, T ≤ f → 2 * (1 + f) ^ Q.bufferPower ≤ Real.exp f := by
    intro f hf
    exact hT₀ f ((le_max_right _ _).trans hf)
  let Hfloor : RateThreshold m := ⟨[(RateExpression.logarithm q, T)]⟩
  have hfloorExpressions : ∀ e ∈ Hfloor.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    simp only [Hfloor, List.mem_singleton] at he
    rcases he with rfl
    obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons q
    exact ⟨t, ht, hte.symm⟩

  have herrorEvent : ∀ᶠ u in atTop, M.error.value u ≤ 1 := by
    filter_upwards [M.error.tends_zero.eventually (eventually_lt_nhds zero_lt_one)] with u hu
    exact hu.le
  obtain ⟨uError, hError⟩ := Filter.eventually_atTop.1 herrorEvent

  let last : Fin m := ⟨m - 1, by have hp' := p.isLt; omega⟩
  let Hclock : RateThreshold m := ⟨[(RateExpression.logarithm last, Real.exp uError)]⟩
  have hclockExpressions : ∀ e ∈ Hclock.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    simp only [Hclock, List.mem_singleton] at he
    rcases he with rfl
    obtain ⟨t, ht, hte⟩ := Q.clock_comparison
    exact ⟨t, ht, by simpa [last] using hte.symm⟩
  -- the far threshold of the proxies, the level floor and the error position, read at the point
  let Hz : RateThreshold m := ⟨M.far.threshold.comparisons ++ Hfloor.comparisons ++ Hclock.comparisons⟩
  have hHz : ∀ e ∈ Hz.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    gate_append (gate_append M.far.expressions hfloorExpressions) hclockExpressions
  let s : ℝ := 0
  have hs : 0 ≤ s := le_rfl

  have hpoint (i : ι) {z : ℂ}
      (hz : z ∈ innerGoodDomain (A.test i).geometry q)
      (hwleft : (A.test i).workingAnchor - R.backstep + s ≤ z.re)
      (hzready : Hz.Ready (A.test i).path z.re) :
      ∃ sign, 0 ≤ signedHeight sign z ∧
        z ∈ ((A.test i).geometry.room sign q).domain ∧
        signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
          ((A.test i).geometry.room sign q).collarWidth z.re ∧
        z ∈ coupledDomain (A.test i).geometry sign p ∧
        (A.test i).InWindow G.bounds.threshold z.re ∧
        1 ≤ (M.scale i q z).re ∧
        (((A.test i).geometry.determination sign q).scale q z).re ≤ (M.scale i q z).re + 1 := by
    have hleft : (A.test i).geometry.commonStart + s ≤ z.re := by
      linarith [(A.test i).geometry_backstep]
    have hanchor : (A.test i).workingAnchor - R.backstep ≤ z.re := by linarith
    change (A.test i).geometry.commonStart < z.re ∧
      ∀ side, signedHeight side z <
        ((A.test i).geometry.room side q).good z.re at hz
    have hclosed : ∀ side, signedHeight side z ≤
        ((A.test i).geometry.room side q).good z.re := fun side => (hz.2 side).le
    obtain ⟨sign, j, hheight, hj, hroom, htop, hcoupled⟩ :=
      innerGood_band_piece (A.test i).geometry q p hq hz.1 hclosed
    have hjq : j = q := by
      apply Fin.ext
      have hval := Fin.le_def.mp hj
      omega
    subst j
    have hproxy := innerGood_mem_proxyDomain (A.test i).geometry q hz.1 hclosed
    have hside : signedHeight sign z ≤ ((A.test i).geometry.room sign q).side z.re :=
      (hproxy.1.2 sign).le
    have hReadyM : M.far.threshold.Ready (A.test i).path z.re :=
      ready_of_subset (fun e he => by simp [Hz, he]) hzready
    have hfloorReady : Hfloor.Ready (A.test i).path z.re :=
      ready_of_subset (fun e he => by simp [Hz, he]) hzready
    have hlogfloor : T ≤ (A.test i).path.referenceLog q z.re := by
      have h := hfloorReady (RateExpression.logarithm q, T) (by simp [Hfloor])
      simpa [RateExpression.eval] using h
    have hclockReady : Hclock.Ready (A.test i).path z.re :=
      ready_of_subset (fun e he => by simp [Hz, he]) hzready
    have hclocklog : Real.exp uError ≤ (A.test i).path.referenceLog last z.re := by
      have h := hclockReady (RateExpression.logarithm last, Real.exp uError) (by simp [Hclock])
      simpa [RateExpression.eval] using h
    have hlast : (A.test i).path.smallestNode = last := by
      apply Fin.ext
      dsimp [last]
      have hh := (A.test i).path.smallest_last
      omega
    have hpathstart : (A.test i).path.start < z.re := by
      change ((A.test i).geometry.room sign q).start < z.re ∧ _ at hroom
      have hroomstart := hroom.1
      rw [(A.test i).geometry.common_start] at hroomstart
      exact (A.test i).geometry.path_start.trans_lt hroomstart
    have hclockexp : (A.test i).path.referenceLog last z.re = Real.exp z.re := by
      rw [← hlast]
      exact (A.test i).path.smallest_log z.re hpathstart
    have huError : uError ≤ z.re := by
      have hlarge : Real.exp uError ≤ Real.exp z.re := by
        rw [← hclockexp]
        exact hclocklog
      exact Real.exp_le_exp.mp hlarge
    have herr := hError z.re huError

    have hfloorOne : 1 ≤ (A.test i).path.referenceLog q z.re := hTone.trans hlogfloor
    have hbase : 1 ≤ 1 + (A.test i).path.referenceLog q z.re := by linarith
    have hpow := pow_le_pow_right₀ hbase (Q.buffer_bound i)
    have hpolyf := hpoly _ hlogfloor
    have hnum : 2 * (1 + (A.test i).path.referenceLog q z.re) ^
          (A.test i).geometry.bufferPower ≤
        Real.exp ((A.test i).path.referenceLog q z.re) := by
      exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hpolyf
    have hden : 0 < (1 + (A.test i).path.referenceLog q z.re) ^
        (A.test i).geometry.bufferPower := by positivity
    have hquotient : 2 ≤ Real.exp ((A.test i).path.referenceLog q z.re) /
        (1 + (A.test i).path.referenceLog q z.re) ^
          (A.test i).geometry.bufferPower := (le_div_iff₀ hden).2 hnum
    have hdet : 2 ≤ (((A.test i).geometry.determination sign q).scale q z).re := by
      calc
        2 ≤ Real.exp ((A.test i).path.referenceLog q z.re) /
            (1 + (A.test i).path.referenceLog q z.re) ^
              (A.test i).geometry.bufferPower := hquotient
        _ = (A.test i).path.scale q z.re /
            (1 + (A.test i).path.referenceLog q z.re) ^
              (A.test i).geometry.bufferPower := by rfl
        _ ≤ (((A.test i).geometry.determination sign q).scale q z).re :=
          (A.test i).geometry.retained_buffer sign q q z le_rfl hroom
    have happrox := M.scale_approximation i q q sign q z hq (Or.inl rfl) (by omega)
      hproxy.1 hheight (hproxy.2 sign) hroom htop hReadyM
    have happroxOne : ‖M.scale i q z -
        ((A.test i).geometry.determination sign q).scale q z‖ ≤ 1 := happrox.trans herr
    have habs : |(M.scale i q z -
        ((A.test i).geometry.determination sign q).scale q z).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans happroxOne
    have hdetProxy :
        (((A.test i).geometry.determination sign q).scale q z).re ≤ (M.scale i q z).re + 1 := by
      have hlow := (abs_le.mp habs).1
      rw [Complex.sub_re] at hlow
      linarith
    have hproxyPositive : 1 ≤ (M.scale i q z).re := by linarith
    have hpacketReady : G.bounds.threshold.Ready (A.test i).path z.re :=
      M.far.packet_ready i z.re hReadyM
    exact ⟨sign, hheight, hroom, htop, hcoupled, ⟨hanchor, hpacketReady⟩, hproxyPositive,
      hdetProxy⟩

  unfold InnerPriorGrowthAtClock
  have clockHz : ClockValuesAtMost Hz v :=
    clockValuesAtMost_append_same
      (clockValuesAtMost_append_same clock
        (clockValuesAtMost_of_clockFree (clockFree_singleton (e := (.logarithm q, T)) trivial) v))
      (clockValuesAtMost_of_clockFree (clockFree_singleton (e := (.logarithm last, Real.exp uError)) trivial) v)
  refine ⟨K, s, Hz, hK, hs, le_rfl, clockHz, hHz, ?_, ?_⟩
  · intro i z hz hleft hzr
    obtain ⟨sign, hheight, hroom, htop, hcoupled, hready, hproxy, hdetProxy⟩ :=
      hpoint i hz hleft hzr
    let W := ((G.packet i sign).piece q hq.le).jet [] z
    have hnear := coupled_value_near_band G i sign q hq.le hcoupled hroom hz.1
      (fun _ => htop) hready
    have hfullEq := fullCoupledValue_eqOn Q i sign hcoupled
    have hnearFull : ‖fullCoupledValue G i z - W‖ ≤ G.commonBound := by
      rw [hfullEq]
      exact hnear
    have hside := (innerGood_mem_proxyDomain (A.test i).geometry q hz.1
      (fun side => (hz.2 side).le)).1.2 sign |>.le
    have hgrowth := coupled_piece_growth G Q i sign q hq.le hroom hside (fun _ => htop) hready
    have henter : (A.test i).path.enteringExceptional q = 0 := by
      simp [FreePath.enteringExceptional, hq0]
    have hraw : logPlusNorm W ≤ B *
        (((A.test i).geometry.determination sign q).scale q z).re := by
      simpa [W, B, henter] using hgrowth.1
    have hrawProxy : logPlusNorm W ≤ B * (M.scale i q z).re + B := by
      calc
        logPlusNorm W ≤ B * (((A.test i).geometry.determination sign q).scale q z).re := hraw
        _ ≤ B * ((M.scale i q z).re + 1) :=
          mul_le_mul_of_nonneg_left hdetProxy hB.le
        _ = B * (M.scale i q z).re + B := by ring
    have hdecomp : fullCoupledValue G i z = W + (fullCoupledValue G i z - W) := by ring
    have hvalue := calc
      logPlusNorm (fullCoupledValue G i z) ≤ logPlusNorm W + Real.log (1 + G.commonBound) := by
        rw [hdecomp]
        exact logPlusNorm_add_le_bound G.commonBound_positive.le hnearFull
      _ ≤ B * (M.scale i q z).re + B + Real.log (1 + G.commonBound) :=
        add_le_add_left hrawProxy _
    have hproxyNonneg : 0 ≤ (M.scale i q z).re := le_trans (by norm_num) hproxy
    have hscale : B * (M.scale i q z).re ≤ K * (M.scale i q z).re :=
      mul_le_mul_of_nonneg_right hKB hproxyNonneg
    have hadd : B + Real.log (1 + G.commonBound) ≤ K := hKadd
    calc
      logPlusNorm (fullCoupledValue G i z) ≤
          B * (M.scale i q z).re + (B + Real.log (1 + G.commonBound)) := by
        convert hvalue using 1 <;> ring
      _ ≤ K * (M.scale i q z).re + K := add_le_add hscale hadd
      _ = K * (M.scale i q z).re + K * (1 + (A.test i).path.enteringExceptional q) := by
        rw [henter]
        ring
  · intro i u hleft hur hsafe z hz hre
    obtain ⟨sign, hheight, hroom, htop, hcoupled, hready, hproxy, hdetProxy⟩ :=
      hpoint i hz (by simpa [hre] using hleft) (by rw [hre]; exact hur)
    let W := ((G.packet i sign).piece q hq.le).jet [] z
    have hnear := coupled_value_near_band G i sign q hq.le hcoupled hroom hz.1
      (fun _ => htop) hready
    have hfullEq := fullCoupledValue_eqOn Q i sign hcoupled
    have hnearFull : ‖fullCoupledValue G i z - W‖ ≤ G.commonBound := by
      rw [hfullEq]
      exact hnear
    have hside := (innerGood_mem_proxyDomain (A.test i).geometry q hz.1
      (fun side => (hz.2 side).le)).1.2 sign |>.le
    have hgrowth := coupled_piece_growth G Q i sign q hq.le hroom hside (fun _ => htop) hready
    have hsafeZ : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re := by
      simpa [hre] using hsafe
    have hraw : logPlusNorm W ≤ B *
        (((A.test i).geometry.determination sign q).scale q z).re := by
      simpa [W] using (hgrowth.2 hsafeZ)
    have hrawProxy : logPlusNorm W ≤ B * (M.scale i q z).re + B := by
      calc
        logPlusNorm W ≤ B * (((A.test i).geometry.determination sign q).scale q z).re := hraw
        _ ≤ B * ((M.scale i q z).re + 1) :=
          mul_le_mul_of_nonneg_left hdetProxy hB.le
        _ = B * (M.scale i q z).re + B := by ring
    have hdecomp : fullCoupledValue G i z = W + (fullCoupledValue G i z - W) := by ring
    have hvalue := calc
      logPlusNorm (fullCoupledValue G i z) ≤ logPlusNorm W + Real.log (1 + G.commonBound) := by
        rw [hdecomp]
        exact logPlusNorm_add_le_bound G.commonBound_positive.le hnearFull
      _ ≤ B * (M.scale i q z).re + B + Real.log (1 + G.commonBound) :=
        add_le_add_left hrawProxy _
    have hproxyNonneg : 0 ≤ (M.scale i q z).re := le_trans (by norm_num) hproxy
    have hscale : B * (M.scale i q z).re ≤ K * (M.scale i q z).re :=
      mul_le_mul_of_nonneg_right hKB hproxyNonneg
    have hsumle : B + Real.log (1 + G.commonBound) ≤ (K - B) * (M.scale i q z).re := by
      have hcoef : B + Real.log (1 + G.commonBound) ≤ K - B := by linarith [hKbuffer]
      have hfactor : K - B ≤ (K - B) * (M.scale i q z).re := by
        calc
          K - B = (K - B) * 1 := by ring
          _ ≤ (K - B) * (M.scale i q z).re :=
            mul_le_mul_of_nonneg_left hproxy (by linarith [hKB])
      exact hcoef.trans hfactor
    calc
      logPlusNorm (fullCoupledValue G i z) ≤
          B * (M.scale i q z).re + (B + Real.log (1 + G.commonBound)) := by
        convert hvalue using 1 <;> ring
      _ ≤ B * (M.scale i q z).re + (K - B) * (M.scale i q z).re :=
        add_le_add_right hsumle (B * (M.scale i q z).re)
      _ = K * (M.scale i q z).re := by ring
      _ ≤ K * ((Q.inner_proxies hp).scale i q z).re + K := by
        change K * (M.scale i q z).re ≤ K * (M.scale i q z).re + K
        exact le_add_of_nonneg_right hK.le

set_option maxHeartbeats 10000000 in
/-- The prior bounds at the next level use the preceding growth and safe-column allowances. -/
theorem innerPriorGrowth_within_next_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (hq1 : innerNext p q hq < p) {S_g S_s vProxy vGrowth vSafe : ℝ}
    (clock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold vProxy)
    (hgrowth : InnerLevelGrowthAtClock G (Q.inner_proxies hp) q hq S_g vGrowth)
    (hsafe : InnerLevelSafeAtClock G (Q.inner_proxies hp) q hq S_s vSafe) :
    InnerPriorGrowthAtClock G (Q.inner_proxies hp) (innerNext p q hq) (max 1 (max S_g S_s)) (max (max vProxy vGrowth) vSafe) := by
  let M := Q.inner_proxies hp
  let r := innerNext p q hq
  obtain ⟨Kg, sg, Hg, hKg, hsg, hsgle, growthClock, hHg, hgrowth'⟩ := hgrowth
  obtain ⟨Ks, ss, Hs, hKs, hss, hssle, safeClock, hHs, hsafe'⟩ := hsafe
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (M.error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let last : Fin m := ⟨m - 1, by have := p.isLt; omega⟩
  have hlast (P : FreePath F) : P.smallestNode = last := by
    apply Fin.ext
    have h := P.smallest_last
    dsimp [last]
    omega
  let H : RateThreshold m :=
    ⟨M.far.threshold.comparisons ++ [(.logarithm last, Real.exp U)]⟩
  have hHexpressions : ∀ e ∈ H.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ M.far.threshold.comparisons ++ [(.logarithm last, Real.exp U)] at he
    rcases List.mem_append.mp he with he | he
    · exact M.far.expressions e he
    · simp only [List.mem_singleton] at he
      subst e
      obtain ⟨e, he, hlog⟩ := A.logarithm_comparisons last
      exact ⟨e, he, hlog.symm⟩
  -- the thresholds of both inner statements and of the error position, read at the point
  let Hz : RateThreshold m := ⟨H.comparisons ++ Hg.comparisons ++ Hs.comparisons⟩
  let s := max 1 (max sg ss)
  let C' : ℝ := G.bounds.constant + ∑ l, |ell l|
  let L : ℝ := Real.log (1 + G.commonBound)
  let K : ℝ := Kg + Ks + C' + 2 * L + 1
  have hs : 0 ≤ s := by
    dsimp [s]
    exact le_trans (by norm_num) (le_max_left _ _)
  have hsone : 1 ≤ s := by
    dsimp [s]
    exact le_max_left _ _
  have hsgs : sg ≤ s := by
    dsimp [s]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hsss : ss ≤ s := by
    dsimp [s]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hC'nonneg : 0 ≤ C' := by
    have hsum : 0 ≤ ∑ l, |ell l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [C']
    exact add_nonneg G.bounds.constant_positive.le hsum
  have hCbC' : G.bounds.constant ≤ C' := by
    dsimp [C']
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    linarith [G.commonBound_positive]
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hKgK : Kg ≤ K := by
    dsimp [K]
    linarith [hKs, hC'nonneg, hL]
  have hKsK : Ks ≤ K := by
    dsimp [K]
    linarith [hKg, hC'nonneg, hL]
  have hC'K : C' ≤ K := by
    dsimp [K]
    linarith [hKg, hKs, hL]
  have hreserve : 2 * L ≤ K - C' := by
    dsimp [K]
    linarith [hKg, hKs]
  have hreserveSafe : 2 * L ≤ K - Ks := by
    dsimp [K]
    linarith [hKg, hC'nonneg, hL]
  have hreserveGrowth : 2 * L ≤ K - Kg := by
    dsimp [K]
    linarith [hKs, hC'nonneg, hL]
  have hclaims (i : ι) (z : ℂ)
      (hz : z ∈ innerGoodDomain (A.test i).geometry r)
      (hzwin : (A.test i).workingAnchor - R.backstep + s ≤ z.re)
      (hzr : Hz.Ready (A.test i).path z.re) :
      logPlusNorm (fullCoupledValue G i z) ≤
          K * (M.scale i r z).re + K * (1 + (A.test i).path.enteringExceptional r) ∧
        (∀ hsafeCol : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re,
          logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i r z).re + K) := by
    let geom := (A.test i).geometry
    have hzstart : geom.commonStart + s ≤ z.re := by
      linarith [(A.test i).geometry_backstep]
    have hanchor : (A.test i).workingAnchor - R.backstep ≤ z.re := by linarith
    change geom.commonStart < z.re ∧
      ∀ t, signedHeight t z < (geom.room t r).good z.re at hz
    have hcommon : geom.commonStart < z.re := by
      have h1 : geom.commonStart < geom.commonStart + s := by linarith [hsone]
      exact h1.trans_le hzstart
    have hstartRoom (t : Bool) (j : Fin m) : (geom.room t j).start < z.re := by
      rw [geom.common_start]
      exact hcommon
    let sign : Bool := decide (0 ≤ z.im)
    have hsignNonneg : 0 ≤ signedHeight sign z := by
      by_cases him : 0 ≤ z.im
      · simp [sign, signedHeight, lateralSign, him]
      · have himlt : z.im < 0 := lt_of_not_ge him
        simp [sign, signedHeight, lateralSign, him]
        linarith
    have hotherNonpos : signedHeight (!sign) z ≤ 0 := by
      by_cases him : 0 ≤ z.im
      · simp [sign, signedHeight, lateralSign, him]
      · have himlt : z.im < 0 := lt_of_not_ge him
        simp [sign, signedHeight, lateralSign, him]
        linarith
    have hgoodqpos (t : Bool) : 0 < (geom.room t q).good z.re :=
      ((geom.room t q).collar_small z.re (hstartRoom t q)).1
    by_cases hbelow : signedHeight sign z < (geom.room sign q).good z.re
    · have hbelowAll : ∀ t, signedHeight t z < (geom.room t q).good z.re := by
        intro t
        rcases (show t = sign ∨ t = !sign by cases sign <;> cases t <;> simp) with ht | ht
        · subst t
          exact hbelow
        · subst t
          exact lt_of_le_of_lt hotherNonpos (hgoodqpos (!sign))
      have hzq : z ∈ innerGoodDomain geom q := ⟨hcommon, hbelowAll⟩
      have hgrowthBound := hgrowth' i z hzq (by
        have hs' : sg ≤ s := hsgs
        linarith [hzwin]) (ready_of_subset (fun e he => by simp [Hz, he]) hzr)
      have hsafeBound (hsafeCol : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re) :=
        hsafe' i z.re (by have hs' : ss ≤ s := hsss; linarith [hzwin])
          (ready_of_subset (fun e he => by simp [Hz, he]) hzr) hsafeCol z hzq rfl
      have hprev : (⟨r.val - 1, by omega⟩ : Fin m) = q := by
        apply Fin.ext
        dsimp [r, innerNext]
      have hrpos : 0 < r.val := by
        dsimp [r, innerNext]
        omega
      have hExceptional : (A.test i).path.enteringExceptional r =
          (A.test i).path.exceptional q := by
        unfold FreePath.enteringExceptional
        simp only [dif_pos hrpos]
        rw [hprev]
      have hgrowthBound' : logPlusNorm (fullCoupledValue G i z) ≤
          Kg * (M.scale i r z).re + Kg * (A.test i).path.enteringExceptional r := by
        rw [hExceptional]
        exact hgrowthBound
      have hgrowthArgument : 0 ≤ (M.scale i r z).re +
          (A.test i).path.enteringExceptional r := by
        have hnonneg := logPlusNorm_nonneg (fullCoupledValue G i z)
        nlinarith [hgrowthBound', hKg]
      have hmain : logPlusNorm (fullCoupledValue G i z) ≤
          K * (M.scale i r z).re + K * (1 + (A.test i).path.enteringExceptional r) := by
        calc
          logPlusNorm (fullCoupledValue G i z) ≤
              Kg * (M.scale i r z).re + Kg * (A.test i).path.enteringExceptional r := hgrowthBound'
          _ = Kg * ((M.scale i r z).re + (A.test i).path.enteringExceptional r) := by ring
          _ ≤ K * ((M.scale i r z).re + (A.test i).path.enteringExceptional r) :=
            mul_le_mul_of_nonneg_right hKgK hgrowthArgument
          _ ≤ K * ((M.scale i r z).re + (A.test i).path.enteringExceptional r + 1) := by
            nlinarith [hK]
          _ = K * (M.scale i r z).re + K * (1 + (A.test i).path.enteringExceptional r) := by ring
      have hsafeMain (hsafeCol : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re) :
          logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i r z).re + K := by
        have hsafeBound' := hsafeBound hsafeCol
        have hproxyNonneg : 0 ≤ (M.scale i r z).re := by
          have hnonneg := logPlusNorm_nonneg (fullCoupledValue G i z)
          nlinarith [hsafeBound', hKs]
        calc
          logPlusNorm (fullCoupledValue G i z) ≤ Ks * (M.scale i r z).re := hsafeBound'
          _ ≤ K * (M.scale i r z).re := mul_le_mul_of_nonneg_right hKsK hproxyNonneg
          _ ≤ K * (M.scale i r z).re + K := by linarith [hK]
      exact ⟨hmain, hsafeMain⟩
    · have hqle : (geom.room sign q).good z.re ≤ signedHeight sign z := le_of_not_gt hbelow
      have htopr := hz.2 sign
      have hnext : 0 < r.val := by
        dsimp [r, innerNext]
        omega
      have hprev : (⟨r.val - 1, by omega⟩ : Fin m) = q := by
        apply Fin.ext
        dsimp [r, innerNext]
      have henter := geom.entering_boundary sign r hnext z.re hcommon
      rw [hprev] at henter
      have hcollarq : 0 < (geom.room sign q).collarWidth z.re :=
        (geom.room sign q).collar_positive z.re (hstartRoom sign q)
      have hlow : (geom.room sign r).lower z.re < signedHeight sign z := by
        rw [henter]
        linarith
      have hcollarr : 0 < (geom.room sign r).collarWidth z.re :=
        (geom.room sign r).collar_positive z.re (hstartRoom sign r)
      have hsideWidth : 0 < (geom.room sign r).sideWidth z.re :=
        (geom.room sign r).side_positive z.re (hstartRoom sign r)
      have hordered := (geom.room sign r).ordered z.re (hstartRoom sign r)
      have hgoodSide : (geom.room sign r).good z.re < (geom.room sign r).side z.re := by
        linarith [hordered.2.1]
      have hsideUpper : (geom.room sign r).side z.re < (geom.room sign r).upper z.re := by
        linarith [hordered.2.2]
      have hroom : z ∈ (geom.room sign r).domain :=
        ⟨hstartRoom sign r, hlow, htopr.trans (hgoodSide.trans hsideUpper)⟩
      have hcoupled : z ∈ coupledDomain geom sign p := by
        refine ⟨r, hq1.le, hroom, ?_⟩
        have hrp : r < p := hq1
        have htop : signedHeight sign z < (geom.room sign r).good z.re +
            (geom.room sign r).collarWidth z.re := by linarith
        rw [if_pos hrp]
        exact htop
      have hproxy : z ∈ innerProxyDomain geom r := by
        refine ⟨hcommon, ?_⟩
        intro t
        have htgood := hz.2 t
        have htstart := hstartRoom t r
        have htordered := (geom.room t r).ordered z.re htstart
        have htcollar := (geom.room t r).collar_positive z.re htstart
        have htwidth := (geom.room t r).side_positive z.re htstart
        linarith [htordered.2.1, htcollar]
      have hHready : H.Ready (A.test i).path z.re :=
        ready_of_subset (fun e he => by simp [Hz, he]) hzr
      have hfarReady : M.far.threshold.Ready (A.test i).path z.re := by
        intro e he
        exact hHready e (by simp [H, he])
      have hclock : Real.exp U ≤
          RateExpression.eval (A.test i).path (.logarithm last) z.re := by
        exact hHready (.logarithm last, Real.exp U) (by simp [H])
      have hclock' : Real.exp U ≤ (A.test i).path.referenceLog last z.re := by
        simpa [RateExpression.eval] using hclock
      have hpathStart : (A.test i).path.start < z.re := by
        have hpathle := geom.path_start
        have hcommonlt : geom.commonStart < z.re := hcommon
        linarith
      have hsmallest : (A.test i).path.referenceLog last z.re = Real.exp z.re := by
        rw [← hlast (A.test i).path]
        exact (A.test i).path.smallest_log z.re hpathStart
      have hUle : U ≤ z.re := by
        rw [hsmallest] at hclock'
        exact Real.exp_le_exp.mp hclock'
      have herror : M.error.value z.re ≤ 1 / 2 := (hU z.re hUle).le
      have hreadyG : G.bounds.threshold.Ready (A.test i).path z.re :=
        M.far.packet_ready i z.re hfarReady
      have hscaleApprox := M.scale_approximation i r r sign r z hq1
        (Or.inl rfl) (by omega) hproxy hsignNonneg (by linarith [htopr, hcollarr])
        hroom (by linarith [herror]) hfarReady
      have hscaleReal : |(M.scale i r z).re -
          ((geom.determination sign r).scale r z).re| ≤ 1 / 2 := by
        calc
          |(M.scale i r z - (geom.determination sign r).scale r z).re| ≤
              ‖M.scale i r z - (geom.determination sign r).scale r z‖ :=
            Complex.abs_re_le_norm _
          _ ≤ M.error.value z.re := hscaleApprox
          _ ≤ 1 / 2 := herror
      have hdetPositive : 0 < ((geom.determination sign r).scale r z).re :=
        by
          have href := geom.reference_positive sign r r z.re hroom.1
          have hnumerator : 0 < (A.test i).path.scale r z.re := Real.exp_pos _
          have hdenominator : 0 <
              (1 + (A.test i).path.referenceLog r z.re) ^ geom.bufferPower :=
            pow_pos (by linarith) _
          exact (div_pos hnumerator hdenominator).trans_le
            (geom.retained_buffer sign r r z le_rfl hroom)
      have hproxyLower : -(1 / 2) ≤ (M.scale i r z).re := by
        have h := (abs_le.mp hscaleReal).1
        linarith
      have hdetUpper : ((geom.determination sign r).scale r z).re ≤
          (M.scale i r z).re + 1 / 2 := by
        have h := (abs_le.mp hscaleReal).1
        linarith
      have hreadyPiece : G.bounds.threshold.Ready (A.test i).path z.re := hreadyG
      have hwinPiece : (A.test i).InWindow G.bounds.threshold z.re := ⟨hanchor, hreadyPiece⟩
      have hpiece := coupled_piece_growth G Q i sign r hq1.le hroom
        (le_of_lt (htopr.trans hgoodSide)) (by intro _; linarith [htopr, hcollarr]) hwinPiece
      have hpieceNear := coupled_value_near_band G i sign r hq1.le hcoupled hroom
        hcommon (by intro _; linarith [htopr, hcollarr]) hwinPiece
      have hfull : fullCoupledValue G i z = (G.packet i sign).value z :=
        fullCoupledValue_eqOn Q i sign hcoupled
      have hLbound : Real.log (1 +
          ‖(G.packet i sign).value z - ((G.packet i sign).piece r hq1.le).jet [] z‖) ≤ L := by
        apply Real.log_le_log (by positivity) _
        linarith [hpieceNear]
      have hnearBound : logPlusNorm (fullCoupledValue G i z) ≤
          logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) + L := by
        rw [hfull]
        have heq : ((G.packet i sign).piece r hq1.le).jet [] z +
            ((G.packet i sign).value z - ((G.packet i sign).piece r hq1.le).jet [] z) =
              (G.packet i sign).value z := by ring
        rw [← heq]
        exact (logPlusNorm_add_le _ _).trans (by linarith [hLbound])
      have hC'nonneg' : 0 ≤ C' := hC'nonneg
      have hcbC' : G.bounds.constant ≤ C' := hCbC'
      have hexc : 0 ≤ (A.test i).path.enteringExceptional r :=
        enteringExceptional_nonneg (A.test i).path r
      have hscale_piece : logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) ≤
          C' * ((geom.determination sign r).scale r z).re +
            G.bounds.constant * (A.test i).path.enteringExceptional r := hpiece.1
      have hpieceBound : logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) ≤
          C' * ((M.scale i r z).re + 1 / 2) +
            G.bounds.constant * (A.test i).path.enteringExceptional r := by
        calc
          logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) ≤
              C' * ((geom.determination sign r).scale r z).re +
                G.bounds.constant * (A.test i).path.enteringExceptional r := hscale_piece
          _ ≤ C' * ((M.scale i r z).re + 1 / 2) +
                G.bounds.constant * (A.test i).path.enteringExceptional r :=
            add_le_add
              (mul_le_mul_of_nonneg_left hdetUpper hC'nonneg') le_rfl
      have hmainUpper : logPlusNorm (fullCoupledValue G i z) ≤
          C' * ((M.scale i r z).re + 1 / 2) +
            G.bounds.constant * (A.test i).path.enteringExceptional r + L := by
        exact hnearBound.trans (by linarith [hpieceBound])
      have hxmain : 1 / 2 ≤ (M.scale i r z).re + 1 +
          (A.test i).path.enteringExceptional r := by
        linarith [hproxyLower, hexc]
      have hmainCoeff : C' * ((M.scale i r z).re + 1 / 2) +
          G.bounds.constant * (A.test i).path.enteringExceptional r + L ≤
          C' * ((M.scale i r z).re + 1 + (A.test i).path.enteringExceptional r) + L := by
        have hscaleStep : C' * ((M.scale i r z).re + 1 / 2) ≤
            C' * ((M.scale i r z).re + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hC'nonneg'
        have hexceptionStep : G.bounds.constant * (A.test i).path.enteringExceptional r ≤
            C' * (A.test i).path.enteringExceptional r :=
          mul_le_mul_of_nonneg_right hcbC' hexc
        have hadd := add_le_add hscaleStep hexceptionStep
        calc
          (C' * ((M.scale i r z).re + 1 / 2) +
              G.bounds.constant * (A.test i).path.enteringExceptional r) + L
            ≤ (C' * ((M.scale i r z).re + 1) +
                C' * (A.test i).path.enteringExceptional r) + L := add_le_add hadd le_rfl
          _ = C' * ((M.scale i r z).re + 1 +
                (A.test i).path.enteringExceptional r) + L := by ring
      have hmain : logPlusNorm (fullCoupledValue G i z) ≤
          K * (M.scale i r z).re + K *
            (1 + (A.test i).path.enteringExceptional r) := by
        have habsorb := absorb_log_constant hL hxmain hreserve
        calc
          logPlusNorm (fullCoupledValue G i z) ≤
              C' * ((M.scale i r z).re + 1 +
                (A.test i).path.enteringExceptional r) + L := hmainUpper.trans hmainCoeff
          _ ≤ K * ((M.scale i r z).re + 1 +
                (A.test i).path.enteringExceptional r) := habsorb
          _ = K * (M.scale i r z).re + K *
                (1 + (A.test i).path.enteringExceptional r) := by ring
      have hsafeMain (hsafeCol : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re) :
          logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i r z).re + K := by
        have hpieceSafe := hpiece.2 hsafeCol
        have hpieceSafeBound : logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) ≤
            C' * ((M.scale i r z).re + 1 / 2) := by
          calc
            logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) ≤
                C' * ((geom.determination sign r).scale r z).re := hpieceSafe
            _ ≤ C' * ((M.scale i r z).re + 1 / 2) :=
              mul_le_mul_of_nonneg_left hdetUpper hC'nonneg'
        have hsafeUpper : logPlusNorm (fullCoupledValue G i z) ≤
            C' * ((M.scale i r z).re + 1 / 2) + L :=
          hnearBound.trans (by linarith [hpieceSafeBound])
        have hxsafe : 1 / 2 ≤ (M.scale i r z).re + 1 := by linarith [hproxyLower]
        have habsorb := absorb_log_constant hL hxsafe hreserve
        calc
          logPlusNorm (fullCoupledValue G i z) ≤
              C' * ((M.scale i r z).re + 1) + L := by
                have harg : (M.scale i r z).re + 1 / 2 ≤
                    (M.scale i r z).re + 1 := by linarith
                have hmul := mul_le_mul_of_nonneg_left harg hC'nonneg'
                exact hsafeUpper.trans (add_le_add hmul le_rfl)
          _ ≤ K * ((M.scale i r z).re + 1) := habsorb
          _ = K * (M.scale i r z).re + K := by ring
      exact ⟨hmain, hsafeMain⟩
  have positionClock : ClockValuesAtMost H vProxy :=
    clockValuesAtMost_append_same clock
      (clockValuesAtMost_of_clockFree (clockFree_singleton (e := (.logarithm last, Real.exp U)) trivial) vProxy)
  have clockHz : ClockValuesAtMost Hz (max (max vProxy vGrowth) vSafe) :=
    clockValuesAtMost_append (clockValuesAtMost_append positionClock growthClock) safeClock
  refine ⟨K, s, Hz, hK, hs,
    (show max 1 (max sg ss) ≤ max 1 (max S_g S_s) from max_le_max le_rfl (max_le_max hsgle hssle)),
    clockHz, gate_append (gate_append hHexpressions hHg) hHs, ?_, ?_⟩
  · intro i z hz hzstart hzr
    exact (hclaims i z hz hzstart hzr).1
  · intro i u hu hur hsafeCol z hz hzre
    have hzstart : (A.test i).workingAnchor - R.backstep + s ≤ z.re := by
      rw [hzre]
      exact hu
    have hsafeCol' : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re :=
      hzre.symm ▸ hsafeCol
    exact (hclaims i z hz hzstart (by rw [hzre]; exact hur)).2 hsafeCol'

#print axioms innerPriorGrowth_within_first_clockWithin
#print axioms innerPriorGrowth_within_next_clockWithin

end Hilbert16.CleanRoom
