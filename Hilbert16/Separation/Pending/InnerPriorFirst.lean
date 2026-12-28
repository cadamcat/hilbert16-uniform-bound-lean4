import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoupledPieceGrowth
import Hilbert16.Separation.Pending.CoupledValueNearBand
import Hilbert16.Separation.Pending.InnerGoodBandPiece
import Hilbert16.Separation.Pending.InnerGoodProxyDomain
/-!
At the first inner level the prior growth is the raw bound of the central
band. Source: 03-separation.tex:443–447.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private lemma logPlusNorm_add_le_bound {a e : ℂ} {D : ℝ}
    (hD : 0 ≤ D) (he : ‖e‖ ≤ D) :
    logPlusNorm (a + e) ≤ logPlusNorm a + Real.log (1 + D) := by
  have hnorm : ‖a + e‖ ≤ ‖a‖ + D := by
    calc
      ‖a + e‖ ≤ ‖a‖ + ‖e‖ := norm_add_le _ _
      _ ≤ ‖a‖ + D := add_le_add_right he _
  have hmax : max 1 ‖a + e‖ ≤ max 1 ‖a‖ + D := max_le
    (by linarith [le_max_left (1 : ℝ) ‖a‖])
    (hnorm.trans (add_le_add_left (le_max_right (1 : ℝ) ‖a‖) D))
  have hfactor : max 1 ‖a‖ + D ≤ max 1 ‖a‖ * (1 + D) := by
    calc
      max 1 ‖a‖ + D ≤ max 1 ‖a‖ + max 1 ‖a‖ * D :=
        by
          simpa only [one_mul] using
            add_le_add_right (mul_le_mul_of_nonneg_right
              (le_max_left (1 : ℝ) ‖a‖) hD) (max 1 ‖a‖)
      _ = max 1 ‖a‖ * (1 + D) := by ring
  have hpos₁ : 0 < max 1 ‖a + e‖ := by positivity
  have hpos₂ : 0 < max 1 ‖a‖ := by positivity
  have hpos₃ : 0 < 1 + D := by linarith
  change Real.log (max 1 ‖a + e‖) ≤ Real.log (max 1 ‖a‖) + Real.log (1 + D)
  calc
    Real.log (max 1 ‖a + e‖) ≤ Real.log (max 1 ‖a‖ * (1 + D)) :=
      Real.log_le_log hpos₁ (hmax.trans hfactor)
    _ = Real.log (max 1 ‖a‖) + Real.log (1 + D) := by
      rw [Real.log_mul (ne_of_gt hpos₂) (ne_of_gt hpos₃)]

private theorem eventually_poly_le_exp (C : ℝ) (N : ℕ) :
    ∀ᶠ y : ℝ in atTop, C * (1 + y) ^ N ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ N * Real.exp (-(1 + y))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|C| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0] with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ N := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have key : (|C| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) ≤ Real.exp y := by
    have h := hy
    rw [e1] at h
    rw [Real.exp_neg y] at h
    have hmul := mul_le_mul_of_nonneg_right h.le hexp.le
    have heq : (|C| * Real.exp 1 + 1) * ((1 + y) ^ N *
        (Real.exp (-1) * (Real.exp y)⁻¹)) * Real.exp y =
        (|C| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) := by
      field_simp
    rw [heq] at hmul
    simpa using hmul
  have hC : C * (1 + y) ^ N ≤ |C| * (1 + y) ^ N :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hpos
  have hEq : |C| * (1 + y) ^ N =
      (|C| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) := by
    rw [show |C| * Real.exp 1 * ((1 + y) ^ N * Real.exp (-1)) =
      |C| * (1 + y) ^ N * (Real.exp 1 * Real.exp (-1)) by ring,
      ← Real.exp_add]
    simp
  have hle : (|C| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) ≤
      (|C| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc
    C * (1 + y) ^ N ≤ |C| * (1 + y) ^ N := hC
    _ = (|C| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) := hEq
    _ ≤ (|C| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) := hle
    _ ≤ Real.exp y := key

/- Proof sketch. `M := Q.inner_proxies hp`. Take `s` so that past it
`M.far.threshold` is ready (`Q.forward_ready hp`, `M.far.expressions`; then
`G.bounds.threshold` by `M.far.packet_ready`) and `M.error.value ≤ 1`.
`K := G.bounds.constant + ∑ l, |ell l| + G.commonBound + 2`.
For `z` in the good-contour domain of level `q` (`q.val = 0`) past `s`,
`innerGood_band_piece` gives `sign, j ≤ q` (so `j = q`) with `0 ≤ height`,
`z ∈ room sign q`, and `z ∈ coupledDomain sign p`; the height is below
`good_q < side_q` (`ordered`). Then `fullCoupledValue_eqOn`,
`coupled_value_near_band` (with `htop` from the band-piece bound) and
`coupled_piece_growth` give `log⁺|G z| ≤ K' Re Z_{q,q} z + K' D + log (1 + commonBound)`
(`logPlusNorm (a + e) ≤ logPlusNorm a + Real.log (1 + ‖e‖)`), and
`M.scale_approximation` (`l = q`, `j = q`, `innerGood_mem_proxyDomain`) gives
`Re Z_{q,q} z ≤ Re (M.scale i q z) + 1`. On a safe column use the second
conjunct of `coupled_piece_growth`. `enteringExceptional q = 0` is not needed. -/
/-- At the first level the prior growth is the raw bound of the central band. -/
theorem innerPriorGrowth_within_first (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq0 : q.val = 0) :
    InnerPriorGrowthWithin G (Q.inner_proxies hp) q 0 := by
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

  unfold InnerPriorGrowthWithin
  refine ⟨K, s, Hz, hK, hs, le_rfl, hHz, ?_, ?_⟩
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

/-- The prior growth at the first inner level (`innerPriorGrowth_within_first` without the bound of its width). -/
theorem innerPriorGrowth_first (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq0 : q.val = 0) :
    InnerPriorGrowth G (Q.inner_proxies hp) q :=
  (innerPriorGrowth_within_first G Q hp q hq0).prior

end Hilbert16.Separation
