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
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.InnerFinal
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoupledPieceGrowth
import Hilbert16.Separation.Pending.CoupledValueNearBand
import Hilbert16.Separation.Pending.InnerGoodBandPiece
import Hilbert16.Separation.Pending.InnerGoodImBound
import Hilbert16.Separation.Pending.InnerGoodProxyDomain
import Hilbert16.Separation.Pending.InnerLateralGrowth
import Hilbert16.Separation.Pending.InnerProxyRealParts
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.UniformFamilies
/-! # The angular controls of inner growth with clock bounds

The real-part and lateral estimates impose numerical scale inequalities.
The tilted barrier also reads the proxy one unit before the point. Its
clock allowance is increased by that unit only.
Source: `03-separation.tex:412–413,450–481,1380–1392`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

open private eventually_poly_le_exp_local innerGood_bandData_local innerGood_proxyData_local
  from Hilbert16.Separation.Pending.InnerProxyRealParts
open private inner_lateral_geometry
  from Hilbert16.Separation.Pending.InnerLateralGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- Joining comparison lists at a common allowance. -/
theorem clockValuesAtMost_append_same {H G' : RateThreshold m} {v : ℝ}
    (left : ClockValuesAtMost H v) (right : ClockValuesAtMost G' v) :
    ClockValuesAtMost ⟨H.comparisons ++ G'.comparisons⟩ v := by
  simpa only [max_self] using clockValuesAtMost_append left right

/-- Only the clock comparisons shift with the width of the ray. -/
theorem clockValuesAtMost_farAt {H : RateThreshold m} {v T w : ℝ} {band : Fin m}
    (clock : ClockValuesAtMost H v) : ClockValuesAtMost (farAt band H T w) (v + w) := by
  intro e he isClockHere
  rcases List.mem_append.mp he with he | he
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    change t.2 + w ≤ v + w
    linarith [clock t (List.mem_filter.mp ht).1 isClockHere]
  · obtain rfl := List.mem_singleton.mp he
    cases isClockHere

/-- The gate for a backward ray adds only its prescribed width to the clock allowance. -/
theorem exists_ray_threshold_clockWithin (Q : CoupledQuantitativeControl G) (hp : 0 < p.val)
    (H : RateThreshold m) (gate : familyGate A H) (w : ℝ) {v : ℝ}
    (clock : ClockValuesAtMost H v) :
    ∃ H' : RateThreshold m, ClockValuesAtMost H' (v + w) ∧ familyGate A H' ∧
      ∀ i u, H'.Ready (A.test i).path u → (A.test i).path.start < u →
        ∀ x, u - w ≤ x → (A.test i).geometry.commonStart ≤ x → H.Ready (A.test i).path x := by
  obtain ⟨T, forward⟩ := Q.forward_ready hp H gate
  exact ⟨farAt p H T w, clockValuesAtMost_farAt clock, farAt_gate p gate T w,
    fun i u ready start => ready_of_farAt forward ready start⟩

/-- Real parts at a good contour use the clock allowance of the proxies themselves. -/
theorem inner_proxy_real_parts_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) {v : ℝ}
    (clock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v) :
    ∃ H : RateThreshold m, ClockValuesAtMost H v ∧ (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i z, (A.test i).geometry.commonStart < z.re → H.Ready (A.test i).path z.re →
      (∀ sign, signedHeight sign z ≤ ((A.test i).geometry.room sign q).good z.re) →
      1 ≤ ((Q.inner_proxies hp).scale i q z).re ∧
        1 ≤ ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re := by
  let M := Q.inner_proxies hp
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp_local 2 Q.bufferPower)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (M.error.tends_zero.eventually (gt_mem_nhds one_pos))
  let L : ℝ := max y₀ 1
  let D : ℝ := max L (Real.exp (max U (0 : ℝ)))
  classical
  -- D raises the clock-free comparisons only: the far threshold is one in the rate and gap
  -- inequalities (04-calculus.tex:59–68); it is read at the point itself.
  let H : RateThreshold m := ⟨M.far.threshold.comparisons ++
    (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))⟩
  have hmap : ∀ e ∈ H.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ M.far.threshold.comparisons ++
      (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D)) at he
    rcases List.mem_append.mp he with hfar | hbase
    · exact M.far.expressions e hfar
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hbase
      exact ⟨e₀, (List.mem_filter.mp he₀).1, rfl⟩
  refine ⟨H, clock.enlargeClockFree D, hmap, ?_⟩
  intro i z hstart hreadyAt hgood
  let P := (A.test i).path
  let geom := (A.test i).geometry
  have hstartPath : P.start < z.re := geom.path_start.trans_lt hstart
  have hfarReady : M.far.threshold.Ready P z.re := by
    intro e he
    have hem : e ∈ H.comparisons := by
      change e ∈ M.far.threshold.comparisons ++
        (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))
      exact List.mem_append_left _ he
    exact hreadyAt e hem
  have hsmallestReady : (Real.exp (max U (0 : ℝ))) ≤ P.referenceLog P.smallestNode z.re := by
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons P.smallestNode
    have hcf : e.1.ClockFree := by rw [heq]; trivial
    have hem : (e.1, max e.2 D) ∈ H.comparisons := by
      change (e.1, max e.2 D) ∈ M.far.threshold.comparisons ++
        (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩, rfl⟩)
    have hr := hreadyAt (e.1, max e.2 D) hem
    rw [heq] at hr
    change max e.2 D ≤ P.referenceLog P.smallestNode z.re at hr
    exact (le_max_right L _).trans ((le_max_right e.2 D).trans hr)
  have hUle : U ≤ z.re := by
    have hexp : Real.exp (max U 0) ≤ Real.exp z.re := by
      rw [P.smallest_log z.re hstartPath] at hsmallestReady
      exact hsmallestReady
    exact (le_max_left U (0 : ℝ)).trans (Real.exp_le_exp.mp hexp)
  have herr : M.error.value z.re ≤ 1 := (hU z.re hUle).le
  have hband := innerGood_bandData_local geom q hstart hgood
  obtain ⟨sign, j, hheight, hjq, hroom, htopj⟩ := hband
  obtain ⟨hdomain, htopq⟩ := innerGood_proxyData_local geom q hstart hgood
  have hproxy (l : Fin m) (hl : l = q ∨ l.val = q.val + 1) :
      1 ≤ (M.scale i l z).re := by
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons l
    have hcf : e.1.ClockFree := by rw [heq]; trivial
    have hem : (e.1, max e.2 D) ∈ H.comparisons := by
      change (e.1, max e.2 D) ∈ M.far.threshold.comparisons ++
        (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩, rfl⟩)
    have hlog := hreadyAt (e.1, max e.2 D) hem
    rw [heq] at hlog
    change max e.2 D ≤ P.referenceLog l z.re at hlog
    have hL : L ≤ P.referenceLog l z.re :=
      (le_max_left _ _).trans ((le_max_right e.2 D).trans hlog)
    have hy : y₀ ≤ P.referenceLog l z.re := (le_max_left _ _).trans hL
    have h1 : 1 ≤ P.referenceLog l z.re := (le_max_right _ _).trans hL
    let f := P.referenceLog l z.re
    have hpoly : (2 : ℝ) * (1 + f) ^ Q.bufferPower ≤ Real.exp f := hy₀ f hy
    have hbase : 0 < 1 + f := by linarith
    have hfloor : 2 ≤ Real.exp f / (1 + f) ^ Q.bufferPower :=
      (le_div_iff₀ (pow_pos hbase _)).2 hpoly
    have hden : (1 + f) ^ geom.bufferPower ≤ (1 + f) ^ Q.bufferPower :=
      pow_le_pow_right₀ (by linarith) (Q.buffer_bound i)
    have hquot : Real.exp f / (1 + f) ^ Q.bufferPower ≤
        Real.exp f / (1 + f) ^ geom.bufferPower :=
      div_le_div_of_nonneg_left (Real.exp_pos f).le (pow_pos hbase _) hden
    have hql : q ≤ l := by
      rcases hl with heq' | hval
      · subst l
        exact le_rfl
      · apply Fin.le_iff_val_le_val.mpr
        change l.val = q.val + 1 at hval
        omega
    have hjl : j ≤ l := hjq.trans hql
    have hret := geom.retained_buffer sign j l z hjl hroom
    change Real.exp f / (1 + f) ^ geom.bufferPower ≤
      ((geom.determination sign j).scale l z).re at hret
    have hdet : 2 ≤ ((geom.determination sign j).scale l z).re :=
      hfloor.trans (hquot.trans hret)
    have hjqval : j.val ≤ q.val := Fin.le_iff_val_le_val.mp hjq
    have hindex : j.val ≤ q.val + 1 := by omega
    have happrox := M.scale_approximation i q l sign j z hq hl hindex hdomain
      hheight (htopq sign) hroom htopj hfarReady
    have herrRe : |(M.scale i l z).re - ((geom.determination sign j).scale l z).re| ≤
        M.error.value z.re := by
      have := (Complex.abs_re_le_norm (M.scale i l z -
        (geom.determination sign j).scale l z)).trans happrox
      simpa only [Complex.sub_re] using this
    have hlower := (abs_le.mp herrRe).1
    linarith
  exact ⟨hproxy q (Or.inl rfl), hproxy (innerNext p q hq)
    (Or.inr (by simp [innerNext]))⟩

/-- The tilted barrier adds the one-unit proxy margin. -/
theorem inner_barrier_angle_of_proxies_within_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) {v : ℝ}
    (clock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v) :
    ∃ (a₀ s : ℝ) (H : RateThreshold m), 0 < a₀ ∧ 0 ≤ s ∧ s ≤ (Q.inner_proxies hp).offset + 1 ∧
      ClockValuesAtMost H (v + 1) ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i z, (A.test i).workingAnchor - R.backstep + s ≤ z.re → H.Ready (A.test i).path z.re →
      (∀ sign, signedHeight sign z ≤ ((A.test i).geometry.room sign q).good z.re) →
      |((Q.inner_proxies hp).logarithm i q z).im| < Real.pi / 2 ∧
      |((Q.inner_proxies hp).logarithm i q z).re - (A.test i).path.referenceLog q z.re| ≤ 1 ∧
      Real.exp (a₀ * z.re) / 2 * ((Q.inner_proxies hp).scale i q z).re ≤
        ((Q.inner_proxies hp).scale i q z * Complex.exp ((a₀ : ℂ) * z)).re := by
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = max A.commonBound 1 := ⟨_, rfl⟩
  have hCb1 : 1 ≤ Cb := hCbdef ▸ le_max_right _ _
  have hCbpos : 0 < Cb := by linarith
  have hε : 0 < Q.epsilon q := Q.epsilon_positive q
  have hpi := Real.pi_pos
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 4 * Cb / Q.epsilon q + 48 * Cb ^ 2 / Real.pi + 6 :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀def⟩ : ∃ a₀ : ℝ, a₀ = min (Q.epsilon q / (4 * Real.pi))
      (min (Real.pi / (16 * Cb ^ 2)) (1 / (8 * Cb))) := ⟨_, rfl⟩
  have ha₀ : 0 < a₀ := by
    rw [ha₀def]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha₀1 : a₀ ≤ Q.epsilon q / (4 * Real.pi) := ha₀def ▸ min_le_left _ _
  have ha₀2 : a₀ ≤ Real.pi / (16 * Cb ^ 2) :=
    ha₀def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ha₀3 : a₀ ≤ 1 / (8 * Cb) := ha₀def ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1
    (eventually_mul_one_add_pow_le_exp K (Q.polylogPower + 1))
  obtain ⟨U, hU⟩ := eventually_atTop.1
    (((Q.inner_proxies hp).error.tends_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (A.geometry_error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = max (max y₀ 3) (Real.exp (max U 0)) := ⟨_, rfl⟩
  have hD3 : 3 ≤ D := hDdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hDy : y₀ ≤ D := hDdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hDU : Real.exp (max U 0) ≤ D := hDdef ▸ le_max_right _ _
  classical
  -- the far threshold of the proxies and the clock-free comparisons raised to `D`, read at the point
  let H : RateThreshold m := ⟨(Q.inner_proxies hp).far.threshold.comparisons ++
    (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))⟩
  have hmap : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with hfar | hbase
    · exact (Q.inner_proxies hp).far.expressions e hfar
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hbase
      exact ⟨e₀, (List.mem_filter.mp he₀).1, rfl⟩
  -- the cut of the proxies, read one unit before the point
  let Hm : RateThreshold m :=
    farAt p (Q.inner_proxies hp).far.threshold (Q.inner_proxies hp).position 1
  have hHm : ∀ e ∈ Hm.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p (Q.inner_proxies hp).far.expressions _ _
  have clockH : ClockValuesAtMost H (v + 1) := (clock.enlargeClockFree D).mono (by linarith)
  have clockHm : ClockValuesAtMost Hm (v + 1) := clockValuesAtMost_farAt clock
  have hoff := (Q.inner_proxies hp).offset_nonnegative
  refine ⟨a₀, (Q.inner_proxies hp).offset + 1, ⟨H.comparisons ++ Hm.comparisons⟩, ha₀, by linarith, le_rfl,
    clockValuesAtMost_append_same clockH clockHm, gate_append hmap hHm, ?_⟩
  intro i z hz hready₂ hgood
  have hreadyAt : H.Ready (A.test i).path z.re := fun e he => hready₂ e (List.mem_append_left _ he)
  have hcutZ : Hm.Ready (A.test i).path z.re := fun e he => hready₂ e (List.mem_append_right _ he)
  have hwindow := (A.test i).geometry_backstep
  have hstart : (A.test i).geometry.commonStart < z.re := by linarith
  have hoffset : (A.test i).workingAnchor - R.backstep + (Q.inner_proxies hp).offset < z.re := by
    linarith
  have hstartPath : (A.test i).path.start < z.re :=
    (A.test i).geometry.path_start.trans_lt hstart
  have hfar : (Q.inner_proxies hp).far.threshold.Ready (A.test i).path z.re :=
    fun e he => hreadyAt e (List.mem_append_left _ he)
  have hbase : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree →
      max e.2 D ≤ e.1.eval (A.test i).path z.re :=
    fun e he hcf => hreadyAt (e.1, max e.2 D) (List.mem_append_right _
      (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩, rfl⟩))
  have hlogD (l : Fin m) : D ≤ (A.test i).path.referenceLog l z.re := by
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons l
    have h := hbase e he (by rw [heq]; trivial)
    rw [heq] at h
    exact (le_max_right _ _).trans h
  have hgapD (j l : Fin m) (hjl : j < l) :
      D ≤ (A.test i).path.referenceLog j z.re - (A.test i).path.referenceLog l z.re := by
    obtain ⟨e, he, heq⟩ := A.gap_comparisons j l hjl
    have h := hbase e he (by rw [heq]; exact ⟨trivial, trivial, trivial⟩)
    rw [heq] at h
    simp only [RateExpression.eval] at h
    have h' := (le_max_right e.2 D).trans h
    linarith
  have hUle : U ≤ z.re := by
    have hs := hlogD (A.test i).path.smallestNode
    rw [(A.test i).path.smallest_log z.re hstartPath] at hs
    exact (le_max_left U 0).trans (Real.exp_le_exp.mp (hDU.trans hs))
  obtain ⟨hMerr, hGerr⟩ := hU z.re hUle
  have herr : (A.test i).geometry.error.value z.re ≤ 1 / 2 :=
    (A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hstart).le).trans hGerr.le
  have hC : (A.test i).geometry.constant ≤ Cb :=
    (A.geometry_bound i).trans (hCbdef ▸ le_max_left _ _)
  have hf3 : 3 ≤ (A.test i).path.referenceLog q z.re := hD3.trans (hlogD q)
  have hpoly := hy₀ _ (hDy.trans (hlogD q))
  obtain ⟨hE1, hE2, hE3⟩ := exp_neg_budget hCbpos hε (by linarith) hKdef hpoly
  -- the band piece of z
  obtain ⟨sign, j, hh, hjq, hroom, htopj, -⟩ :=
    innerGood_band_piece (A.test i).geometry q p hq hstart hgood
  obtain ⟨hdomain, htopq⟩ := innerGood_mem_proxyDomain (A.test i).geometry q hstart hgood
  have hzat := atHeight_signedHeight sign z
  have hatroom : atHeight sign z.re (signedHeight sign z) ∈
      ((A.test i).geometry.room sign j).domain := by rw [hzat]; exact hroom
  have hzim : |z.im| = signedHeight sign z := abs_im_eq_signedHeight hh
  have hhC : signedHeight sign z ≤ Cb ^ 2 := by
    rw [← hzim]
    have hb := innerGood_im_bound (A.test i).geometry q hstart hgood
    have := pow_le_pow_left₀ (A.test i).geometry.constant_positive.le hC 2
    linarith
  have hepsq := Q.epsilon_fixed i q
  obtain ⟨μ, -, hψμ, hμerr, hμtilt⟩ := band_phase_margin (A.test i).geometry hjq hstart
    hatroom hh htopj (hgood sign) herr
    (fun _ => by
      have hcu := Q.collar_upper hp i sign j z.re (by
        rw [(A.test i).geometry.common_start]; exact hstart)
      rwa [← Q.epsilon_fixed i j] at hcu)
    (fun hjlt => by linarith [hgapD j q hjlt]) hCb1 hC hhC
    (rate_le_one_add_pow (A.test i).geometry (sign := sign) (j := q)
      (by rw [(A.test i).geometry.common_start]; exact hstart) hC (Q.polylog_bound i)
      (by linarith))
    (Real.exp_pos _).le (by rw [hepsq]; exact hE1) hE2 hE3 ha₀ (by rw [hepsq]; exact ha₀1)
    ha₀2 ha₀3
  -- the proxy logarithm against the band logarithm
  have hjqval : j.val ≤ q.val + 1 := by have := Fin.le_iff_val_le_val.mp hjq; omega
  have hlogA := (Q.inner_proxies hp).logarithm_approximation i q sign j z hq hjq hdomain hh
    (htopq sign) hroom htopj hfar
  have hscA := (Q.inner_proxies hp).scale_approximation i q q sign j z hq (Or.inl rfl) hjqval
    hdomain hh (htopq sign) hroom htopj hfar
  have hcut := farAt_lt hcutZ hstartPath (show z.re - 1 < z.re by linarith)
  have hlift := (Q.inner_proxies hp).lifted_identity i q z hq hdomain ⟨hoffset, hcut.1, hcut.2⟩
  have hwre := hlogA.trans hMerr.le
  have hwbound := norm_sub_le_exp_neg_re hwre (by
    rw [hlift]; exact hscA.trans hMerr.le)
  have hreal := (A.test i).geometry.angular_real sign j q z hjq hroom
  have hreal' : |(((A.test i).geometry.determination sign j).logarithm q z).re -
      (A.test i).path.referenceLog q z.re| ≤ 1 / 2 := hreal.trans herr
  have hw2 : ‖(Q.inner_proxies hp).logarithm i q z -
      ((A.test i).geometry.determination sign j).logarithm q z‖ ≤
        2 * Real.exp (-(A.test i).path.referenceLog q z.re) := by
    refine hwbound.trans ?_
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    have hlow := (abs_le.mp hreal').1
    have : Real.exp (-(((A.test i).geometry.determination sign j).logarithm q z).re) ≤
        Real.exp (Real.log 2 + -(A.test i).path.referenceLog q z.re) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num)] at this
    exact this
  have hψ : signedPhase (A.test i).geometry sign j q z.re (signedHeight sign z) =
      lateralSign sign * (((A.test i).geometry.determination sign j).logarithm q z).im := by
    rw [signedPhase, hzat]
  have hψ0 := signedPhase_nonnegative (A.test i).geometry hatroom hjq hh (by linarith)
  exact proxy_angle_of_margin (abs_lateralSign sign) hlift hw2 hwre hreal' hψ hψ0 hψμ hμerr
    (by rw [hzim]; exact hμtilt) ha₀

/-- The next proxy is nonnegative on the lateral boundary at the original clock allowance. -/
theorem inner_lateral_proxy_nonneg_clockWithin
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) {v : ℝ}
    (clock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v) :
    ∃ (s : ℝ) (Hl : RateThreshold m), 1 ≤ s ∧ s ≤ 1 ∧
      ClockValuesAtMost Hl v ∧
      (∀ e ∈ Hl.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧ ∀ i sign z,
      (A.test i).geometry.commonStart + s ≤ z.re → Hl.Ready (A.test i).path z.re →
      ((Q.inner_proxies hp).far.threshold.Ready (A.test i).path z.re ∧
        (Q.inner_proxies hp).error.value z.re ≤ 1 ∧
        (signedHeight sign z = ((A.test i).geometry.room sign q).good z.re →
          0 ≤ ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re)) := by
  let M := Q.inner_proxies hp
  let r := innerNext p q hq
  obtain ⟨uErr, huErr⟩ := eventually_atTop.mp
    (M.error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨uExp, huExp⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop (Q.bufferPower + 1)).eventually
      (eventually_ge_atTop ((2 : ℝ) ^ Q.bufferPower + 1)))
  let T := max 1 uExp
  have hm : 0 < m := by have := p.isLt; omega
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast (P : FreePath F) : P.smallestNode = last := by
    apply Fin.ext
    have h := P.smallest_last
    dsimp [last]
    omega
  let H : RateThreshold m := ⟨[(RateExpression.logarithm r, T),
    (RateExpression.logarithm last, Real.exp uErr)]⟩
  have hHexpressions : ∀ e ∈ H.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    have heq : e = (RateExpression.logarithm r, T) ∨
        e = (RateExpression.logarithm last, Real.exp uErr) := by
      simpa [H] using he
    rcases heq with heq | heq
    · obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons r
      exact ⟨t, ht, by rw [heq, hte]⟩
    · obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons last
      exact ⟨t, ht, by rw [heq, hte]⟩
  -- the far threshold of the proxies and the two levels, read at the point
  refine ⟨1, ⟨M.far.threshold.comparisons ++ H.comparisons⟩, le_rfl, le_rfl,
    clockValuesAtMost_append_same clock (clockValuesAtMost_of_clockFree (by
      intro e he
      simp only [H, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial) v),
    gate_append M.far.expressions hHexpressions, ?_⟩
  intro i sign z hstart hreadyHl
  let geom := (A.test i).geometry
  have hcommon : geom.commonStart < z.re := by linarith [hstart]
  have hpathStart : (A.test i).path.start < z.re :=
    lt_of_le_of_lt geom.path_start hcommon
  have hreadyFar : M.far.threshold.Ready (A.test i).path z.re := (ready_append.mp hreadyHl).1
  have hreadyLog : H.Ready (A.test i).path z.re := (ready_append.mp hreadyHl).2
  have hlog : T ≤ (A.test i).path.referenceLog r z.re := by
    have h := hreadyLog (RateExpression.logarithm r, T) (by simp [H])
    simpa [RateExpression.eval] using h
  have hlogErr : Real.exp uErr ≤ (A.test i).path.referenceLog last z.re := by
    have h := hreadyLog (RateExpression.logarithm last, Real.exp uErr) (by simp [H])
    simpa [RateExpression.eval] using h
  have hsmallest : Real.exp uErr ≤
      (A.test i).path.referenceLog (A.test i).path.smallestNode z.re := by
    rw [hlast (A.test i).path]
    exact hlogErr
  rw [(A.test i).path.smallest_log z.re hpathStart] at hsmallest
  have herrPosition : uErr ≤ z.re := (Real.exp_le_exp).mp hsmallest
  have herr : M.error.value z.re ≤ 1 := le_of_lt (huErr z.re herrPosition)
  refine ⟨hreadyFar, herr, ?_⟩
  intro hheight
  have hfloor : uExp ≤ (A.test i).path.referenceLog r z.re :=
    le_trans (le_max_right 1 uExp) hlog
  have hfge1 : 1 ≤ (A.test i).path.referenceLog r z.re :=
    le_trans (le_max_left 1 uExp) hlog
  have hfpos : 0 < (A.test i).path.referenceLog r z.re := by
    exact zero_lt_one.trans_le hfge1
  have hexpAt := huExp ((A.test i).path.referenceLog r z.re) hfloor
  have hratioPow : (2 : ℝ) ^ Q.bufferPower ≤
      Real.exp ((A.test i).path.referenceLog r z.re) /
        (A.test i).path.referenceLog r z.re ^ (Q.bufferPower + 1) := by
    linarith
  have hexpLower : (2 : ℝ) ^ Q.bufferPower *
      (A.test i).path.referenceLog r z.re ^ (Q.bufferPower + 1) ≤
        Real.exp ((A.test i).path.referenceLog r z.re) :=
    (le_div_iff₀ (pow_pos hfpos _)).mp hratioPow
  have hfpower : (A.test i).path.referenceLog r z.re ^ Q.bufferPower ≤
      (A.test i).path.referenceLog r z.re ^ (Q.bufferPower + 1) := by
    rw [pow_succ]
    calc
      _ = (A.test i).path.referenceLog r z.re ^ Q.bufferPower * 1 := by ring
      _ ≤ (A.test i).path.referenceLog r z.re ^ Q.bufferPower *
          (A.test i).path.referenceLog r z.re :=
        mul_le_mul_of_nonneg_left hfge1 (pow_nonneg hfpos.le _)
  have hpoly : (1 + (A.test i).path.referenceLog r z.re) ^ Q.bufferPower ≤
      Real.exp ((A.test i).path.referenceLog r z.re) := by
    have hsmall : (1 + (A.test i).path.referenceLog r z.re) ^ Q.bufferPower ≤
        (2 : ℝ) ^ Q.bufferPower *
          (A.test i).path.referenceLog r z.re ^ Q.bufferPower := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [hfge1]) _
    calc
      _ ≤ (2 : ℝ) ^ Q.bufferPower *
          (A.test i).path.referenceLog r z.re ^ Q.bufferPower := hsmall
      _ ≤ (2 : ℝ) ^ Q.bufferPower *
          (A.test i).path.referenceLog r z.re ^ (Q.bufferPower + 1) :=
        mul_le_mul_of_nonneg_left hfpower (by positivity)
      _ ≤ Real.exp ((A.test i).path.referenceLog r z.re) := hexpLower
  have hdenom : (1 + (A.test i).path.referenceLog r z.re) ^
      (A.test i).geometry.bufferPower ≤
        (1 + (A.test i).path.referenceLog r z.re) ^ Q.bufferPower :=
    pow_le_pow_right₀ (by linarith [hfge1]) (Q.buffer_bound i)
  have hpolyGeom : (1 + (A.test i).path.referenceLog r z.re) ^
      (A.test i).geometry.bufferPower ≤
        Real.exp ((A.test i).path.referenceLog r z.re) := hdenom.trans hpoly
  have hratio : 1 ≤ (A.test i).path.scale r z.re /
      (1 + (A.test i).path.referenceLog r z.re) ^ (A.test i).geometry.bufferPower := by
    rw [FreePath.scale]
    exact (le_div_iff₀ (pow_pos (by linarith [hfge1]) _)).2 (by simpa using hpolyGeom)
  have hgeom := inner_lateral_geometry geom p q hq sign
    hcommon hheight
  rcases hgeom with ⟨hheightNonneg, hqtop, hcoupled, hroomr, htopr, hproxy⟩
  have happrox := M.scale_approximation i q r sign r z hq
    (Or.inr (by simp [r, innerNext])) (by simp [r, innerNext])
    hproxy hheightNonneg hqtop hroomr htopr hreadyFar
  have hbuffer := geom.retained_buffer sign r r z le_rfl hroomr
  have hdetermination : 1 ≤ ((geom.determination sign r).scale r z).re := by
    exact hratio.trans hbuffer
  have habs : |(M.scale i r z - (geom.determination sign r).scale r z).re| ≤ 1 := by
    exact (Complex.abs_re_le_norm _).trans (happrox.trans herr)
  have hrealLower : -1 ≤ (M.scale i r z - (geom.determination sign r).scale r z).re :=
    (abs_le.mp habs).1
  rw [Complex.sub_re] at hrealLower
  change 0 ≤ (M.scale i r z).re
  linarith

/- Proof sketch. Let `M := Q.inner_proxies hp`, `r := innerNext p q hq`. Take `s`
from `Q.forward_ready hp` for `M.far.threshold` (expressions `M.far.expressions`),
so `M.far` and (by `packet_ready`) `G.bounds.threshold` are ready past `s`, and
also past the point where `M.error.value ≤ 1` (`tends_zero`). Let `K :=
2 * (G.bounds.constant + ∑ l, |ell l|) + G.bounds.constant + G.commonBound + 2`.
At `z` with `signedHeight sign z = good_q`: `0 < good_q` (`collar_small`), so
`z ∈ (room sign q).collar ⊆ (room sign r).domain` (`entering_overlap`), its
height is below `side_r` (`ordered`, `contours_nested`) and `z ∈ coupledDomain
sign p` (clause `q < p`). `fullCoupledValue_eqOn`, `coupled_value_near_band` at
`r` and `coupled_piece_growth` at `r` give `log⁺|G z| ≤ K' Re Z_{r,r} + K' D_q +
log (1 + commonBound)` (`enteringExceptional r = exceptional q` by unfolding).
Finally `Re Z_{r,r} z ≤ Re (M.scale i r z) + 1` by `M.scale_approximation`
(`l = q + 1`, `j = r`, `j.val ≤ q.val + 1`, height `< good_q + collar_q`). -/

/-- The lateral growth uses the same threshold as the next proxy's nonnegativity. -/
theorem inner_lateral_growth_within_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) {v : ℝ}
    (clock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v) :
    ∃ (K s : ℝ) (Hl : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ 1 ∧
      ClockValuesAtMost Hl v ∧
      (∀ e ∈ Hl.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧ ∀ i sign z,
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → Hl.Ready (A.test i).path z.re →
      signedHeight sign z = ((A.test i).geometry.room sign q).good z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re +
          K * (1 + (A.test i).path.exceptional q) := by
  let M := Q.inner_proxies hp
  let r := innerNext p q hq
  let A₀ := G.bounds.constant + ∑ l, |ell l|
  let K := 2 * A₀ + G.bounds.constant + G.commonBound + 2
  obtain ⟨s, Hl, hsone, hsle, lateralClock, hHl, hsdata⟩ := inner_lateral_proxy_nonneg_clockWithin G Q hp q hq clock
  have hs0 : 0 ≤ s := by linarith
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    exact add_nonneg G.bounds.constant_positive.le
      (Finset.sum_nonneg fun l _ => abs_nonneg (ell l))
  have hKpos : 0 < K := by
    dsimp [K]
    linarith [hA₀, G.bounds.constant_positive, G.commonBound_positive]
  have hA₀K : A₀ ≤ K := by
    dsimp [K]
    linarith [hA₀, G.bounds.constant_positive.le, G.commonBound_positive.le]
  have hGK : G.bounds.constant ≤ K := by
    dsimp [K]
    linarith [hA₀, G.commonBound_positive.le]
  have hA₀CK : A₀ + G.commonBound ≤ K := by
    dsimp [K]
    linarith [hA₀, G.bounds.constant_positive.le]
  refine ⟨K, s, Hl, hKpos, hs0, hsle, lateralClock, hHl, ?_⟩
  intro i sign z hwstart hreadyHl hheight
  have hstart : (A.test i).geometry.commonStart + s ≤ z.re := by
    linarith [(A.test i).geometry_backstep]
  have hanchor : (A.test i).workingAnchor - R.backstep ≤ z.re := by linarith
  have hcommon : (A.test i).geometry.commonStart < z.re := by
    have hone : (A.test i).geometry.commonStart + 1 ≤ z.re := by
      calc
        (A.test i).geometry.commonStart + 1 ≤
            (A.test i).geometry.commonStart + s := by linarith [hsone]
        _ ≤ z.re := hstart
    linarith
  rcases hsdata i sign z hstart hreadyHl with ⟨hfar, herr, hproxyFn⟩
  have hproxy : 0 ≤ (M.scale i r z).re := hproxyFn hheight
  have hgeometry := inner_lateral_geometry (A.test i).geometry p q hq sign hcommon hheight
  rcases hgeometry with ⟨hheightNonneg, hqtop, hcoupled, hroomr, htopr, hproxyDomain⟩
  have hready : (A.test i).InWindow G.bounds.threshold z.re :=
    ⟨hanchor, M.far.packet_ready i z.re hfar⟩
  have hroomStartR : ((A.test i).geometry.room sign r).start < z.re := by
    rw [(A.test i).geometry.common_start sign r]
    exact hcommon
  have hside : signedHeight sign z ≤ ((A.test i).geometry.room sign r).side z.re := by
    have ho := ((A.test i).geometry.room sign r).ordered z.re hroomStartR
    have hsw := ((A.test i).geometry.room sign r).side_positive z.re hroomStartR
    linarith
  have hrp : r ≤ p := by
    change r.val ≤ p.val
    dsimp [r, innerNext]
    omega
  have hstop : r < p → signedHeight sign z <
      ((A.test i).geometry.room sign r).good z.re +
        ((A.test i).geometry.room sign r).collarWidth z.re := fun _ => htopr
  have hnear := coupled_value_near_band G i sign r hrp hcoupled hroomr hcommon hstop hready
  let bandValue := ((G.packet i sign).piece r hrp).jet [] z
  have hclose : ‖fullCoupledValue G i z - bandValue‖ ≤ G.commonBound := by
    rw [fullCoupledValue_eqOn Q i sign hcoupled]
    exact hnear
  have hlogerror : Real.log (1 + ‖fullCoupledValue G i z - bandValue‖) ≤ G.commonBound := by
    have hlog := Real.log_le_sub_one_of_pos
      (show 0 < 1 + ‖fullCoupledValue G i z - bandValue‖ by positivity)
    have hnorm := hclose
    linarith
  have hvalue : logPlusNorm (fullCoupledValue G i z) ≤
      logPlusNorm bandValue + G.commonBound := by
    calc
      logPlusNorm (fullCoupledValue G i z) =
          logPlusNorm (bandValue + (fullCoupledValue G i z - bandValue)) := by
        congr 1 <;> ring
      _ ≤ logPlusNorm bandValue +
          Real.log (1 + ‖fullCoupledValue G i z - bandValue‖) := logPlusNorm_add_le _ _
      _ ≤ logPlusNorm bandValue + G.commonBound := by linarith [hlogerror]
  have hpiece := coupled_piece_growth G Q i sign r hrp hroomr hside hstop hready
  have happrox := M.scale_approximation i q r sign r z hq
    (Or.inr (by simp [r, innerNext])) (by simp [r, innerNext])
    hproxyDomain
    hheightNonneg hqtop hroomr htopr hfar
  have habs : |(M.scale i r z -
      ((A.test i).geometry.determination sign r).scale r z).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (happrox.trans herr)
  have hscale : (((A.test i).geometry.determination sign r).scale r z).re ≤
      (M.scale i r z).re + 1 := by
    have hlow := (abs_le.mp habs).1
    rw [Complex.sub_re] at hlow
    linarith
  have hrpositive : 0 < r.val := by dsimp [r, innerNext]; omega
  have hexceptional : (A.test i).path.enteringExceptional r =
      (A.test i).path.exceptional q := by
    unfold FreePath.enteringExceptional
    simp only [dif_pos hrpositive]
    have hpred : (⟨r.val - 1, by omega⟩ : Fin m) = q := by
      apply Fin.ext
      change q.val + 1 - 1 = q.val
      omega
    exact congrArg (A.test i).path.exceptional hpred
  have hexceptionalNonneg : 0 ≤ (A.test i).path.exceptional q := by
    rw [← hexceptional]
    exact enteringExceptional_nonneg (A.test i).path r
  have hraw : logPlusNorm bandValue ≤
      A₀ * (M.scale i r z).re + A₀ +
        G.bounds.constant * (A.test i).path.exceptional q := by
    calc
      logPlusNorm bandValue ≤ A₀ *
          (((A.test i).geometry.determination sign r).scale r z).re +
            G.bounds.constant * (A.test i).path.enteringExceptional r := hpiece.1
      _ ≤ A₀ * ((M.scale i r z).re + 1) +
            G.bounds.constant * (A.test i).path.exceptional q := by
        rw [hexceptional]
        exact add_le_add (mul_le_mul_of_nonneg_left hscale hA₀) le_rfl
      _ = A₀ * (M.scale i r z).re + A₀ +
            G.bounds.constant * (A.test i).path.exceptional q := by ring
  have hbase : logPlusNorm (fullCoupledValue G i z) ≤
      A₀ * (M.scale i r z).re + A₀ +
        G.bounds.constant * (A.test i).path.exceptional q + G.commonBound :=
    hvalue.trans (by linarith [hraw])
  have hmain : logPlusNorm (fullCoupledValue G i z) ≤
      K * (M.scale i r z).re + K *
        (1 + (A.test i).path.exceptional q) := by
    have hD := hexceptionalNonneg
    have hmulScale : A₀ * (M.scale i r z).re ≤ K * (M.scale i r z).re :=
      mul_le_mul_of_nonneg_right hA₀K hproxy
    have hmulD : G.bounds.constant * (A.test i).path.exceptional q ≤
        K * (A.test i).path.exceptional q := mul_le_mul_of_nonneg_right hGK hD
    calc
      logPlusNorm (fullCoupledValue G i z) ≤
          A₀ * (M.scale i r z).re + A₀ +
            G.bounds.constant * (A.test i).path.exceptional q + G.commonBound := hbase
      _ ≤ K * (M.scale i r z).re + K +
            K * (A.test i).path.exceptional q := by
        linarith [hmulScale, hmulD, hA₀CK]
      _ = K * (M.scale i r z).re + K *
            (1 + (A.test i).path.exceptional q) := by ring
  simpa [r] using hmain

#print axioms inner_proxy_real_parts_clockWithin
#print axioms inner_barrier_angle_of_proxies_within_clockWithin
#print axioms inner_lateral_growth_within_clockWithin

end Hilbert16.CleanRoom
