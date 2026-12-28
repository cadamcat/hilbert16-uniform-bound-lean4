import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalGrowthCorrectionClock
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalGrowthLevelsClock
import Hilbert16.CleanRoom.Calculus.TerminalGrowthMaximumClock
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.InnerFinal
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoupledPieceGrowth
import Hilbert16.Separation.Pending.CoupledValueNearBand
import Hilbert16.Separation.Pending.InnerLastRegion
import Hilbert16.Separation.Pending.InnerRateApproximation
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.Pending.RootCoupledGrowth
import Hilbert16.Separation.SourceGeometry
/-! # The raw coupled growth with a numerical clock allowance

The safe columns and the inner growth estimates carry the clock budgets
of their actual rays. The pure outer piece already satisfies the raw
growth estimates at the packet bounds' threshold.
Source: `03-separation.tex:435–500,1376–1394`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

open private eventually_poly_le_exp_inner_rate norm_interpolation_le_inner_rate one_le_re_interpolation
  inner_rate_collar_top_lt_succ inner_rate_collar_top_strictMono inner_rate_collar_top_before_bottom
  from Hilbert16.Separation.Pending.InnerRateApproximation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

set_option maxHeartbeats 10000000 in
/-- The last proxy's rate approximation uses numerical floors and the same clock allowance. -/
theorem inner_rate_approximation_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (hlast : innerNext p q hq = p) {v : ℝ}
    (clock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v) :
    ∃ H : RateThreshold m, ClockValuesAtMost H v ∧ (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign z, H.Ready (A.test i).path z.re →
      z ∈ coupledDomain (A.test i).geometry sign p → 0 ≤ signedHeight sign z →
      signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
        ((A.test i).geometry.room sign q).collarWidth z.re →
      1 ≤ ((G.packet i sign).rate p z).re ∧
      ‖(Q.inner_proxies hp).scale i p z - (G.packet i sign).rate p z‖ ≤ 1 / 2 ∧
        (z ∈ ((A.test i).geometry.room sign p).domain →
          ‖((A.test i).geometry.determination sign p).scale p z -
            (G.packet i sign).rate p z‖ ≤ 1) := by
  let M := Q.inner_proxies hp
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp_inner_rate 1 Q.bufferPower)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (M.error.tends_zero.eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let L : ℝ := max y₀ 1
  let D : ℝ := max L (Real.exp (max U (0 : ℝ)))
  classical
  -- D raises the clock-free comparisons only: the far threshold is one in the rate and gap
  -- inequalities (04-calculus.tex:59–68).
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
  have hlastVal : p.val = q.val + 1 := by
    have h := congrArg Fin.val hlast
    simp [innerNext] at h
    omega
  refine ⟨H, clock.enlargeClockFree D, hmap, ?_⟩
  intro i sign z hreadyAt hcoupled hheight htopq
  let P := (A.test i).path
  let geom := (A.test i).geometry
  have hstart : geom.commonStart < z.re := by
    obtain ⟨j, -, hroom, -⟩ := hcoupled
    change geom.commonStart < z.re
    rw [← geom.common_start sign j]
    exact hroom.1
  have hfarReady : M.far.threshold.Ready P z.re := by
    intro e he
    have hem : e ∈ H.comparisons := by
      change e ∈ M.far.threshold.comparisons ++
        (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))
      exact List.mem_append_left _ he
    exact hreadyAt e hem
  have hreference (l : Fin m) : D ≤ P.referenceLog l z.re := by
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
    exact (le_max_right _ _).trans hlog
  have hsmallestReady : Real.exp (max U (0 : ℝ)) ≤
      P.referenceLog P.smallestNode z.re := by
    exact (le_max_right L _).trans (hreference P.smallestNode)
  have hstartPath : P.start < z.re := geom.path_start.trans_lt hstart
  have hexpU : Real.exp (max U (0 : ℝ)) ≤ Real.exp z.re := by
    rw [P.smallest_log z.re hstartPath] at hsmallestReady
    exact hsmallestReady
  have hUle : U ≤ z.re :=
    (le_max_left U (0 : ℝ)).trans (Real.exp_le_exp.mp hexpU)
  have herror : M.error.value z.re ≤ 1 / 2 := (hU z.re hUle).le
  have hproxyDomain : z ∈ innerProxyDomain geom q := by
    have hroomStart (j : Fin m) : (geom.room sign j).start < z.re := by
      simpa only [geom.common_start] using hstart
    have horder := (geom.room sign q).ordered z.re (hroomStart q)
    have hsideWidth := (geom.room sign q).side_positive z.re (hroomStart q)
    have htopside : (geom.room sign q).good z.re +
        (geom.room sign q).collarWidth z.re < (geom.room sign q).side z.re := by
      linarith [horder.2.1]
    change geom.commonStart < z.re ∧
      ∀ σ, signedHeight σ z < (geom.room σ q).side z.re
    refine ⟨hstart, ?_⟩
    intro σ
    by_cases hσ : σ = sign
    · subst σ
      exact htopq.trans htopside
    · have hσ' : σ = !sign := by cases sign <;> cases σ <;> simp_all
      rw [hσ']
      have hflip : signedHeight (!sign) z = - signedHeight sign z := by
        cases sign <;> simp [signedHeight, lateralSign]
      rw [hflip]
      have hroomStartOpp : (geom.room (!sign) q).start < z.re := by
        rw [geom.common_start]
        exact hstart
      have horderOpp := (geom.room (!sign) q).ordered z.re hroomStartOpp
      have hsideWidthOpp := (geom.room (!sign) q).side_positive z.re hroomStartOpp
      have hcollarOpp := (geom.room (!sign) q).collar_positive z.re hroomStartOpp
      have hgoodOpp := (geom.room (!sign) q).collar_small z.re hroomStartOpp
      have hsidepos : 0 < (geom.room (!sign) q).side z.re := by
        linarith [hgoodOpp.1, horderOpp.2.1]
      linarith
  have hlogone : 1 ≤ P.referenceLog p z.re := by
    have h1L : 1 ≤ L := le_max_right y₀ 1
    have hLD : L ≤ D := le_max_left L _
    exact h1L.trans (hLD.trans (hreference p))
  have hy₀log : y₀ ≤ P.referenceLog p z.re := by
    exact (le_max_left y₀ 1).trans ((le_max_left L _).trans (hreference p))
  have hpoly : (1 + P.referenceLog p z.re) ^ Q.bufferPower ≤
      Real.exp (P.referenceLog p z.re) := by
    simpa only [one_mul] using hy₀ _ hy₀log
  have hbase : 0 < 1 + P.referenceLog p z.re := by linarith
  have hden : 0 < (1 + P.referenceLog p z.re) ^ geom.bufferPower :=
    pow_pos hbase _
  have hpow : (1 + P.referenceLog p z.re) ^ geom.bufferPower ≤
      (1 + P.referenceLog p z.re) ^ Q.bufferPower :=
    pow_le_pow_right₀ (by linarith) (Q.buffer_bound i)
  have hfloor : 1 ≤ Real.exp (P.referenceLog p z.re) /
      (1 + P.referenceLog p z.re) ^ geom.bufferPower := by
    apply (le_div_iff₀ hden).2
    simpa only [one_mul] using hpow.trans hpoly
  have hindex : p.val ≤ q.val + 1 := by omega
  have hlastScale : p = q ∨ p.val = q.val + 1 := Or.inr hlastVal
  have hlocalApprox (j : Fin m) (hjp : j ≤ p) (hjindex : j.val ≤ q.val + 1)
      (hroom : z ∈ (geom.room sign j).domain)
      (htopj : signedHeight sign z < (geom.room sign j).good z.re +
        (geom.room sign j).collarWidth z.re) :
      1 ≤ ((geom.determination sign j).scale p z).re ∧
        ‖M.scale i p z - (geom.determination sign j).scale p z‖ ≤ 1 / 2 := by
    have hret := geom.retained_buffer sign j p z hjp hroom
    change Real.exp (P.referenceLog p z.re) /
      (1 + P.referenceLog p z.re) ^ geom.bufferPower ≤
        ((geom.determination sign j).scale p z).re at hret
    have hreal := hfloor.trans hret
    have happ := M.scale_approximation i q p sign j z hq hlastScale hjindex
      hproxyDomain hheight htopq hroom htopj hfarReady
    exact ⟨hreal, happ.trans herror⟩
  have htopMono (j l : Fin m) (hjl : j ≤ l) :
      (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re ≤
        (geom.room sign l).good z.re + (geom.room sign l).collarWidth z.re := by
    exact (inner_rate_collar_top_strictMono geom sign hstart).monotone hjl
  have hratePosApprox : 1 ≤ ((G.packet i sign).rate p z).re ∧
      ‖M.scale i p z - (G.packet i sign).rate p z‖ ≤ 1 / 2 := by
    rcases (G.packet i sign).cover z hcoupled with hpiece | hcollar
    · obtain ⟨j, hjp, hclosed⟩ := hpiece
      have hjleq : j ≤ q := by
        by_contra hnot
        have hqj : q < j := lt_of_not_ge hnot
        have hjpos : 0 < j.val := by omega
        let prev : Fin m := ⟨j.val - 1, by omega⟩
        have hqprev : q ≤ prev := by
          apply Fin.le_iff_val_le_val.mpr
          dsimp only [prev]
          omega
        have hprevj : prev < j := by
          apply Fin.lt_iff_val_lt_val.mpr
          dsimp only [prev]
          omega
        have htopLower := htopMono q prev hqprev
        have hclosedLower := hclosed.2.1 hjpos
        linarith
      have hjltp : j < p := lt_of_le_of_lt hjleq hq
      have hjindex : j.val ≤ q.val + 1 := by omega
      have hroom := hclosed.1
      have htopj : signedHeight sign z <
          (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re := by
        have hstop := hclosed.2.2 hjltp
        have hw := (geom.room sign j).collar_positive z.re
          (by simpa only [geom.common_start] using hstart)
        linarith
      obtain ⟨hreal, happ⟩ := hlocalApprox j hjp hjindex hroom htopj
      have hlocal := (G.packet i sign).closed_rate_local j hjp p z le_rfl hclosed hcoupled
      have hrate : (G.packet i sign).rate p z =
          (geom.determination sign j).scale p z := hlocal.eq_of_nhds
      rw [hrate]
      exact ⟨hreal, happ⟩
    · obtain ⟨j, hjp, hcollar⟩ := hcollar
      have hjleq : j ≤ q := by
        by_contra hnot
        have hqj : q < j := lt_of_not_ge hnot
        have hsep := inner_rate_collar_top_before_bottom geom sign hstart hqj
        have hcollarLower := (abs_lt.mp hcollar.2).1
        linarith
      let next : Fin m := ⟨j.val + 1,
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjp) p.isLt⟩
      have hjnext : j.val + 1 < m := by
        have := p.isLt
        change j.val < p.val at hjp
        omega
      have hnextval : next.val = j.val + 1 := rfl
      have hnextle : next ≤ p := Nat.succ_le_of_lt hjp
      have hjlt : j < next := by
        apply Fin.lt_iff_val_lt_val.mpr
        simp [next]
      have hjindex : j.val ≤ q.val + 1 := by omega
      have hnextindex : next.val ≤ q.val + 1 := by omega
      have hroomj := hcollar.1
      have htopj : signedHeight sign z <
          (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re := by
        have hupper := (abs_lt.mp hcollar.2).2
        linarith
      have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
        apply Fin.ext
        simp [next]
      have hroomnext : z ∈ (geom.room sign next).domain := by
        apply geom.entering_overlap sign next (by simp [next])
        simpa only [hprev] using hcollar
      have hsep := inner_rate_collar_top_lt_succ geom sign hjnext hstart
      have hnextEq :
          (⟨j.val + 1, hjnext⟩ : Fin m) = next := by
        apply Fin.ext
        simp [next]
      rw [hnextEq] at hsep
      have hwidthNext := (geom.room sign next).collar_positive z.re
        (by simpa only [geom.common_start] using hstart)
      have htopnext : signedHeight sign z <
          (geom.room sign next).good z.re + (geom.room sign next).collarWidth z.re := by
        have hupper := (abs_lt.mp hcollar.2).2
        linarith
      obtain ⟨hrealj, happj⟩ := hlocalApprox j hjp.le hjindex hroomj htopj
      obtain ⟨hrealnext, happnext⟩ :=
        hlocalApprox next hnextle hnextindex hroomnext htopnext
      obtain ⟨θ, hθ, hθeq⟩ :=
        ((G.packet i sign).joinRule j hjp).real_range z hcollar
      have hrate0 := (G.packet i sign).rate_interpolation j hjp p z le_rfl
        hcollar hcoupled
      have hrate : (G.packet i sign).rate p z =
          (1 - (θ : ℂ)) * (geom.determination sign j).scale p z +
            (θ : ℂ) * (geom.determination sign next).scale p z := by
        rw [hrate0, hθeq]
      have hpos := one_le_re_interpolation hθ hrealj hrealnext
      have happ : ‖M.scale i p z - (G.packet i sign).rate p z‖ ≤ 1 / 2 := by
        have hidentity : M.scale i p z - (G.packet i sign).rate p z =
            (1 - (θ : ℂ)) * (M.scale i p z - (geom.determination sign j).scale p z) +
              (θ : ℂ) * (M.scale i p z - (geom.determination sign next).scale p z) := by
          rw [hrate]
          ring
        rw [hidentity]
        exact norm_interpolation_le_inner_rate hθ happj happnext
      exact ⟨by rw [hrate]; exact hpos, happ⟩
  obtain ⟨hrealRate, hrateApprox⟩ := hratePosApprox
  refine ⟨hrealRate, hrateApprox, ?_⟩
  intro houter
  have htopP : signedHeight sign z <
      (geom.room sign p).good z.re + (geom.room sign p).collarWidth z.re := by
    have hmono := htopMono q p (le_of_lt hq)
    exact htopq.trans_le hmono
  have houterApprox := M.scale_approximation i q p sign p z hq hlastScale hindex
    hproxyDomain hheight htopq houter htopP hfarReady
  calc
    _ = ‖((geom.determination sign p).scale p z - M.scale i p z) +
        (M.scale i p z - (G.packet i sign).rate p z)‖ := by congr 1 <;> ring
    _ ≤ ‖(geom.determination sign p).scale p z - M.scale i p z‖ +
        ‖M.scale i p z - (G.packet i sign).rate p z‖ := norm_add_le _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add (by simpa only [norm_sub_rev] using houterApprox.trans herror)
      hrateApprox
    _ = 1 := by norm_num

set_option maxHeartbeats 10000000 in
/-- Both exceptional-size cases use the clock allowance of the safe box. -/
theorem innerLevelSafe_within_of_growth_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) {S_g v vGrowth : ℝ}
    (hgrowth : InnerLevelGrowthAtClock G (Q.inner_proxies hp) q hq S_g vGrowth)
    (nonneg : 0 ≤ v) (proxyClock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v)
    (controlClock : ClockValuesAtMost Q.far.threshold v) (boundsClock : ClockValuesAtMost G.bounds.threshold v) :
    InnerLevelSafeAtClock G (Q.inner_proxies hp) q hq (2 * S_g + 3 * (Q.inner_proxies hp).offset + 7)
      (max vGrowth (v + 1) + 1) := by
  obtain ⟨K₁, s₁, H₁, hK₁, hs₁, hs₁le, clock₁, hH₁, hbox⟩ :=
    innerLevelSafe_box_within_clockWithin G Q hp q hq hgrowth nonneg proxyClock controlClock boundsClock
  obtain ⟨s₂, H₂, hs₂, hs₂le, clock₂, hH₂, habs⟩ := innerLevel_exceptional_absorbed_within_clockWithin G Q hp q hq proxyClock
  obtain ⟨H₃, clock₃, hH₃, hreal⟩ := inner_proxy_real_parts_clockWithin G Q hp q hq proxyClock
  obtain ⟨K₀, s₀, H₀, hK₀, hs₀, hs₀le, growthClock, hH₀, hg⟩ := hgrowth
  let vOut := max vGrowth (v + 1) + 1
  have vLe : v ≤ vOut := by dsimp [vOut]; linarith [le_max_right vGrowth (v + 1)]
  have gLe : vGrowth ≤ vOut := by dsimp [vOut]; linarith [le_max_left vGrowth (v + 1)]
  have clocks := clockValuesAtMost_append_same
    (clockValuesAtMost_append_same (clockValuesAtMost_append_same clock₁ (clock₂.mono vLe)) (clock₃.mono vLe))
    (growthClock.mono gLe)
  refine ⟨K₁ + 2 * K₀, s₀ + s₁ + s₂ + 1,
    ⟨H₁.comparisons ++ H₂.comparisons ++ H₃.comparisons ++ H₀.comparisons⟩, by positivity, by positivity,
    by linarith, clocks, gate_append (gate_append (gate_append hH₁ hH₂) hH₃) hH₀, ?_⟩
  intro i u hu hur hsafe z hz hzu
  have hcw := (A.test i).geometry_backstep
  have hre : 1 ≤ ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re :=
    (hreal i z (by rw [hzu]; linarith)
      (by rw [hzu]; exact ready_of_subset (fun e he => by simp [he]) hur)
      (fun sign => (hz.2 sign).le)).2
  by_cases hD : (A.test i).path.scale (innerNext p q hq) u /
      Real.rpow ((A.test i).path.referenceLog (innerNext p q hq) u)
        ((A.test i).geometry.sidePower + 3) < (A.test i).path.exceptional q
  · have h1 := hbox i u (by linarith) (ready_of_subset (fun e he => by simp [he]) hur) hsafe hD z hz hzu
    nlinarith
  · have h2 := habs i u (by linarith) (ready_of_subset (fun e he => by simp [he]) hur)
      (not_lt.mp hD) z hz hzu
    have h3 := hg i z hz (by rw [hzu]; linarith)
      (by rw [hzu]; exact ready_of_subset (fun e he => by simp [he]) hur)
    nlinarith

set_option maxHeartbeats 10000000 in
/-- The final transfer to the original domains retains combined clock bounds. -/
theorem coupledInnerGrowth_within_of_last_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (hlast : innerNext p q hq = p) {S_g S_s v vGrowth vSafe : ℝ}
    (proxyClock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v)
    (boundsClock : ClockValuesAtMost G.bounds.threshold v)
    (hgrowth : InnerLevelGrowthAtClock G (Q.inner_proxies hp) q hq S_g vGrowth)
    (hsafe : InnerLevelSafeAtClock G (Q.inner_proxies hp) q hq S_s vSafe) :
    ∃ H : CoupledInnerGrowth G, H.backstep ≤ S_g + S_s + 1 ∧
      ClockValuesAtMost H.threshold (max (max (max v vGrowth) vSafe) v) := by
  set M := Q.inner_proxies hp with hMdef
  have hqp : q.val + 1 = p.val := by
    have := congrArg Fin.val hlast; simpa [innerNext] using this
  obtain ⟨K₁, s₁, H₁, hK₁, hs₁, hs₁le, clock₁, hH₁, hg⟩ := hgrowth
  obtain ⟨K₂, s₂, H₂, hK₂, hs₂, hs₂le, clock₂, hH₂, hs⟩ := hsafe
  obtain ⟨H₇, rateClock, hH₇, hrate⟩ := inner_rate_approximation_clockWithin G Q hp q hq hlast proxyClock
  -- the bounds' threshold and those of the three inner statements, read at the point
  let Hin : RateThreshold m :=
    ⟨G.bounds.threshold.comparisons ++ H₁.comparisons ++ H₂.comparisons ++ H₇.comparisons⟩
  set Kb := G.bounds.constant with hKbdef
  have hKb : 0 < Kb := G.bounds.constant_positive
  set Kp := G.bounds.constant + ∑ l, |ell l| with hKpdef
  have hKp : 0 ≤ Kp := by positivity
  set Lc := Real.log (1 + G.commonBound) with hLcdef
  have hLc : 0 ≤ Lc := Real.log_nonneg (by linarith [G.commonBound_positive])
  set K := 2 * K₁ + 2 * K₂ + 2 * Kp + Lc + Kb + 1 with hKdef
  have hK : 0 < K := by positivity
  set bstep := s₁ + s₂ + 1 with hbdef
  -- the bound at a point on the nonnegative side of its sign
  have hpoint : ∀ i sign z, (A.test i).workingAnchor - R.backstep + bstep ≤ z.re →
      z ∈ coupledDomain (A.test i).geometry sign p → 0 ≤ signedHeight sign z →
      Hin.Ready (A.test i).path z.re →
      logPlusNorm ((G.packet i sign).value z) ≤
          K * ((G.packet i sign).rate p z).re + K * (A.test i).path.enteringExceptional p ∧
        (SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re →
          logPlusNorm ((G.packet i sign).value z) ≤ K * ((G.packet i sign).rate p z).re) := by
    intro i sign z hre hz hnn hready
    set geom := (A.test i).geometry with hgeom
    have hcw : geom.commonStart = (A.test i).workingAnchor - R.backstep :=
      (A.test i).geometry_backstep
    have hstart : geom.commonStart < z.re := by linarith
    have hreadyG : G.bounds.threshold.Ready (A.test i).path z.re :=
      ready_of_subset (fun e he => by simp [Hin, he]) hready
    have hready₁ : H₁.Ready (A.test i).path z.re := ready_of_subset (fun e he => by simp [Hin, he]) hready
    have hready₂ : H₂.Ready (A.test i).path z.re := ready_of_subset (fun e he => by simp [Hin, he]) hready
    have hready₇ : H₇.Ready (A.test i).path z.re := ready_of_subset (fun e he => by simp [Hin, he]) hready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re := ⟨by linarith, hreadyG⟩
    have hDeq := enteringExceptional_eq_of_succ (A.test i).path hqp
    have hD : 0 ≤ (A.test i).path.enteringExceptional p := enteringExceptional_nonneg _ p
    have hval := fullCoupledValue_eqOn Q i sign hz
    have hlabel := Q.raw_labels sign p le_rfl
    rcases inner_last_region geom hqp hz hstart hnn with hA | ⟨hB1, hB2, hB3⟩ | hC
    · -- below the good contour of band `p - 1`
      have hW : z ∈ innerGoodDomain geom q := by
        refine ⟨hstart, ?_⟩
        intro sign'
        by_cases hs' : sign' = sign
        · subst hs'; exact hA
        · have hgood := ((geom.room sign' q).collar_small z.re
            (by rw [geom.common_start]; exact hstart)).1
          have hneg : signedHeight sign' z = -signedHeight sign z := by
            cases sign <;> cases sign' <;> simp_all [signedHeight, lateralSign]
          linarith
      have hcpos := (geom.room sign q).collar_positive z.re
        (by rw [geom.common_start]; exact hstart)
      obtain ⟨hR1, hR2, -⟩ := hrate i sign z hready₇ hz hnn (by linarith)
      have hZre : (M.scale i (innerNext p q hq) z).re ≤ ((G.packet i sign).rate p z).re + 1 / 2 := by
        rw [hlast]
        have := (abs_le.mp ((Complex.abs_re_le_norm _).trans hR2)).2
        simp only [Complex.sub_re] at this; linarith
      constructor
      · have h1 := hg i z hW (by linarith) hready₁
        rw [hval] at h1
        rw [hDeq]
        have : K₁ * (M.scale i (innerNext p q hq) z).re ≤
            K₁ * (((G.packet i sign).rate p z).re + 1 / 2) := by gcongr
        have hE := exceptional_nonneg (P := (A.test i).path) q
        nlinarith
      · intro hsafeCol
        have h1 := hs i z.re (by linarith) hready₂ hsafeCol z hW rfl
        rw [hval] at h1
        have : K₂ * (M.scale i (innerNext p q hq) z).re ≤
            K₂ * (((G.packet i sign).rate p z).re + 1 / 2) := by gcongr
        nlinarith
    · -- the upper half of the entering collar
      obtain ⟨hR1, -, hR3⟩ := hrate i sign z hready₇ hz hnn hB2
      have hR3' := hR3 hB3
      have hZre : ((geom.determination sign p).scale p z).re ≤
          ((G.packet i sign).rate p z).re + 1 := by
        have := (abs_le.mp ((Complex.abs_re_le_norm _).trans hR3')).2
        simp only [Complex.sub_re] at this; linarith
      have hnear := coupled_value_near_band G i sign p le_rfl hz hB3 hstart
        (fun h => absurd h (lt_irrefl p)) hwin
      have hside : signedHeight sign z ≤ (geom.room sign p).side z.re := by
        have hsu : geom.commonStart < z.re := hstart
        have h1 := ((geom.room sign q).ordered z.re (by rw [geom.common_start]; exact hsu)).2.1
        have h2 := (geom.room sign q).side_positive z.re (by rw [geom.common_start]; exact hsu)
        have hp1 : q.val + 1 < m := by omega
        have h3 := geom.contours_nested sign q hp1 z.re hsu
        have hpe : (⟨q.val + 1, hp1⟩ : Fin m) = p := Fin.ext hqp
        rw [hpe] at h3
        have h4 := ((geom.room sign p).ordered z.re (by rw [geom.common_start]; exact hsu)).2.1
        have h5 := (geom.room sign p).collar_positive z.re (by rw [geom.common_start]; exact hsu)
        have h6 := (geom.room sign p).side_positive z.re (by rw [geom.common_start]; exact hsu)
        linarith
      obtain ⟨hpg, hps⟩ := coupled_piece_growth G Q i sign p le_rfl hB3 hside
        (fun h => absurd h (lt_irrefl p)) hwin
      have hsplit : (G.packet i sign).value z = ((G.packet i sign).piece p le_rfl).jet [] z +
          ((G.packet i sign).value z - ((G.packet i sign).piece p le_rfl).jet [] z) := by ring
      have hlog := logPlusNorm_add_le (((G.packet i sign).piece p le_rfl).jet [] z)
        ((G.packet i sign).value z - ((G.packet i sign).piece p le_rfl).jet [] z)
      rw [← hsplit] at hlog
      have hLc' : Real.log (1 + ‖(G.packet i sign).value z -
          ((G.packet i sign).piece p le_rfl).jet [] z‖) ≤ Lc :=
        Real.log_le_log (by positivity) (by linarith)
      have hZ0 : 0 ≤ ((geom.determination sign p).scale p z).re := outer_scale_re_nonneg geom sign p hB3
      constructor
      · have : Kp * ((geom.determination sign p).scale p z).re ≤
            Kp * (((G.packet i sign).rate p z).re + 1) := by gcongr
        nlinarith
      · intro hsafeCol
        have h1 := hps hsafeCol
        have : Kp * ((geom.determination sign p).scale p z).re ≤
            Kp * (((G.packet i sign).rate p z).re + 1) := by gcongr
        nlinarith
    · -- the closed outer piece
      obtain ⟨h1, h2⟩ := inner_last_outer_piece G Q i sign hz hC hwin
      have hroom : z ∈ (geom.room sign p).domain := hC.1
      have hr : (G.packet i sign).rate p z = (geom.determination sign p).scale p z :=
        ((G.packet i sign).closed_rate_local p le_rfl p z le_rfl hC hz).eq_of_nhds
      have hZ0 : 0 ≤ ((G.packet i sign).rate p z).re := by
        rw [hr]; exact outer_scale_re_nonneg geom sign p hroom
      have hKbK : Kb ≤ K := by simp only [hKdef]; linarith
      refine ⟨h1.trans ?_, fun hsafeCol => (h2 hsafeCol).trans ?_⟩
      · gcongr
      · gcongr
  -- both signs
  have hboth : ∀ i sign z, (A.test i).workingAnchor - R.backstep + bstep ≤ z.re →
      z ∈ coupledDomain (A.test i).geometry sign p →
      Hin.Ready (A.test i).path z.re →
      logPlusNorm ((G.packet i sign).value z) ≤
          K * ((G.packet i sign).rate p z).re + K * (A.test i).path.enteringExceptional p ∧
        (SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re →
          logPlusNorm ((G.packet i sign).value z) ≤ K * ((G.packet i sign).rate p z).re) := by
    intro i sign z hre hz hready
    by_cases hnn : 0 ≤ signedHeight sign z
    · exact hpoint i sign z hre hz hnn hready
    · push Not at hnn
      have hz' := coupledDomain_opposite_of_neg_height (A.test i).geometry p hz hnn
      have hflip : signedHeight (!sign) z = -signedHeight sign z := by
        cases sign <;> simp [signedHeight, lateralSign]
      have hnn' : 0 ≤ signedHeight (!sign) z := by rw [hflip]; linarith
      have hveq : (G.packet i sign).value z = (G.packet i (!sign)).value z := by
        cases sign
        · exact (Q.value_overlap i ⟨hz', hz⟩).symm
        · exact Q.value_overlap i ⟨hz, hz'⟩
      have hreq : (G.packet i sign).rate p z = (G.packet i (!sign)).rate p z := by
        cases sign
        · exact (Q.rate_overlap i p le_rfl ⟨hz', hz⟩).symm
        · exact Q.rate_overlap i p le_rfl ⟨hz, hz'⟩
      rw [hveq, hreq]
      exact hpoint i (!sign) z hre hz' hnn' hready
  refine ⟨{
    constant := K
    constant_positive := hK
    raw_constant_le := by simp only [hKdef]; linarith [hK₁, hK₂, hKp, hLc]
    backstep := bstep
    backstep_nonnegative := by positivity
    threshold := Hin
    threshold_expressions :=
      gate_append (gate_append (gate_append G.bounds.threshold_expressions hH₁) hH₂) hH₇
    source_ready := fun _ _ h => ready_of_subset (fun e he => by simp [Hin, he]) h
    growth := fun i sign z hre hz _ hready => (hboth i sign z hre hz hready).1
    safe_columns := ?_ }, ?_, clockValuesAtMost_append (clockValuesAtMost_append
    (clockValuesAtMost_append boundsClock clock₁) clock₂) rateClock⟩
  intro i a ha _ hready
  have hcw := (A.test i).geometry_backstep
  obtain ⟨u, hu, hsafeCol⟩ := G.bounds.safe_columns i a
    (by have : 0 ≤ bstep := by positivity
        linarith) (fun u hu => ready_of_subset (fun e he => by simp [Hin, he]) (hready u hu))
  refine ⟨u, hu, hsafeCol, ?_⟩
  intro sign z hz hzu _ hready'
  have hre : (A.test i).workingAnchor - R.backstep + bstep ≤ z.re := by
    rw [hzu]; linarith [hu.1]
  exact (hboth i sign z hre hz hready').2 (hzu ▸ hsafeCol)
  change bstep ≤ S_g + S_s + 1
  linarith

set_option maxHeartbeats 10000000 in
/-- At the first band the growth uses the original bound's clock values. -/
theorem exists_coupled_raw_growth_root_within_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) {v : ℝ} (clock : ClockValuesAtMost G.bounds.threshold v) :
    ∃ g : CoupledGrowth G, g.backstep = 0 ∧ ClockValuesAtMost g.threshold v := by
  have hlabel : ∀ sign, (sign, (⟨p.castSucc, prefixCoefficients ell p⟩ : PacketLabel m)) ∈
      R.labels := fun sign => Q.raw_labels sign p le_rfl
  refine ⟨{
    constant := G.bounds.constant
    constant_positive := G.bounds.constant_positive
    backstep := 0
    backstep_nonnegative := le_rfl
    threshold := G.bounds.threshold
    threshold_expressions := G.bounds.threshold_expressions
    source_ready := fun _ _ h => h
    growth := ?_
    side_growth := ?_
    safe_columns := ?_ }, rfl, clock⟩
  · intro i sign z hstart hz hready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re := ⟨by linarith, hready⟩
    have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
      ⟨mem_room_of_mem_coupledDomain_root (A.test i).geometry sign hp hz,
        (coupledDomain_below_outer_side _ hz).le⟩
    rw [coupled_value_eq_raw_root G hp i sign hz hwin (hlabel sign),
      coupled_rate_eq_scale_root G hp i sign hz]
    exact G.bounds.raw_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨⟨hbelow, hwin⟩, Or.inl ⟨p, _, rfl, hlabel sign, hbelow⟩⟩
  · intro i sign z hstart hz hnear hready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re := ⟨by linarith, hready⟩
    rw [coupled_value_eq_raw_root G hp i sign hz hwin (hlabel sign),
      coupled_rate_eq_scale_root G hp i sign hz]
    exact G.bounds.side_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨hnear, hwin⟩ (Or.inl ⟨p, _, rfl, hlabel sign, BandRoom.fringe_subset_belowSide _ hnear⟩)
  · intro i a hwa hstart hready
    have hpath : (A.test i).geometry.commonStart < a := by
      have h1 := (A.test i).geometry.path_start
      have h2 := (A.test i).geometry.common_start true p
      have h3 := hstart true p
      linarith
    obtain ⟨u, hu, hsafe⟩ := G.bounds.safe_columns i a hpath hready
    refine ⟨u, hu, fun sign z hz hre hready' => ?_⟩
    have hwin : (A.test i).InWindow G.bounds.threshold z.re :=
      ⟨by linarith [hu.1], hready'⟩
    have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
      ⟨mem_room_of_mem_coupledDomain_root (A.test i).geometry sign hp hz,
        (coupledDomain_below_outer_side _ hz).le⟩
    rw [coupled_value_eq_raw_root G hp i sign hz hwin (hlabel sign),
      coupled_rate_eq_scale_root G hp i sign hz]
    exact hsafe.growth sign p (prefixCoefficients ell p) [] Q.zeroth z hbelow hre hwin
      (Or.inl ⟨p, _, rfl, hlabel sign, hbelow⟩)

set_option maxHeartbeats 10000000 in
/-- The growth on the outer piece retains the clock allowance of the inner estimate. -/
theorem coupledGrowth_within_of_inner_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (H : CoupledInnerGrowth G) {v : ℝ} (clock : ClockValuesAtMost H.threshold v) :
    ∃ g : CoupledGrowth G, g.backstep = H.backstep ∧ ClockValuesAtMost g.threshold v := by
  have hlabel : ∀ sign, (sign, (⟨p.castSucc, prefixCoefficients ell p⟩ : PacketLabel m)) ∈
      R.labels := fun sign => Q.raw_labels sign p le_rfl
  have hK := H.raw_constant_le
  refine ⟨{
    constant := H.constant
    constant_positive := H.constant_positive
    backstep := H.backstep
    backstep_nonnegative := H.backstep_nonnegative
    threshold := H.threshold
    threshold_expressions := H.threshold_expressions
    source_ready := H.source_ready
    growth := ?_
    side_growth := ?_
    safe_columns := ?_ }, rfl, clock⟩
  · intro i sign z hstart hz hready
    by_cases hint : z ∈ coupledInterior (A.test i).geometry sign p p
    · have hwin : (A.test i).InWindow G.bounds.threshold z.re :=
        ⟨by linarith [H.backstep_nonnegative], H.source_ready i z.re hready⟩
      have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
        ⟨hint.1, (coupledDomain_below_outer_side _ hz).le⟩
      rw [coupled_value_eq_raw_outer G i sign hint hz hwin,
        coupled_rate_eq_scale_outer G i sign hint hz]
      have hraw := G.bounds.raw_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
        ⟨⟨hbelow, hwin⟩, Or.inl ⟨p, _, rfl, hlabel sign, hbelow⟩⟩
      have h1 := outer_scale_re_nonneg (A.test i).geometry sign p hint.1
      have h2 := enteringExceptional_nonneg (A.test i).path p
      nlinarith
    · exact H.growth i sign z hstart hz hint hready
  · intro i sign z hstart hz hfringe hready
    have hint := mem_coupledInterior_outer_of_fringe (A.test i).geometry sign hfringe
    have hwin : (A.test i).InWindow G.bounds.threshold z.re :=
      ⟨by linarith [H.backstep_nonnegative], H.source_ready i z.re hready⟩
    rw [coupled_value_eq_raw_outer G i sign hint hz hwin,
      coupled_rate_eq_scale_outer G i sign hint hz]
    have hraw := G.bounds.side_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨hfringe, hwin⟩
      (Or.inl ⟨p, _, rfl, hlabel sign, BandRoom.fringe_subset_belowSide _ hfringe⟩)
    have h1 := outer_scale_re_nonneg (A.test i).geometry sign p hint.1
    nlinarith
  · intro i a hstart hrooms hready
    obtain ⟨u, hu, hsafe, hinner⟩ := H.safe_columns i a hstart hrooms hready
    refine ⟨u, hu, fun sign z hz hre hready' => ?_⟩
    by_cases hint : z ∈ coupledInterior (A.test i).geometry sign p p
    · have hwin : (A.test i).InWindow G.bounds.threshold z.re :=
        ⟨by linarith [H.backstep_nonnegative, hu.1], H.source_ready i z.re hready'⟩
      have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
        ⟨hint.1, (coupledDomain_below_outer_side _ hz).le⟩
      rw [coupled_value_eq_raw_outer G i sign hint hz hwin,
        coupled_rate_eq_scale_outer G i sign hint hz]
      have hraw := hsafe.growth sign p (prefixCoefficients ell p) [] Q.zeroth z
        hbelow hre hwin (Or.inl ⟨p, _, rfl, hlabel sign, hbelow⟩)
      have h1 := outer_scale_re_nonneg (A.test i).geometry sign p hint.1
      nlinarith
    · exact hinner sign z hz hre hint hready'

#print axioms coupledInnerGrowth_within_of_last_clockWithin
#print axioms exists_coupled_raw_growth_root_within_clockWithin
#print axioms coupledGrowth_within_of_inner_clockWithin

end Hilbert16.CleanRoom
