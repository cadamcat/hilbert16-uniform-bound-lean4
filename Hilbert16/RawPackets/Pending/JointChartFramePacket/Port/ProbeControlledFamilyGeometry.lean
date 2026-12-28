import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorExponential
import Hilbert16.Blueprint.FlagCalculus.OrdinaryRoomStrips
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftExp
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthExp
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.FlagPaths.VariationCapControl
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.ProbeChartPathData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.ProbeTestGeometry
/-! # Controlled probe families before chart coverage -/

noncomputable section

namespace Hilbert16.RawPackets.FrameDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply
open scoped Topology

open private AimedContours.dominanceWeight probeCeiling probeOrdinary StandardKind
  exists_standardThreshold ordinaryRoom_bounded probeCenter probeJet_bounds
  probeMemberRate probeMemberRate_le probeMemberRate_le_tau probeMemberRate_mul_backstep_le
  probeMemberRate_pos probeRate probeRate_compact probe_tail_ready
  rateExpression_eval_eq_of_referenceLog standardKind_diverges tendsto_probeExp_real
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
open private ProbeChartPaths
  from Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.ProbeChartPathData

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/- Proof sketch. Choose a geometric tail and apply exists_probeTest_geometry.
Copy the old exponential jets, Taylor backgrounds, return, growth and drift;
use only the standard threshold and probe_tail_ready for forward thresholds.
Retain each actual test, log region, clipped path and chart context.
Source: 02-flags.tex:288–336,412–428; 03-separation.tex:91–112,1335–1392;
04-calculus.tex:46–88,704–790. -/
/-- The actual probe tests form a controlled family before choosing coverage
or packet evaluations, while retaining their full original geometry.
Source: 02-flags.tex:288–336,412–428; 03-separation.tex:91–112,1335–1392;
04-calculus.tex:46–88,704–790. -/
theorem exists_probeControlledFamily_geometry (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (hJ : 1 ≤ J) (V : ControlledPathVariations X₀ J) (_hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (probeOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder))
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (probeCeiling (X.plan R).working))
    (hUC : ∀ q h, (UC.construction q h).geometry.commonStart =
        (V.path q).anchor - seedBackstep (X.plan R).working / 2 ∧
      (UC.construction q h).geometry.sideWeight =
        max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F))
    : ∃ (q₀ : ℕ) (Tf : ControlledPacketTests F b (X.plan R).working ℕ),
      UC.first ≤ q₀ ∧
      (∀ e ∈ Tf.threshold.comparisons, StandardKind e.1) ∧
      Tf.UniformForwardThresholds ∧
      (∀ i,
        let q := i + q₀
        let t := Tf.test i
        ProbeGeometrySpec X R T σ₀ X₀ UC q t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open
            Cx.analytic) := by
  classical
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨Th, hTl, hTs, hTg, hTsg, hThk⟩ := exists_standardThreshold m
  obtain ⟨Serr, hSerr⟩ := eventually_atTop.1
    ((tendsto_order.1 UC.error.tends_zero).2 (1 / 4) (by norm_num))
  set L := max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) +
    seedBackstep (X.plan R).working / 2 + 1 with hL_def
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop L)
  set q₀ := max UC.first q₂
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
  have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
    intro i
    simpa [Hilbert16.FlagPaths.anchorOf] using hq₂ (i + q₀) (by omega)
  have hmem : ∀ i, ∃ tst : PacketTest F n b (X.plan R).working,
      ProbeGeometrySpec X R T σ₀ X₀ UC (i + q₀) tst ∧
      (∀ sign j z, z ∈ (tst.geometry.room sign j).domain → ChartLogRegion tst.path j z) ∧
      (∃ (hs' : (V.path (i + q₀)).start ≤
            (V.path (i + q₀)).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path (i + q₀)).anchor - (X.plan R).working.backstep <
            (V.path (i + q₀)).anchor),
        tst.path = FreePath.withStart (V.path (i + q₀))
          ((V.path (i + q₀)).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E tst.path tst.ordinary.value,
        Cx.region = Sup.region (i + q₀) ∧
        ∀ sign j, tst.geometry.determination sign j =
          chartDetermination E tst.path tst.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    have hL' := hlate i
    have hmx1 := le_max_left (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
    have hmx2 := le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
    have hmx3 := le_max_left Serr (Real.log 4)
    have hmx4 := le_max_right Serr (Real.log 4)
    have hC0 := UC.constant_positive
    refine exists_probeTest_geometry X R T σ₀ hA' X₀ hX₀_glob P hP Sup hSup V _hVw hVp hVf
      hVd U UC hUC (i + q₀) (hfirst i) ?_ ?_ ?_
    · intro u hu
      exact hSerr u (by linarith)
    · calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    · calc UC.constant < UC.constant + 1 := by linarith
        _ = Real.exp (Real.log (UC.constant + 1)) := (Real.exp_log (by linarith)).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  choose tst htst using hmem
  have hgeom : ∀ i, ProbeGeometrySpec X R T σ₀ X₀ UC (i + q₀) (tst i) :=
    fun i => (htst i).1
  have hlog : ∀ i, ∀ sign j z, z ∈ ((tst i).geometry.room sign j).domain →
      ChartLogRegion (tst i).path j z := fun i => (htst i).2.1
  have hws : ∀ i,
      ∃ (hs' : (V.path (i + q₀)).start ≤
          (V.path (i + q₀)).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path (i + q₀)).anchor - (X.plan R).working.backstep <
          (V.path (i + q₀)).anchor),
        (tst i).path = FreePath.withStart (V.path (i + q₀))
          ((V.path (i + q₀)).anchor - (X.plan R).working.backstep) hs' hsa' :=
    fun i => (htst i).2.2.1
  have hcx : ∀ i, ∃ Cx : ChartPathContext E (tst i).path (tst i).ordinary.value,
      Cx.region = Sup.region (i + q₀) ∧
      ∀ sign j, (tst i).geometry.determination sign j =
        chartDetermination E (tst i).path (tst i).ordinary.value Cx.region Cx.region_open
          Cx.analytic := fun i => (htst i).2.2.2
  obtain ⟨hρ0, hρ1, _⟩ := probeRate_compact (X.plan R).working
  obtain ⟨Kb, hKb_pos, hKb_room⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  obtain ⟨μ, Mj, hMj, hjets⟩ := probeJet_bounds hρ0 hρ1 Kb
  have hjet : ∀ i j r, r ≤ (X.plan R).working.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (tst i).ordinary.domain →
      ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤ Mj ∧
      (0 < r → ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤
        μ.value u) := by
    intro i j r _hr u hu
    rw [(hgeom i).ord_domain] at hu
    have hu_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < u := by
      have := hu.1; simp only [Complex.ofReal_re] at this; linarith
    have hanch : (V.path (i + q₀)).anchor = (X₀.path (i + q₀)).anchor :=
      V.same_anchor (i + q₀)
    rw [hanch] at hu_re
    set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
    set τ := probeCenter X₀ (i + q₀)
    have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
    have hδ_tau : δ ≤ probeRate (X.plan R).working / (1 + |τ|) :=
      probeMemberRate_le_tau (X.plan R).working X₀ (i + q₀)
    have hδB : δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) ≤
        probeRate (X.plan R).working :=
      probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
    have hexp_arg : -δ * (u - τ) ≤ 1 := by
      have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) < u - τ := by
        dsimp [τ, probeCenter]
        linarith
      have hmul : -δ * (u - τ) ≤ δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
        nlinarith [hδpos.le]
      exact hmul.trans (hδB.trans hρ1)
    rw [(hgeom i).ord_real_ref]
    have hbd := hKb_room _ (T.ordinary_range (σ₀ (i + q₀))) j
    exact hjets (b j) (T.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j) τ δ
      hδpos hδ_tau hbd.2 hbd.1 r u hexp_arg
  obtain ⟨VT, hVTw, hVTp, hVTf, hVTd⟩ := Sup.variations (X.plan R).working.taylorOrder
  have hVTV : ∀ q, VT.path q = V.path q := fun q => by rw [hVTp, hVp]
  have hVTw' : VT.width = V.width := by rw [hVTw, _hVw]
  have hbgdom : ∀ i sign j l, ((tst i).geometry.room sign j).domain ⊆
      (VT.background (i + q₀) sign j l).domain := by
    intro i sign j l z hz
    have h2 := VT.background_domain (i + q₀)
      ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
      sign j l
    rw [hVTV, hVTw'] at h2
    exact h2 ((hgeom i).room_broad sign j hz)
  have hbgval : ∀ i sign j l, Set.EqOn (VT.background (i + q₀) sign j l).value
      (fun z => ((tst i).geometry.determination sign j).background z l)
      ((tst i).geometry.room sign j).domain := by
    intro i sign j l z hz
    have hr : z ∈ angularRange (VT.path (i + q₀)) j VT.width
        ((VT.path (i + q₀)).anchor - seedBackstep (X.plan R).working) := by
      rw [hVTV, hVTw']; exact (hgeom i).room_broad sign j hz
    have h3 : (VT.background (i + q₀) sign j l).value z =
        (VT.determination (i + q₀) sign j).background z l :=
      VT.current_background _
        ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
        sign j l hr
    show (VT.background (i + q₀) sign j l).value z =
      ((tst i).geometry.determination sign j).background z l
    rw [h3, (hgeom i).det_background sign j z hz l, hVTd]
    rfl
  have hbgref : ∀ i sign j l u, (VT.background (i + q₀) sign j l).reference u =
      ((tst i).path.referenceBackground u l : ℂ) := by
    intro i sign j l u
    rw [VT.real_background, hVTV, (hgeom i).path_referenceBackground]
  have hret : ∀ W' : Set (Space n), IsOpen W' → b ∈ W' → ∀ i, ∃ start : ℝ, ∀ u, start ≤ u →
      (tst i).ordinary.real_reference u ∈ W' := by
    intro W' hW' hb i
    set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
    set τ := probeCenter X₀ (i + q₀)
    have hδ0 : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
    have hlim : Tendsto (fun u => (tst i).ordinary.real_reference u) atTop (𝓝 b) := by
      rw [(hgeom i).ord_real_ref]
      refine tendsto_pi_nhds.2 fun j => ?_
      have h2 := tendsto_probeExp_real hδ0 τ
      have h3 := (tendsto_const_nhds (x := b j)).add
        ((tendsto_const_nhds (x := T.point (σ₀ (i + q₀))
          (Fin.castAdd k j) - b j)).mul h2)
      simpa using h3
    obtain ⟨S, hS⟩ := eventually_atTop.1 (hlim.eventually (hW'.mem_nhds hb))
    exact ⟨S, hS⟩
  have hexp_arg (i : ℕ) (z : ℂ) (hz : z ∈ (tst i).ordinary.domain) :
      -probeMemberRate (X.plan R).working X₀ (i + q₀) * (z.re - probeCenter X₀ (i + q₀)) ≤ 1 := by
    rw [(hgeom i).ord_domain] at hz
    have hu_re : (X₀.path (i + q₀)).anchor -
        seedBackstep (X.plan R).working / 2 - 1 < z.re := by
      rw [← V.same_anchor (i + q₀)]; have := hz.1; linarith
    have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) <
        z.re - probeCenter X₀ (i + q₀) := by dsimp [probeCenter]; linarith
    have hδ0 := (probeMemberRate_pos (X.plan R).working X₀ (i + q₀)).le
    have hmul : -probeMemberRate (X.plan R).working X₀ (i + q₀) *
        (z.re - probeCenter X₀ (i + q₀)) ≤
        probeMemberRate (X.plan R).working X₀ (i + q₀) *
          (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by nlinarith
    exact hmul.trans
      ((probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)).trans hρ1)
  let Tf : ControlledPacketTests F b (X.plan R).working ℕ :=
    { test := tst
      ordinary_forward_strip := fun i z hz _ hw => by
        rw [(hgeom i).geom_commonStart] at hz
        rw [(hgeom i).ord_halfWidth] at hw
        rw [(hgeom i).ord_domain]
        exact ⟨by linarith, hw⟩
      ordinary_room_width := fun i sign j z hz => by
        have hz' := ((tst i).room_ordinary_range hz).1
        rw [(hgeom i).ord_domain] at hz'
        rw [(hgeom i).ord_halfWidth]
        exact hz'.2
      startFloor := seedBackstep (X.plan R).working / 2
      start_floor := fun i sign j _ => by
        rw [(tst i).geometry.common_start sign j, (hgeom i).geom_commonStart, (hgeom i).path_anchor]
        unfold seedBackstep; linarith [(X.plan R).working.backstep_positive]
      anchorFloor := -L
      anchor_floor := fun i => by
        rw [neg_neg, (hgeom i).path_anchor]
        exact hlate i
      polylogBound := UC.polylogPower
      polylog_bound := fun i => (hgeom i).geom_polylog
      bufferBound := max UC.bufferPower 6
      buffer_bound := fun i => (hgeom i).geom_buffer
      free_rules := fun i => (hgeom i).follows_free
      cap_control := FamilyCapControl.of_variation hA' V tst (fun i => i + q₀)
        (fun i => (hgeom i).path_freeLog) (fun i => (hgeom i).path_anchor) (by
          change (X.plan R).working.backstep ≤ 2 * ((X.plan R).working.backstep + 3)
          linarith only [(X.plan R).working.backstep_nonnegative])
      commonBound := max (max Mj UC.constant) VT.constant
      commonBound_positive := lt_of_lt_of_le hMj (le_trans (le_max_left _ _) (le_max_left _ _))
      smallJets := fun _ => μ
      threshold := Th
      logarithm_comparisons := hTl
      speed_comparisons := hTs
      gap_comparisons := hTg
      speed_gap_comparisons := hTsg
      comparisons_diverge := fun i e he => by
        rw [rateExpression_eval_eq_of_referenceLog (hgeom i).path_referenceLog (hgeom i).path_anchor]
        exact standardKind_diverges (U.estimate (i + q₀) (UC.first_after.trans (hfirst i)))
          (hThk e he)
      ordinary_jet_bound := fun i j r hr u hu _ =>
        ((hjet i j r hr u hu).1).trans (le_trans (le_max_left _ _) (le_max_left _ _))
      positive_jet_small := fun _ i j r hr0 hr u hu _ _ => (hjet i j r hr u hu).2 hr0
      backgroundControl := fun i sign j l => VT.background (i + q₀) sign j l
      background_domain := fun i sign j l _ hz => hbgdom i sign j l hz.1
      background_value := hbgval
      background_reference := hbgref
      background_bound := fun _ _ _ _ =>
        (VT.background_bound _ _ _ _).trans (le_max_right _ _)
      geometry_bound := fun i =>
        (hgeom i).geom_constant.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      geometry_error := UC.error
      geometry_error_bound := fun i u _ => (hgeom i).geom_error u
      individual_return := hret
      ordinary_room_growth := OrdinaryRoomGrowth.of_exp_ordinary tst Th (max UC.bufferPower 6)
        (fun i => (hgeom i).geom_buffer) (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
        (fun i => probeCenter X₀ (i + q₀))
        (fun i j => T.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
        (probeRate (X.plan R).working) Kb 1
        (fun i => (probeMemberRate_pos (X.plan R).working X₀ (i + q₀)).le)
        (fun i => probeMemberRate_le (X.plan R).working X₀ (i + q₀))
        (fun i j => (hKb_room _ (T.ordinary_range (σ₀ (i + q₀))) j).1)
        hexp_arg
        (fun i z => congrFun (hgeom i).ord_value z)
      ordinary_room_drift := OrdinaryRoomDrift.of_exp_ordinary tst
        (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
        (fun i => probeCenter X₀ (i + q₀))
        (fun i j => T.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
        (probeRate (X.plan R).working) Kb 1
        (fun i => (probeMemberRate_pos (X.plan R).working X₀ (i + q₀)).le)
        (fun i => probeMemberRate_le (X.plan R).working X₀ (i + q₀))
        (fun i j => (hKb_room _ (T.ordinary_range (σ₀ (i + q₀))) j).1)
        hexp_arg
        (fun i z => congrFun (hgeom i).ord_value z)
        (fun i => (hgeom i).ord_real_ref)
      ordinary_derivative_taylor :=
        OrdinaryDerivativeTaylor.of_exponential tst
          (fun i => ⟨fun z hz _ hw => by
              rw [(hgeom i).geom_commonStart] at hz
              rw [(hgeom i).ord_halfWidth] at hw
              rw [(hgeom i).ord_domain]
              exact ⟨by linarith, hw⟩,
            fun sign j z hz => by
              have inOrdinary := ((tst i).room_ordinary_range hz).1
              rw [(hgeom i).ord_domain] at inOrdinary
              rw [(hgeom i).ord_halfWidth]
              exact inOrdinary.2⟩)
          (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
          (fun i => probeCenter X₀ (i + q₀))
          (fun i j => T.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
          (probeRate (X.plan R).working) Kb 1 hKb_pos
          (fun i => ⟨(probeMemberRate_pos (X.plan R).working X₀ (i + q₀)).le,
            probeMemberRate_le (X.plan R).working X₀ (i + q₀)⟩)
          (fun i j => (hKb_room _ (T.ordinary_range (σ₀ (i + q₀))) j).1)
          hexp_arg (fun i z j => congrFun (congrFun (hgeom i).ord_value z) j) _ }
  have hUFT : Tf.UniformForwardThresholds := by
    intro H hH bk hbk
    have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
      intro e he
      obtain ⟨t', ht', heq⟩ := hH e he
      rw [heq]
      exact hThk t' ht'
    obtain ⟨q₃, hq₃⟩ := probe_tail_ready V hA' hJ H hHk
    refine ⟨q₃, fun i hi u hu e he => ?_⟩
    change (tst i).workingAnchor - bk ≤ u at hu
    change e.2 ≤ e.1.eval (tst i).path u
    rw [rateExpression_eval_eq_of_referenceLog (hgeom i).path_referenceLog (hgeom i).path_anchor]
    rw [(hgeom i).workingAnchor_eq] at hu
    exact hq₃ (i + q₀) (by omega) u (by
      change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
      linarith) e he
  refine ⟨q₀, Tf, le_max_left _ _, hThk, hUFT, fun i => ⟨hgeom i, hlog i, hws i, hcx i⟩⟩

end Hilbert16.RawPackets.FrameDispersal
