import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.DerivFixedSourceData
import Hilbert16.OwningSymbols.Pending.JoinCostThreshold
/-! # Numerical loss events on fixed derivative sources -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C core : PacketCore Tag F n b} {R O : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b O ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Join costs are nonnegative at every point of a band room. -/
private theorem joinCost_nonneg_on_room {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (j l : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) : 0 ≤ T.path.joinCost l z.re := by
  have hstart : (T.geometry.room sign j).start < z.re := hz.1
  have hlog := T.geometry.reference_positive sign j l z.re hstart
  have hrate := (T.geometry.real_rate_bounds sign j l z.re hstart).1
  have hrate_pos : 0 < T.path.rate l z.re :=
    lt_of_lt_of_le (div_pos (lt_trans zero_lt_one hlog) T.geometry.constant_positive) hrate
  exact (div_pos (Real.exp_pos _) hrate_pos).le

/-- The baseline of a selected join is that node's join cost. -/
private theorem baseline_of_join {Q : PacketCore Tag F n b} {j j' : Fin m}
    {Rq : PacketRequest m n k b} {P : PacketTest F n b Rq} {mech : SourceMechanism Q j}
    (sign : Bool) (h : mech.joinIndex = some j') (z : ℂ) :
    SourceMechanism.baseline sign P mech z = P.path.joinCost j' z.re := by
  cases mech with
  | cutoff _ _ _ _ _ _ _ =>
      simp only [SourceMechanism.joinIndex] at h
      contradiction
  | join node earlier =>
      simp only [SourceMechanism.joinIndex, Option.some.injEq] at h
      subst h
      rfl

/-- A selected join compares its cost with its own join-cost baseline. -/
private theorem cost_comparison_join {Q : PacketCore Tag F n b}
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq} {Ev : PacketEvaluation Q T}
    {sign : Bool} {j : Fin m} {H : RateThreshold m} (src : PacketSource Ev sign j H)
    {j' : Fin m} (h : src.mechanism.joinIndex = some j') {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hH : H.Ready T.path z.re)
    (hv : src.value z ≠ 0) : src.costLower * T.path.joinCost j' z.re ≤ src.cost z := by
  have hcmp := src.cost_comparison z hz hH hv
  rw [baseline_of_join sign h z] at hcmp
  exact hcmp

/-- A precision multiple of a large join cost makes the source cost large. -/
private theorem join_cost_large {precision epsilon cost costLower joinCost : ℝ}
    (hprec : 0 < precision) (hε : 0 < epsilon) (hlow : precision ≤ costLower)
    (hcmp : costLower * joinCost ≤ cost) (hJ : 1 / (epsilon * precision) ≤ joinCost) :
    1 ≤ epsilon * cost := by
  have hden_pos : 0 < epsilon * precision := mul_pos hε hprec
  have hJnn : 0 ≤ joinCost := (div_pos one_pos hden_pos).le.trans hJ
  have hprecCost : precision * (1 / (epsilon * precision)) ≤ cost :=
    calc
      precision * (1 / (epsilon * precision)) ≤ precision * joinCost :=
        mul_le_mul_of_nonneg_left hJ hprec.le
      _ ≤ costLower * joinCost := mul_le_mul_of_nonneg_right hlow hJnn
      _ ≤ cost := hcmp
  have hunit : epsilon * (precision * (1 / (epsilon * precision))) = 1 := by
    calc
      epsilon * (precision * (1 / (epsilon * precision)))
          = epsilon * precision * (1 / (epsilon * precision)) := by rw [← mul_assoc]
      _ = epsilon * precision / (epsilon * precision) := by rw [mul_one_div]
      _ = 1 := div_self hden_pos.ne'
  have hmul : epsilon * (precision * (1 / (epsilon * precision))) ≤ epsilon * cost :=
    mul_le_mul_of_nonneg_left hprecCost hε.le
  rwa [hunit] at hmul

/-- Copy a numerical bound from level `eta` and constant `c` to a larger level and constant. -/
private theorem loss_shift_le {eta epsilon cost c K : ℝ} (heta : eta ≤ epsilon)
    (hcost : 0 ≤ cost) (hc : c ≤ K) : eta * cost + c ≤ epsilon * cost + K := by
  have hmul : eta * cost ≤ epsilon * cost := mul_le_mul_of_nonneg_right heta hcost
  linarith

/-- The scaled loss `kappa * eta` and the shifted constant stay under the output budget. -/
private theorem loss_kappa_le {kappa eta cost c offset epsilon K : ℝ}
    (hscale : kappa * eta ≤ epsilon) (hcost : 0 ≤ cost) (hoff : kappa * c + offset ≤ K) :
    (kappa * eta) * cost + (kappa * c + offset) ≤ epsilon * cost + K := by
  have hmul : (kappa * eta) * cost ≤ epsilon * cost :=
    mul_le_mul_of_nonneg_right hscale hcost
  linarith

/-- A common head is unchanged when the numerical tail increases. -/
private theorem loss_head_le {head eta epsilon cost c K : ℝ} (heta : eta ≤ epsilon)
    (hcost : 0 ≤ cost) (hc : c ≤ K) :
    head + eta * cost + c ≤ head + epsilon * cost + K := by
  have hmul : eta * cost ≤ epsilon * cost := mul_le_mul_of_nonneg_right heta hcost
  linarith

/-- Transfer a numerical loss event to the same fixed derivative sources.
The fixed witness, coefficients and jet identities precede every loss level.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–429,455–489.

For epsilon > 0 use eta = epsilon / (kappa + 1). Combine the base event
at eta with joinCostThreshold_exists at 1/(epsilon*W.uniform.sourcePrecision)
and the fixed output baseline. Choose one nonnegative input constant c;
the output constant dominates c and kappa*c+offset. At cutoff sources use
W.sources or W.source_rules, their exact cost equality, hraw and the jet
identities. At joins use cost_comparison and source_cost_lower for cost
largeness, W.joins only for activity, W.normalization_jet and joinWeight_eq
for current/later normalizations, and hjoin for factors. Never infer join
cost equality from activity or the precision reserve. -/
theorem derivFixedSourceLossEvent_of_transport
    (hRO : R.Refines O) (B : DifferentiatedPacketBounds A E)
    (hcut : core.Cutoff = C.Cutoff)
    (Eout : ∀ i, PacketEvaluation core
      ((A.weaken (PacketRequest.overlay_refines_right hRO) rfl).test i))
    (W : DerivFixedSourceOutput hRO A E B core hcut Eout)
    (kappa offset : ℝ) (hkappa : 1 ≤ kappa) (hoffset : 0 ≤ offset)
    (hbackgroundRawDomain : ∀ i l sign α,
      (Eout i).backgroundRawDomain l sign α = (E i).backgroundRawDomain l sign α)
    (hbackgroundRaw : ∀ i l sign α word z,
      ((Eout i).backgroundRaw l sign α).jet word z =
        ((E i).backgroundRaw l sign α).jet word z)
    (hbackground : ∀ i sign (j l : Fin m) word z,
      ((Eout i).background sign j l).jet word z =
        ((E i).background sign j l).jet word z)
    (hcutoff : ∀ i c word z,
      ((Eout i).cutoff c).jet word z = ((E i).cutoff (cast hcut c)).jet word z)
    (hraw : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
      ∀ i sign (j : Fin m) z cost,
        z ∈ ((A.test i).geometry.room sign j).domain →
        B.LossControlledAt eta c i sign j z cost →
        ∀ sign' α, (A.test i).MainLossDemandAt R sign' α z →
        ∀ word ∈ (R.overlay O).derivatives,
        z ∈ (Eout i).lossDomain sign' α →
          logPlusNorm (((Eout i).raw sign' α).jet word z) ≤
            kappa * (eta * cost + c) + offset)
    (hjoin : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i (j : Fin m) z,
      JoinFactorsBoundedAt A E i j z ((eta * (A.test i).path.joinCost j z.re) + c) →
      JoinFactorsBoundedAt
        (A.weaken (PacketRequest.overlay_refines_right hRO) rfl) Eout i j z
        ((kappa * eta) * (A.test i).path.joinCost j z.re + (kappa * c + offset))) :
    FixedSourceLossEvent
      (A.weaken (PacketRequest.overlay_refines_right hRO) rfl) Eout W.uniform W.fixed := by
  intro epsilon hε
  have hden : 0 < kappa + 1 := by linarith
  let eta := epsilon / (kappa + 1)
  have heta_pos : 0 < eta := div_pos hε hden
  have heta_nn : 0 ≤ eta := heta_pos.le
  have heta_le : eta ≤ epsilon := by
    dsimp [eta]; rw [div_le_iff₀ hden]; nlinarith [hkappa, hε]
  have hscale : kappa * eta ≤ epsilon := by
    dsimp [eta]
    calc
      kappa * (epsilon / (kappa + 1)) = kappa * epsilon / (kappa + 1) := by ring
      _ ≤ epsilon := by rw [div_le_iff₀ hden]; nlinarith [hkappa, hε]
  obtain ⟨Kb, Hb, hHb_expr, hbase⟩ := B.sourceLossEvent eta heta_pos
  let c := max 0 Kb
  have hc : 0 ≤ c := le_max_left 0 Kb
  have hKb : Kb ≤ c := le_max_right 0 Kb
  have href := PacketRequest.overlay_refines_right hRO
  have orig (i : ι) := (A.test i).ownerRegion_weaken_subset href
  let Aout := A.weaken href rfl
  obtain ⟨Hj, hHj_expr, hJcost⟩ :=
    joinCostThreshold_exists Aout (1 / (epsilon * W.uniform.sourcePrecision))
  let K₀ := max c (kappa * c + offset)
  have hK₀c : c ≤ K₀ := le_max_left _ _
  have hK₀aff : kappa * c + offset ≤ K₀ := le_max_right _ _
  let H₀ : RateThreshold m :=
    ⟨Hb.comparisons ++ Hj.comparisons ++ W.uniform.threshold.comparisons⟩
  refine ⟨K₀, H₀, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hHb_expr e he
      · exact hHj_expr e he
    · exact W.uniform.threshold_expressions e he
  · intro K Hcut hK hmem
    have hbg {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
        (h : RequestedBackgroundLabel (R.overlay O) sign j α l) :
        RequestedBackgroundLabel O sign j α l := by
      rcases h with ⟨u, hu, hsign, hnode, hlabel⟩
      exact ⟨u, hRO.2.2.2.1 u hu, hsign, hnode, hlabel⟩
    have hHb_in : ∀ e ∈ Hb.comparisons, e ∈ Hcut.comparisons :=
      fun e he => hmem e (List.mem_append_left _ (List.mem_append_left _ he))
    have hHj_in : ∀ e ∈ Hj.comparisons, e ∈ Hcut.comparisons :=
      fun e he => hmem e (List.mem_append_left _ (List.mem_append_right _ he))
    have hBase_in : ∀ e ∈ W.uniform.threshold.comparisons, e ∈ Hcut.comparisons :=
      fun e he => hmem e (List.mem_append_right _ he)
    have hB_in : ∀ e ∈ B.threshold.comparisons, e ∈ Hcut.comparisons :=
      fun e he => hBase_in e (W.threshold_mem e he)
    have hNum : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData
        eta c Hcut :=
      (hbase c Hcut hKb hHb_in).2 hB_in
    have hKc : c ≤ K := hK₀c.trans hK
    have hKaff : kappa * c + offset ≤ K := hK₀aff.trans hK
    refine ⟨hc.trans hKc, fun _hU => ?_⟩
    exact
      { cost_large := by
          intro s z hz hReady
          have hpos : 0 ≤ s.term.cost z :=
            (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
          match hidx : s.term.mechanism.joinIndex with
          | none =>
            obtain ⟨sB, hsB, hmemB, _hsg, _hbd, hsub, hce⟩ := W.sources s hidx
            have hzB : z ∈ sB.active := hsub hz
            have hReadyB : Hcut.Ready (A.test sB.member).path z.re := by
              rw [hmemB]; exact hReady
            have h1 := hNum.cost_large sB z hzB hReadyB
            rw [← hce z hz] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right heta_le hpos)
          | some j =>
            have hcmp := cost_comparison_join s.term hidx (PacketSourceIndex.mem_room_of_mem_active hz)
              (PacketSourceIndex.ready_of_mem_active hz) hz.2
            have hlow : W.uniform.sourcePrecision ≤ s.term.costLower :=
              W.uniform.source_cost_lower s.member s.sign s.band s.atom s.requested s.word
                s.word_requested s.direction s.index
            have hReadyJ : Hj.Ready (Aout.test s.member).path z.re :=
              fun e he => hReady e (hHj_in e he)
            have hJ := hJcost s.member s.sign s.band j z (PacketSourceIndex.mem_room_of_mem_active hz) hReadyJ
            exact join_cost_large W.uniform.sourcePrecision_positive hε hlow hcmp hJ
        cutoff_raw_loss := by
          intro s hs sign α word hw z hz hReady hα hdom
          obtain ⟨sB, hsB, hmemB, hsg, hbd, hsub, hce⟩ := W.sources s hs
          have hzB : z ∈ sB.active := hsub hz
          have hpos : 0 ≤ s.term.cost z :=
            (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
          have hReadyB : Hcut.Ready (A.test sB.member).path z.re := by
            rw [hmemB]; exact hReady
          have hLC := B.lossControlledAt_of_source hNum sB hsB hzB hReadyB
          rw [← hce z hz] at hLC
          rw [hmemB, hsg, hbd] at hLC
          have hrawB := hraw eta c heta_nn hc s.member s.sign s.band z (s.term.cost z)
            ((A.test s.member).weaken_domain_subset href
              (PacketSourceIndex.mem_room_of_mem_active hz)) hLC sign α
            (PacketTest.mainLossDemandAt_mono (orig s.member) hα) word hw hdom
          have hform : kappa * (eta * s.term.cost z + c) + offset =
              (kappa * eta) * s.term.cost z + (kappa * c + offset) := by ring
          rw [hform] at hrawB
          exact hrawB.trans (loss_kappa_le hscale hpos hKaff)
        cutoff_background_raw_loss := by
          intro s hs sign j α l hreq word hw z hz hReady used hdom
          obtain ⟨sB, hsB, hmemB, _hsg, _hbd, hsub, hce⟩ := W.sources s hs
          have hzB : z ∈ sB.active := hsub hz
          have hpos : 0 ≤ s.term.cost z :=
            (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
          have hReadyB : Hcut.Ready (A.test sB.member).path z.re := by
            rw [hmemB]; exact hReady
          have hdomB : z ∈ (E sB.member).backgroundRawDomain l sign ⟨j.castSucc, α⟩ := by
            rw [hmemB]
            rw [← hbackgroundRawDomain s.member l sign ⟨j.castSucc, α⟩]
            exact hdom
          have usedB : (A.test sB.member).BackgroundDemandAt O l sign ⟨j.castSucc, α⟩ z := by
            rw [hmemB]
            obtain ⟨v, hv, rest⟩ := PacketTest.backgroundDemandAt_mono (orig s.member) used
            exact ⟨v, hRO.2.2.2.1 v hv, rest⟩
          have hB0 := hNum.cutoff_background_raw_loss sB hsB sign j α l (hbg hreq) word
            (hRO.2.2.1 hw) z hzB hReadyB usedB hdomB
          rw [← hce z hz] at hB0
          rw [hmemB] at hB0
          rw [hbackgroundRaw s.member l sign ⟨j.castSucc, α⟩ word z]
          exact hB0.trans (loss_shift_le heta_le hpos hKc)
        cutoff_background_loss := by
          intro s hs l word hw z hz hReady
          obtain ⟨sB, hsB, hmemB, hsg, hbd, hsub, hce⟩ := W.sources s hs
          have hzB : z ∈ sB.active := hsub hz
          have hpos : 0 ≤ s.term.cost z :=
            (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
          have hReadyB : Hcut.Ready (A.test sB.member).path z.re := by
            rw [hmemB]; exact hReady
          have hB0 := hNum.cutoff_background_loss sB hsB l word (hRO.2.2.1 hw) z hzB hReadyB
          rw [← hce z hz] at hB0
          rw [hmemB, hsg, hbd] at hB0
          rw [hbackground s.member s.sign s.band l word z]
          exact hB0.trans (loss_shift_le heta_le hpos hKc)
        cutoff_rule_loss := by
          intro s rule node earlier dependent child cosine later hmec word hw z hz hReady
          obtain ⟨sB, hex, hmemB, _hsg, _hbd, hsub, hce⟩ :=
            W.source_rules s rule ⟨node, earlier, dependent, child, cosine, later, hmec⟩
          obtain ⟨r', hr', hd', hl', cos', hlater', hmecB⟩ := hex
          have hzB : z ∈ sB.active := hsub hz
          have hpos : 0 ≤ s.term.cost z :=
            (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
          have hReadyB : Hcut.Ready (A.test sB.member).path z.re := by
            rw [hmemB]; exact hReady
          have hB0 := hNum.cutoff_rule_loss sB (cast hcut rule) r' hr' hd' hl' cos' hlater'
            hmecB word (hRO.2.2.1 hw) z hzB hReadyB
          rw [← hce z hz] at hB0
          rw [hmemB] at hB0
          rw [hcutoff s.member rule word z]
          exact hB0.trans (loss_shift_le heta_le hpos hKc)
        cutoff_normalization_loss := by
          intro s hs r hr hb word hw z hz hReady
          obtain ⟨sB, hsB, hmemB, hsg, hbd, hsub, hce⟩ := W.sources s hs
          have hzB : z ∈ sB.active := hsub hz
          have hpos : 0 ≤ s.term.cost z :=
            (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
          have hReadyB : Hcut.Ready (A.test sB.member).path z.re := by
            rw [hmemB]; exact hReady
          have hB0 := hNum.cutoff_normalization_loss sB hsB r hr (hb.trans hbd.symm) word
            (hRO.2.2.1 hw) z hzB hReadyB
          rw [← hce z hz] at hB0
          rw [hmemB, hsg] at hB0
          rw [← W.normalization_jet s.member s.sign r hr word z] at hB0
          exact hB0.trans (loss_shift_le heta_le hpos hKc)
        cutoff_scale_loss := by
          intro s hs sign j l hjl z hz hReady hroom
          obtain ⟨sB, hsB, hmemB, _hsg, _hbd, hsub, hce⟩ := W.sources s hs
          have hzB : z ∈ sB.active := hsub hz
          have hpos : 0 ≤ s.term.cost z :=
            (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
          have hReadyB : Hcut.Ready (A.test sB.member).path z.re := by
            rw [hmemB]; exact hReady
          have hroomB : z ∈ ((A.test sB.member).geometry.room sign j).domain := by
            rw [hmemB]; exact ((A.test s.member).weaken_domain_subset (PacketRequest.overlay_refines_right hRO) hroom)
          have hB0 := hNum.cutoff_scale_loss sB hsB sign j l hjl z hzB hReadyB hroomB
          rw [← hce z hz] at hB0
          rw [hmemB] at hB0
          exact hB0.trans (loss_shift_le heta_le hpos hKc)
        join_normalization_loss := by
          intro s j hj r hr hb word hw z hz hReady hcollar
          obtain ⟨sB, hjB, hmemB, hsg, _hbd, hsub, _hres⟩ := W.joins s j hj
          have hzB : z ∈ sB.active := hsub hz
          have hReadyB : Hcut.Ready (A.test sB.member).path z.re := by
            rw [hmemB]; exact hReady
          have hcollarB : z ∈ ((A.test sB.member).geometry.room sB.sign j).collar := by
            rw [hmemB, hsg]; exact (A.test s.member).weaken_collar_subset (PacketRequest.overlay_refines_right hRO) hcollar
          have hB0 := hNum.join_normalization_loss sB j hjB r hr hb word (hRO.2.2.1 hw) z hzB
            hReadyB hcollarB
          rw [hmemB, hsg] at hB0
          have hweight : B.fixedSourceLossData.joinWeight = W.fixed.joinWeight := by
            simpa [SourceControlledPacketBounds.joinWeight] using W.joinWeight_eq.symm
          rw [hweight] at hB0
          rw [← W.normalization_jet s.member s.sign r hr word z] at hB0
          have hJnn : 0 ≤ (A.test s.member).path.joinCost j z.re :=
            joinCost_nonneg_on_room (A.test s.member) s.sign j j ((A.test s.member).weaken_domain_subset (PacketRequest.overlay_refines_right hRO) hcollar.1)
          exact hB0.trans (loss_head_le heta_le hJnn hKc)
        later_join_normalization_loss := by
          intro s j hj r hr hlt word hw z hz hReady hdom
          obtain ⟨sB, hjB, hmemB, hsg, _hbd, hsub, _hres⟩ := W.joins s j hj
          have hzB : z ∈ sB.active := hsub hz
          have hReadyB : Hcut.Ready (A.test sB.member).path z.re := by
            rw [hmemB]; exact hReady
          have hdomB : z ∈ ((A.test sB.member).geometry.room sB.sign r.band).domain := by
            rw [hmemB, hsg]; exact ((A.test s.member).weaken_domain_subset (PacketRequest.overlay_refines_right hRO) hdom)
          have hB0 := hNum.later_join_normalization_loss sB j hjB r hr hlt word
            (hRO.2.2.1 hw) z hzB hReadyB hdomB
          rw [hmemB, hsg] at hB0
          rw [← W.normalization_jet s.member s.sign r hr word z] at hB0
          have hJnn : 0 ≤ (A.test s.member).path.joinCost j z.re :=
            joinCost_nonneg_on_room (A.test s.member) s.sign r.band j ((A.test s.member).weaken_domain_subset (PacketRequest.overlay_refines_right hRO) hdom)
          exact hB0.trans (loss_shift_le heta_le hJnn hKc)
        join_factor_loss := by
          intro s j hj z hz hReady
          obtain ⟨sB, hjB, hmemB, _hsg, _hbd, hsub, _hres⟩ := W.joins s j hj
          have hzB : z ∈ sB.active := hsub hz
          have hReadyB : Hcut.Ready (A.test sB.member).path z.re := by
            rw [hmemB]; exact hReady
          have hJB := hNum.join_factor_loss sB j hjB z hzB hReadyB
          rw [hmemB] at hJB
          have hJout := hjoin eta c heta_nn hc s.member j z hJB
          have hJnn : 0 ≤ (A.test s.member).path.joinCost j z.re :=
            joinCost_nonneg_on_room (A.test s.member) s.sign s.band j
              ((A.test s.member).weaken_domain_subset href
                (PacketSourceIndex.mem_room_of_mem_active hz))
          exact JoinFactorsBoundedAt.mono hJout (loss_kappa_le hscale hJnn hKaff) }

end Hilbert16.IndependentDerivatives
