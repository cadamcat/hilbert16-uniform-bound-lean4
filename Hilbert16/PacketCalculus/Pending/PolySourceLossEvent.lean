import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolySources
/-! # A common numerical loss event for fixed polynomial sources -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Assemble the common numerical loss event on the original polynomial
source witness and fixed normalization and join data.
Source: 03-separation.tex:187–204; 04-calculus.tex:305–310,407–452.

Fix `U := polyUniformBoundsOfBase ... H` and `D := polyFixedSourceLossDataOfBase
... H`. For epsilon > 0 take eta := epsilon / (H.lossFactor + 1), so both
eta <= epsilon and H.lossFactor * eta <= epsilon. Combine the base event at
eta with H.rawSource_losses epsilon on one threshold containing both event
cuts and the original base/raw baselines. Evaluate the base event at a fixed
nonnegative c above its constant threshold; take the output constant above c,
H.lossFactor * c + H.lossOffset and the raw event's constant threshold.
For raw atoms use PolyTermLosses.strengthen. For background atoms use
polyOutTermLosses_ofBase, H.raw_loss.at_source and H.raw_join_loss.join_loss,
then scalar monotonicity (positive source/join costs). Project every term's
ten numerical fields, including all-source cost_large, the actual cutoff
rule, the five cutoff factors/all containing rooms, and current/later joins.
The same U, D, costs, prefactors and reserve precede every epsilon. -/
theorem polyFixedSourceLossEventOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H : PolyRawInput A evalMap p h_src ι A_base E_base B_base) :
    FixedSourceLossEvent
      (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
      (fun i => polyEvalOfBase A evalMap p h_src (E_base i))
      (polyUniformBoundsOfBase A evalMap p h_src ι A_base E_base B_base H)
      (polyFixedSourceLossDataOfBase A evalMap p h_src ι A_base E_base B_base H) := by
  intro epsilon hε
  have hden : (0 : ℝ) < H.lossFactor + 1 := by linarith [H.lossFactor_nonnegative]
  set eta : ℝ := epsilon / (H.lossFactor + 1) with heta_def
  have heta_pos : 0 < eta := by rw [heta_def]; exact div_pos hε hden
  have heta_nn : 0 ≤ eta := heta_pos.le
  have heta_le : eta ≤ epsilon := by
    rw [heta_def, div_le_iff₀ hden]
    nlinarith [H.lossFactor_nonnegative]
  have hfactor_eta : H.lossFactor * eta ≤ epsilon := by
    rw [heta_def]
    calc
      H.lossFactor * (epsilon / (H.lossFactor + 1))
          = H.lossFactor * epsilon / (H.lossFactor + 1) := by ring
      _ ≤ epsilon := by
        rw [div_le_iff₀ hden]
        nlinarith [H.lossFactor_nonnegative]
  rcases B_base.sourceLossEvent eta heta_pos with ⟨Kb, Hb, hHb_expr, hbase_ev⟩
  rcases H.rawSource_losses epsilon hε with ⟨Kr, Hr, hHr_expr, hraw_ev⟩
  set c : ℝ := max (0 : ℝ) Kb
  have hc0 : 0 ≤ c := le_max_left _ _
  have hcKb : Kb ≤ c := le_max_right _ _
  set K₀ : ℝ := max c (max (H.lossFactor * c + H.lossOffset) Kr)
  have hK₀c : c ≤ K₀ := le_max_left _ _
  have hK₀aff : H.lossFactor * c + H.lossOffset ≤ K₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hK₀r : Kr ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  let H₀ : RateThreshold m :=
    ⟨((Hb.comparisons ++ Hr.comparisons) ++ B_base.threshold.comparisons) ++
      H.rawThreshold.comparisons⟩
  refine ⟨K₀, H₀, ?_, ?_⟩
  · intro e he
    simp only [H₀, List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact hHb_expr e he
    · exact hHr_expr e he
    · exact B_base.threshold_expressions e he
    · exact H.rawThreshold_expressions e he
  · intro K Hcut hK hmem
    have hHb_in : ∀ e ∈ Hb.comparisons, e ∈ Hcut.comparisons := by
      intro e he
      exact hmem e (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ he)))
    have hHr_in : ∀ e ∈ Hr.comparisons, e ∈ Hcut.comparisons := by
      intro e he
      exact hmem e (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ he)))
    have hBth_in : ∀ e ∈ B_base.threshold.comparisons, e ∈ Hcut.comparisons := by
      intro e he
      exact hmem e (List.mem_append_left _ (List.mem_append_right _ he))
    have hRaw_in : ∀ e ∈ H.rawThreshold.comparisons, e ∈ Hcut.comparisons := by
      intro e he
      exact hmem e (List.mem_append_right _ he)
    have hbase_num : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
        B_base.fixedSourceLossData eta c Hcut :=
      (hbase_ev c Hcut hcKb hHb_in).2 hBth_in
    have hraw_losses := (hraw_ev K Hcut (hK₀r.trans hK) hHr_in).2 hRaw_in hBth_in
    have hconst : c ≤ K := hK₀c.trans hK
    have haff : H.lossFactor * c + H.lossOffset ≤ K := hK₀aff.trans hK
    have hOfBase (s_b : PacketSourceIndex B_base.toUniformPacketBounds)
        (atom : PacketAtom (polyOrdinaryTerminalCore A p))
        (used : ∀ z, ((A_base.test s_b.member).weaken
          (polyOverlay_refines_right A evalMap p h_src)).SourceDemandAt atom z →
            (A_base.test s_b.member).SourceDemandAt s_b.atom z)
        {Hsrc : RateThreshold m}
        (hready : ∀ u, Hsrc.Ready (A_base.test s_b.member).path u →
          B_base.threshold.Ready (A_base.test s_b.member).path u) :
        PolyTermLosses A evalMap p h_src A_base E_base s_b.member atom
          (polyOutSourceOfBase A evalMap p h_src (E_base s_b.member) hready s_b.term)
          epsilon K B_base.joinWeight H.joinReserve Hcut :=
      polyOutTermLosses_ofBase A evalMap p h_src A_base E_base B_base hbase_num heta_le hconst
        H.joinReserve H.joinReserve_base s_b (polyOverlay_refines_right A evalMap p h_src) atom used
        (by
          intro hn sign' α' word' hw' z hz hreadyCut hl hzD
          refine (H.raw_loss.at_source heta_nn hc0 hbase_num s_b hn sign' α' word' hw' z hz
            hreadyCut hl hzD).trans ?_
          have hcost : 0 ≤ s_b.term.cost z :=
            (s_b.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
          have hmul := mul_le_mul_of_nonneg_right hfactor_eta hcost
          linarith [haff])
        (by
          intro j' hj z hz hreadyCut
          refine JoinFactorsBoundedAt.mono
            (H.raw_join_loss.join_loss eta c heta_nn hc0 s_b.member j' z
              (hbase_num.join_factor_loss s_b j' hj z hz hreadyCut)) ?_
          have hpos : 0 ≤ (A_base.test s_b.member).path.joinCost j' z.re :=
            (joinCost_pos_of_room (A_base.test s_b.member) s_b.sign s_b.band j' hz.1.1.1.1).le
          have hmul := mul_le_mul_of_nonneg_right hfactor_eta hpos
          linarith [haff])
        hready
    have hterm (s : PacketSourceIndex
        (polyUniformBoundsOfBase A evalMap p h_src ι A_base E_base B_base H)) :
        PolyTermLosses A evalMap p h_src A_base E_base s.member s.atom s.term epsilon K
          B_base.joinWeight H.joinReserve Hcut := by
      rcases s with ⟨i, sign, j, a, ha, word, hw, direction, q⟩
      cases a with
      | raw sraw α =>
        exact PolyTermLosses.strengthen A evalMap p h_src A_base E_base
          (fun u hr => polyMergedThreshold_ready_raw B_base H.rawThreshold hr)
          (hraw_losses i sign j sraw α ha word hw direction q)
      | background sb j' l =>
        exact hOfBase
          (⟨i, sign, j, .background sb j' l, polyOutRequested_background A evalMap p ha, word,
            (polyOverlay_refines_right A evalMap p h_src).2.2.1 hw, direction, q⟩ :
            PacketSourceIndex B_base.toUniformPacketBounds)
          (.background sb j' l) (fun _ _ => trivial)
          (fun u hr => polyMergedThreshold_ready_base B_base H.rawThreshold hr)
      | backgroundRaw l sb α =>
        exact hOfBase
          (⟨i, sign, j, .backgroundRaw l sb α,
            polyOutRequested_backgroundRaw A evalMap p h_src ha, word,
            (polyOverlay_refines_right A evalMap p h_src).2.2.1 hw, direction, q⟩ :
            PacketSourceIndex B_base.toUniformPacketBounds)
          (.backgroundRaw l sb α) (by
            intro z use
            obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := use
            exact ⟨v, (polyOverlay_refines_right A evalMap p h_src).2.2.2.1 v hv,
              hs, hb, he, ho, (A_base.test i).ownerRegion_weaken_subset
                (polyOverlay_refines_right A evalMap p h_src) _ _ _ hz⟩)
          (fun u hr => polyMergedThreshold_ready_base B_base H.rawThreshold hr)
      | logarithm _ _ _ => exact (polyOutRequested_not_logarithm A evalMap p ha).elim
      | cutoff _ => exact (polyOutRequested_not_cutoff A evalMap p ha).elim
    have room (i : ι) (sign : Bool) (j : Fin m) :
        (((A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl).test i).geometry.room sign j) =
          (A_base.test i).geometry.room sign j :=
      (A_base.test i).weaken_room_of_backstep (polyOverlay_refines_right A evalMap p h_src) rfl sign j
    refine ⟨hc0.trans hconst, fun _ => ?_⟩
    exact
      { cost_large := fun s z hz hcut =>
          (hterm s).cost_large z hz.1 hcut hz.2
        cutoff_raw_loss := fun s hn sign α word hw z hz hcut demand hzD =>
          (hterm s).raw_loss hn sign α word hw z hz.1 hcut hz.2
            (PacketTest.mainLossDemandAt_mono ((A_base.test s.member).ownerRegion_weaken_subset
              (polyOverlay_refines_right A evalMap p h_src)) demand) hzD
        cutoff_background_raw_loss := fun s hn sign j α l hreq word hw z hz hcut demand hzD =>
          (hterm s).background_raw_loss hn sign j α l hreq word hw z hz.1 hcut hz.2
            (PacketTest.backgroundDemandAt_mono ((A_base.test s.member).ownerRegion_weaken_subset
              (polyOverlay_refines_right A evalMap p h_src)) demand) hzD
        cutoff_background_loss := fun s hn l word hw z hz hcut =>
          (hterm s).background_loss hn l word hw z hz.1 hcut hz.2
        cutoff_rule_loss := fun s rule r hr hd hl cos hc hm word hw z hz hcut =>
          (hterm s).rule_loss rule r hr hd hl cos hc hm word hw z hz.1 hcut hz.2
        cutoff_normalization_loss := fun s hn r hr hb word hw z hz hcut =>
          (hterm s).normalization_loss hn r hr hb word hw z hz.1 hcut hz.2
        cutoff_scale_loss := fun s hn sign j l hjl z hz hcut hzroom =>
          (hterm s).scale_loss hn sign j l hjl z hz.1 hcut hz.2 (by rwa [room] at hzroom)
        join_normalization_loss := fun s j hj r hr hb word hw z hz hcut hc =>
          (hterm s).join_normalization_loss j hj r hr hb word hw z hz.1 hcut hz.2 (by rwa [room] at hc)
        later_join_normalization_loss := fun s j hj r hr hb word hw z hz hcut hd =>
          (hterm s).later_join_normalization_loss j hj r hr hb word hw z hz.1 hcut
            hz.2 (by rwa [room] at hd)
        join_factor_loss := fun s j hj z hz hcut =>
          (hterm s).join_factor_loss j hj z hz.1 hcut hz.2 }

end Hilbert16.PacketCalculus
