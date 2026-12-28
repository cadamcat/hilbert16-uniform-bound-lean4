import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLayerPathSourceRate
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LayerSourcesAssembly
import Hilbert16.OneRateLayers.Pending.SourceLoss.CostLarge
import Hilbert16.OneRateLayers.Pending.SourceLoss.NormalizationLoss
import Hilbert16.OneRateLayers.Pending.SourceLoss.RawLoss
import Hilbert16.OneRateLayers.Pending.SourceLoss.RuleLoss
import Hilbert16.OneRateLayers.Pending.SourceLoss.ScaleLossAllRooms
/-! # Source decompositions at the paid layer precision

The analytic raw classes contribute no source. A weighted raw
contributes a single cutoff source, whose precision is the minimum
of the input defect exponent and one. The loss estimates enlarge
the threshold without changing this precision.
Source: 07-regular.tex:511–529,535–557; 04-calculus.tex:455–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open private layer_source_firstJet_event layer_zeroDecomposition layer_weightedSource
  layerCore_raw_analytic_root layerCore_raw_analytic_absent layerCore_raw_analytic_central
  layerCore_raw_analytic_late from Hilbert16.OneRateLayers.Pending.LayerSourcesAssembly

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The source decomposition uses exactly the supplied positive defect exponent, capped at one. -/
theorem layer_sources_of_defect_at_rates (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (rate : Bool × PacketLabel m → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (lower : ∀ l ∈ requestedMainLabels (layerRequestPlan X C hC A word R').working, c₀ ≤ rate l)
    (hdef : EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z‖ ≤
            K * Real.exp (-(rate (sign, ⟨j.castSucc, α⟩) * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖))) :
    EventuallyInThreshold T fun K H =>
      ∃ source : RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r),
        source.sourcePrecision = min c₀ 1 ∧
          ∀ i sign j α hα word' hw direction q,
            let ρ := min (rate (sign, ⟨j.castSucc, α⟩)) 1
            let term := (source.sources i sign j α hα word' hw direction).source q
            ρ ≤ term.precision ∧ ρ ≤ term.costLower := by
  classical
  obtain ⟨Kd, Hd, Hdexpr, Hdall⟩ := eventuallyInThreshold_and T hdef window.event
  obtain ⟨Hcrit, Hcritexpr, Hcritjet⟩ :=
    layer_source_firstJet_event X C hC A word R' T seed E' hrooms hE
  refine ⟨max Kd 1, ⟨Hd.comparisons ++ (Hcrit.comparisons ++ allGapComparisons m 1)⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact Hdexpr e h
    · rcases List.mem_append.mp h with h | h
      · exact Hcritexpr e h
      · simp only [allGapComparisons, List.mem_flatMap, List.mem_filterMap] at h
        obtain ⟨a, -, b, -, hb⟩ := h
        by_cases hab : a < b
        · rw [if_pos hab] at hb
          have he : e = (gapExpression a b, (1:ℝ)) := (Option.some.inj hb).symm
          obtain ⟨t, htm, hte⟩ := T.gap_comparisons a b hab
          exact ⟨t, htm, by rw [he]; exact hte.symm⟩
        · rw [if_neg hab] at hb
          exact absurd hb (by simp)
  · intro K H hK hH
    have hKd : Kd ≤ K := le_trans (le_max_left Kd 1) hK
    have hHcrit : ∀ e ∈ Hcrit.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl he))))
    have hHd : ∀ e ∈ Hd.comparisons, e ∈ H.comparisons := fun e he =>
      hH e (List.mem_append.mpr (Or.inl he))
    obtain ⟨bounded, cover⟩ := Hdall K H hKd hHd
    have key : ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives,
        ∀ direction : DefectDirection (n + k),
        ∃ D : SourceDecomposition (E' i) sign j (.raw sign ⟨j.castSucc, α⟩) word' direction H,
          D.count ≤ 1 ∧
          (∀ q : Fin D.count, (D.source q).mechanism.joinIndex = none) ∧
          (∀ q : Fin D.count, min (rate (sign, ⟨j.castSucc, α⟩)) 1 ≤ (D.source q).precision) ∧
          (∀ q : Fin D.count, (D.source q).prefactor ≤ K) ∧
          (∀ q : Fin D.count, min (rate (sign, ⟨j.castSucc, α⟩)) 1 ≤ (D.source q).costLower) ∧
          (∀ q : Fin D.count, (D.source q).cost =
            fun z => ‖flagScales (layerChartExtension A) ((T.test i).input z)
              (layerLeadNode A)‖) ∧
          (∀ q : Fin D.count, ∀ c' : (layerCore X C hC A word).Cutoff, ∀ (r' : Fin m)
              (hr' : r' < j) (hd' : r' ∉ Set.range F.freeNode)
              (hl' : ∀ l, l < j → F.coefficient r' l = 0) (cos' : Option (Fin m))
              (hc' : ∀ l, cos' = some l → j ≤ l),
              (D.source q).mechanism = SourceMechanism.cutoff c' r' hr' hd' hl' cos' hc' →
              c' = (layerCharge A α, 0)) ∧
          (D.count = 0 ∨ (layerLabelPrefix X C A word sign j α ∧ j.val ≤ layerInverseIndex A)) := by
      intro i sign j α hα word' hw direction
      have hatom : (T.test i).sourceRegion H sign j
          (.raw sign ⟨j.castSucc, α⟩ : PacketAtom (layerCore X C hC A word)) ⊆ (E' i).domain sign ⟨j.castSucc, α⟩ := by
        intro z hz
        rw [(hE i).domain]
        exact (cover i z hz.1.2).1 _ _ hz.2
      by_cases hroot : j.val = 0
      · have h0 : (layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word'
              direction H hatom (layerCore_raw_analytic_root X C hC A word sign hroot)).count = 0 := rfl
        refine ⟨layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word' direction H hatom
          (layerCore_raw_analytic_root X C hC A word sign hroot), by omega,
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q), Or.inl rfl⟩
      by_cases habs : labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩
      · have h0 : (layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word'
              direction H hatom (layerCore_raw_analytic_absent X C hC A word sign hroot habs)).count = 0 := rfl
        refine ⟨layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word' direction H hatom
          (layerCore_raw_analytic_absent X C hC A word sign hroot habs), by omega,
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q), Or.inl rfl⟩
      by_cases hcentral : j.val ≤ (layerLeadNode A).val
      · have h0 : (layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word'
              direction H hatom (layerCore_raw_analytic_central X C hC A word sign hroot habs
                hcentral)).count = 0 := rfl
        refine ⟨layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word' direction H hatom
          (layerCore_raw_analytic_central X C hC A word sign hroot habs hcentral), by omega,
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q), Or.inl rfl⟩
      by_cases hlate : layerInverseIndex A < j.val
      · have h0 : (layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word'
              direction H hatom (layerCore_raw_analytic_late X C hC A word sign hroot habs hcentral
                hlate)).count = 0 := rfl
        refine ⟨layer_zeroDecomposition X C hC A word R' T seed E' i sign j α hα word' direction H hatom
          (layerCore_raw_analytic_late X C hC A word sign hroot habs hcentral hlate), by omega,
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q),
          fun q => Fin.elim0 (h0 ▸ q), fun q => Fin.elim0 (h0 ▸ q), Or.inl rfl⟩
      · have hprefix : layerLabelPrefix X C A word sign j α := ⟨hroot, habs, by omega⟩
        have hσ : j.val ≤ layerInverseIndex A := by omega
        obtain ⟨D, hd1, hd2, hd3, hd4, hd5, hd6, hd7, -⟩ :=
          layer_weightedSource X C hC A word R' T seed E' hE i sign j α hprefix hσ hα word'
            direction H (rate (sign, ⟨j.castSucc, α⟩)) K (hc₀.trans_le (lower _ (mem_requestedMainLabels.mpr hα))) (by
              have := le_max_right Kd 1
              linarith)
            hatom (bounded i sign j α hα hprefix hσ word' hw direction)
            (fun z hz hready => Hcritjet i sign j α hσ z hz ((T.test i).cut_le_re_of_mem_room hz)
              (fun e he => hready e (hHcrit e he)))
        exact ⟨D, le_of_eq hd1, hd2, hd3, hd4, hd5, hd6, hd7, Or.inr ⟨hprefix, hσ⟩⟩
    let B : RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r) :=
      ⟨1, min c₀ 1, lt_min hc₀ zero_lt_one,
        fun i sign j α hα word' hw direction => (key i sign j α hα word' hw direction).choose,
        fun i sign j α hα word' hw direction q =>
          ((key i sign j α hα word' hw direction).choose_spec).2.1 q,
        fun i sign j α hα word' hw direction =>
          ((key i sign j α hα word' hw direction).choose_spec).1,
        fun i sign j α hα word' hw direction q =>
          (min_le_min (lower _ (mem_requestedMainLabels.mpr hα)) le_rfl).trans
            (((key i sign j α hα word' hw direction).choose_spec).2.2.1 q),
        fun i sign j α hα word' hw direction q =>
          ((key i sign j α hα word' hw direction).choose_spec).2.2.2.1 q,
        fun i sign j α hα word' hw direction q =>
          (min_le_min (lower _ (mem_requestedMainLabels.mpr hα)) le_rfl).trans
            (((key i sign j α hα word' hw direction).choose_spec).2.2.2.2.1 q),
        by
          intro epsilon hepsilon
          obtain ⟨Kcost, Hcost, hHcost, hcost⟩ :=
            layer_cost_large_eventually X C hC A word R' T seed E' hE hrooms epsilon hepsilon
          obtain ⟨Kraw, Hraw, hHraw, hraw⟩ :=
            layer_raw_loss_eventually X C hC A word R' T seed E' hE hrooms epsilon hepsilon
          obtain ⟨Krule, Hrule, hHrule, hrule⟩ :=
            layer_rule_loss_eventually X C hC A word R' T seed E' hE hrooms epsilon hepsilon
          obtain ⟨Knorm, Hnorm, hHnorm, hnorm⟩ :=
            layer_normalization_loss_eventually X C hC A word R' T seed E' hE hrooms
              epsilon hepsilon
          obtain ⟨Kscale, Hscale, hHscale, hscale⟩ :=
            layer_scale_loss_all_rooms_eventually X C hC A word R' T seed E' hE hrooms
              epsilon hepsilon
          let Kloss : ℝ := max 0 (max Kcost (max Kraw (max Krule (max Knorm Kscale))))
          let Hloss : RateThreshold m :=
            ⟨Hcost.comparisons ++ (Hraw.comparisons ++ (Hrule.comparisons ++
              (Hnorm.comparisons ++ Hscale.comparisons)))⟩
          refine ⟨Kloss, Hloss, ?_, ?_⟩
          · intro e he
            simp only [Hloss, List.mem_append] at he
            rcases he with he | he | he | he | he
            · exact hHcost e he
            · exact hHraw e he
            · exact hHrule e he
            · exact hHnorm e he
            · exact hHscale e he
          · intro L H' hL hH'
            have hlevels : 0 ≤ L ∧ Kcost ≤ L ∧ Kraw ≤ L ∧ Krule ≤ L ∧
                Knorm ≤ L ∧ Kscale ≤ L := by
              simpa only [Kloss, max_le_iff] using hL
            obtain ⟨hL0, hLcost, hLraw, hLrule, hLnorm, hLscale⟩ := hlevels
            have hcost' := hcost L H' hLcost (fun e he => hH' e (by
              simp only [Hloss, List.mem_append]
              exact Or.inl he))
            have hraw' := hraw L H' hLraw (fun e he => hH' e (by
              simp only [Hloss, List.mem_append]
              exact Or.inr (Or.inl he)))
            have hrule' := hrule L H' hLrule (fun e he => hH' e (by
              simp only [Hloss, List.mem_append]
              exact Or.inr (Or.inr (Or.inl he))))
            have hnorm' := hnorm L H' hLnorm (fun e he => hH' e (by
              simp only [Hloss, List.mem_append]
              exact Or.inr (Or.inr (Or.inr (Or.inl he)))))
            have hscale' := hscale L H' hLscale (fun e he => hH' e (by
              simp only [Hloss, List.mem_append]
              exact Or.inr (Or.inr (Or.inr (Or.inr he)))))
            refine ⟨hL0, ?_⟩
            intro _hbase
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro i sign j α hα word' hw direction q z hz hready hne
              obtain ⟨-, -, -, -, -, hd6, -, hdclass⟩ :=
                (key i sign j α hα word' hw direction).choose_spec
              rcases hdclass with h0 | ⟨hprefix, hσ⟩
              · exact Fin.elim0 (h0 ▸ q)
              · show 1 ≤ epsilon *
                  ((key i sign j α hα word' hw direction).choose.source q).cost z
                rw [hd6 q]
                exact hcost' i sign j α hα hprefix hσ z hz hready
            · intro i sign j α hα word' hw direction q z hz hready hne sign' α' hl word'' hw'' hz'
              obtain ⟨-, -, -, -, -, hd6, -, hdclass⟩ :=
                (key i sign j α hα word' hw direction).choose_spec
              rcases hdclass with h0 | ⟨hprefix, hσ⟩
              · exact Fin.elim0 (h0 ▸ q)
              · show logPlusNorm (((E' i).raw sign' α').jet word'' z) ≤ epsilon *
                  ((key i sign j α hα word' hw direction).choose.source q).cost z + L
                rw [hd6 q]
                exact hraw' i sign j α hα hprefix hσ z hz hready sign' α' hl word'' hw'' hz'
            · intro i sign j α hα word' hw direction q z hz hready hne c r hr hd hl cos hc hmech
                word'' hw''
              obtain ⟨-, -, -, -, -, hd6, hd7, hdclass⟩ :=
                (key i sign j α hα word' hw direction).choose_spec
              rcases hdclass with h0 | ⟨hprefix, hσ⟩
              · exact Fin.elim0 (h0 ▸ q)
              · have hcc : c = (layerCharge A α, 0) := hd7 q c r hr hd hl cos hc hmech
                show logPlusNorm (((E' i).cutoff c).jet word'' z) ≤ epsilon *
                  ((key i sign j α hα word' hw direction).choose.source q).cost z + L
                rw [hd6 q]
                exact hrule' i sign j α hα hprefix hσ z hz hready c hcc word'' hw''
            · intro i sign j α hα word' hw direction q z hz hready hne r hr hj word'' hw''
              obtain ⟨-, -, -, -, -, hd6, -, hdclass⟩ :=
                (key i sign j α hα word' hw direction).choose_spec
              rcases hdclass with h0 | ⟨hprefix, hσ⟩
              · exact Fin.elim0 (h0 ▸ q)
              · show logPlusNorm ((chartNormalization (E' i) sign r).jet word'' z) ≤
                  epsilon * ((key i sign j α hα word' hw direction).choose.source q).cost z + L
                rw [hd6 q]
                exact hnorm' i sign j α hα hprefix hσ z hz hready r hr hj word'' hw''
            · intro i sign j α hα word' hw direction q z hz hready hne sign' j' l hjl hz'
              obtain ⟨-, -, -, -, -, hd6, -, hdclass⟩ :=
                (key i sign j α hα word' hw direction).choose_spec
              rcases hdclass with h0 | ⟨hprefix, hσ⟩
              · exact Fin.elim0 (h0 ▸ q)
              · show |(((T.test i).geometry.determination sign' j').scale l z).re| +
                    logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
                  epsilon * ((key i sign j α hα word' hw direction).choose.source q).cost z + L
                rw [hd6 q]
                exact hscale' i sign j α hα hprefix hσ z hz hready sign' j' l hjl hz'⟩
    refine ⟨B, rfl, fun i sign j α hα word' hw direction q => ?_⟩
    have data := (key i sign j α hα word' hw direction).choose_spec
    exact ⟨data.2.2.1 q, data.2.2.2.2.1 q⟩

/-- A common defect exponent is the constant choice of the label rate. -/
theorem layer_sources_of_defect_with_precision (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdef : EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖))) :
    EventuallyInThreshold T fun K H =>
      ∃ source : RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r),
        source.sourcePrecision = min c₀ 1 := by
  have h := layer_sources_of_defect_at_rates X C hC A word R' T seed E' hrooms hE window
    (fun _ => c₀) hc₀ (fun _ _ => le_rfl) hdef
  exact eventuallyInThreshold_mono h fun _ _ ⟨source, rate, _⟩ => ⟨source, rate⟩

#print axioms layer_sources_of_defect_at_rates

#print axioms layer_sources_of_defect_with_precision

end Hilbert16.OneRateLayers
