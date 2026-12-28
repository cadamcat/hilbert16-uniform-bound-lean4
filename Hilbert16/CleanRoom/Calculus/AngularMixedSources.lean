import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.AngularMixedDefectRate
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Sources
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.MixedLayers.Weighted.Pending.Sources.PointEvents
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RuleLoss
import Hilbert16.MixedLayers.Weighted.Pending.Sources.Supported
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
/-! # The prescribed precision of mixed cutoff sources

The source decompositions and their normalizations are fixed before
taking the loss event. Their precision is the smaller of one and
the supplied defect exponent.
Source: 08-mixed.tex:1185–1222; 04-calculus.tex:455–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

open private coordinateRule_real_derivative_ne from Hilbert16.MixedLayers.Weighted.Pending.Sources

namespace MixedWeightedChart.SourceFactory

/-- Assemble the supported sources with the requested precision. -/
theorem assemble_fixed_sources_with_precision (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array)
    (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E i))
    (c : Fin (n + k))
    (hcoord : ∀ x, complexIndependentJet [(c, false)] (coordinateRule c) x ≠ 0)
    (c₀ P : ℝ) (hc₀ : 0 < c₀) (hP : 0 < P) (H : RateThreshold m)
    (hseed : ∀ i (z : ℂ), (T.test i).InWindow H z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z)
    (hdef : ∀ i sign (j : Fin m) (α : Space j.val),
      (X.plan array R).working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ wd ∈ (X.plan array R).working.derivatives, ∀ direction,
      ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
        ‖liftedDefect ((E i).raw sign ⟨j.castSucc, α⟩) wd direction z‖ ≤
          match X.sourceMechanism j.val with
          | none => 0
          | some (node, cos) =>
            P * Real.exp (-(c₀ * mechanismCost X.extension node cos ((T.test i).input z))))
    : ∃ bounds : RawSourceBounds T E H P (fun i sign q _ => chartNormalization (E i) sign q),
      bounds.sourcePrecision = min c₀ 1 := by
  classical
  let key := exists_supported_decomposition X array R T hrooms seed E hE c hcoord
    c₀ P hc₀ hP H hseed hdef
  choose sources hcount hdata using key
  obtain ⟨Br, hBr, hrule⟩ := rule_loss_bound X array R T seed E hE c
  refine ⟨{
    sourceCount := 1
    sourcePrecision := min c₀ 1
    sourcePrecision_positive := lt_min hc₀ zero_lt_one
    sources := sources
    source_cutoff := ?_
    source_count := hcount
    source_precision := ?_
    source_prefactor := ?_
    source_cost_lower := ?_
    sourceLossEvent := ?_ }, rfl⟩
  · intro i sign j α hα wd hwd direction q
    obtain ⟨node, cos, hsrc, hcost, hp, hf, hl, hj, hc⟩ := hdata i sign j α hα wd hwd direction q
    exact hj
  · intro i sign j α hα wd hwd direction q
    obtain ⟨node, cos, hsrc, hcost, hp, hf, hl, hj, hc⟩ := hdata i sign j α hα wd hwd direction q
    rw [hp]
  · intro i sign j α hα wd hwd direction q
    obtain ⟨node, cos, hsrc, hcost, hp, hf, hl, hj, hc⟩ := hdata i sign j α hα wd hwd direction q
    rw [hf]
  · intro i sign j α hα wd hwd direction q
    obtain ⟨node, cos, hsrc, hcost, hp, hf, hl, hj, hc⟩ := hdata i sign j α hα wd hwd direction q
    rw [hl]
    exact min_le_right c₀ 1
  · intro ε hε
    obtain ⟨L₀, H₀, hH₀, hpoint⟩ := point_loss_event X array harray R T hrooms seed E hE ε hε
    refine ⟨max L₀ Br, H₀, hH₀, ?_⟩
    intro L H' hL hH'
    obtain ⟨hL0, hb⟩ := hpoint L H' ((le_max_left _ _).trans hL) hH'
    have hBrL : Br ≤ L := (le_max_right _ _).trans hL
    refine ⟨hL0, ?_⟩
    intro hkeep
    refine {
      cost_large := ?_
      raw_loss := ?_
      rule_loss := ?_
      normalization_loss := ?_
      scale_loss := ?_ }
    · intro i sign j α hα wd hwd direction q z hz hready hnz
      obtain ⟨node, cos, hsrc, hcost, hp, hf, hl, hj, hc⟩ := hdata i sign j α hα wd hwd direction q
      obtain ⟨he, hd, hbefore, hcos⟩ := X.sourceMechanism_spec j node cos hsrc
      rw [hcost]
      exact (hb node hd i sign j z he hbefore hz hready cos hcos).1
    · intro i sign j α hα wd hwd direction q z hz hready hnz sign' α' hα' wd' hwd' hzloss
      obtain ⟨node, cos, hsrc, hcost, hp, hf, hl, hj, hc⟩ := hdata i sign j α hα wd hwd direction q
      obtain ⟨he, hd, hbefore, hcos⟩ := X.sourceMechanism_spec j node cos hsrc
      rw [hcost]
      exact (hb node hd i sign j z he hbefore hz hready cos hcos).2.1
        sign' α' hα' wd' hwd' hzloss
    · intro i sign j α hα wd hwd direction q z hz hready hnz c' r' he' hd' hl' cos' hc' hmech wd' hwd'
      obtain ⟨node, cos, hsrc, hcost, hp, hf, hl, hj, hc⟩ := hdata i sign j α hα wd hwd direction q
      obtain ⟨he, hd, hbefore, hcos⟩ := X.sourceMechanism_spec j node cos hsrc
      have hc_eq : c' = c := hc c' r' he' hd' hl' cos' hc' hmech
      subst c'
      have hcost0 : 0 ≤ ((sources i sign j α hα wd hwd direction).source q).cost z := by
        rw [hcost]
        exact (mechanismCost_positive X.extension (T.test i) (hrooms i) hz node cos hcos).le
      have hpay : 0 ≤ ε * ((sources i sign j α hα wd hwd direction).source q).cost z :=
        mul_nonneg hε.le hcost0
      exact (hrule i sign j z hz wd' hwd').trans (by linarith)
    · intro i sign j α hα wd hwd direction q z hz hready hnz qn hqn hqj wd' hwd'
      obtain ⟨node, cos, hsrc, hcost, hp, hf, hl, hj, hc⟩ := hdata i sign j α hα wd hwd direction q
      obtain ⟨he, hd, hbefore, hcos⟩ := X.sourceMechanism_spec j node cos hsrc
      rw [hcost]
      exact (hb node hd i sign j z he hbefore hz hready cos hcos).2.2.1 qn hqn hqj wd' hwd'
    · intro i sign j α hα wd hwd direction q z hz hready hnz sign' j' l hjl hz'
      obtain ⟨node, cos, hsrc, hcost, hp, hf, hl, hj, hc⟩ := hdata i sign j α hα wd hwd direction q
      obtain ⟨he, hd, hbefore, hcos⟩ := X.sourceMechanism_spec j node cos hsrc
      rw [hcost]
      exact (hb node hd i sign j z he hbefore hz hready cos hcos).2.2.2 sign' j' l hjl hz'

end MixedWeightedChart.SourceFactory

/-- The precision survives passing from a fixed cutoff defect exponent to the eventual bounds. -/
theorem MixedWeightedChart.eventualSources_of_defect_with_precision (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdef : EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ w ∈ (X.plan array R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
            match X.sourceMechanism j.val with
            | none => 0
            | some (node, cos) => K * Real.exp (-(c₀ * mechanismCost X.extension node cos ((T.test i).input z)))) :
    EventuallyInThreshold T fun K H =>
      ∃ source : RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r),
        source.sourcePrecision = min c₀ 1 := by
  classical
  obtain ⟨K₀, H₀, hH₀, hbound⟩ := eventuallyInThreshold_and T hdef window.event
  refine ⟨max K₀ 1, H₀, hH₀, ?_⟩
  intro P H hP hH
  have hPpos : 0 < P := zero_lt_one.trans_le ((le_max_right K₀ 1).trans hP)
  obtain ⟨bound, ready⟩ := hbound P H ((le_max_left K₀ 1).trans hP) hH
  let c : Fin (n + k) := ⟨0,
    MixedWeightedChart.SourceFactory.input_dimension_positive F X.nodes_pos⟩
  exact MixedWeightedChart.SourceFactory.assemble_fixed_sources_with_precision X array harray R' T hrooms seed E' hE
    c (coordinateRule_real_derivative_ne c) c₀ P hc₀ hPpos H ready bound

#print axioms MixedWeightedChart.eventualSources_of_defect_with_precision

end Hilbert16.MixedLayers
