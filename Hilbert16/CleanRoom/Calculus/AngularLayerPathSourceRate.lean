import Hilbert16.CleanRoom.Calculus.AngularLayerSourceRate
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
/-! # The request-level precision of layer path defects

The derivatives of the retained inputs have logarithmic growth
bounded by a multiple of the current real scale. That scale is
little-o of the modulus of the leading inverse scale. Thus halves
of the independent decay rates suffice for the path defects as well,
and each family's growth bound changes only the threshold.
Source: 07-regular.tex:511–526; 04-calculus.tex:42–77,101–127.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Separation

open private chartReevaluation_raw_liftedDefect liftedDefect_independent_eq
  from Hilbert16.OneRateLayers.Pending.WeightedDefect

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- Finite chart labels fix one defect exponent for both independent and path derivatives. -/
theorem layer_weightedDefect_rate_on_labels (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (R' : PacketRequest m n k b),
      ∀ {ι : Type}
      (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
      (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i)),
      (∀ i, ChartTestRooms (layerChartExtension A) (T.test i)) →
      (∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
        (seed i) (E' i)) →
      EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        (sign, ⟨j.castSucc, α⟩) ∈ labels →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)) := by
  classical
  obtain ⟨c₁, hc₁, independent⟩ := layer_independentDefect_rate_on_labels X C hC A word labels
  let c₀ := c₁ / 2
  refine ⟨c₀, half_pos hc₁, ?_⟩
  intro R' ι T seed E' hrooms hE
  obtain ⟨Ki, Hi, hHi, hind⟩ := independent R' T hrooms
  have hdep : layerLeadNode A ∉ Set.range F.freeNode :=
    (layerPrimary A).primary_logs _ (layerLeadCoeff_pos A).ne'
  obtain ⟨s, hs, _, _, hzero⟩ := PrefixLeadModulus.first_child_index (layerLeadNode A) hdep
  obtain ⟨Cg, hCg, Hg, hHg, hgrowth⟩ := StableWeightedDefect.input_growth T (layerLeadNode A) s hdep hzero
  let δ := c₁ / (2 * Cg)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Ks, Hs, hHs, hsmall⟩ := layer_prefix_lead_modulus_small X C hC A word R' T hrooms δ hδ
  let Aamp := max 0 Ki
  have hAamp : 0 ≤ Aamp := le_max_left _ _
  let K₀ := max Aamp ((n + k : ℝ) * Aamp)
  let H₀ : RateThreshold m := ⟨Hi.comparisons ++ (Hg.comparisons ++ Hs.comparisons)⟩
  refine ⟨K₀, H₀, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHi e he
    · rcases List.mem_append.mp he with he | he
      · exact hHg e he
      · exact hHs e he
  intro K' H hK' hH i sign j α hlab selected hprefix hσ word' hword' direction z hz admitted hready
  have seedMem : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ := (hE i).domain ▸ admitted
  have hHiH : ∀ e ∈ Hi.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_left _ he)
  have hHgH : ∀ e ∈ Hg.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ (List.mem_append_left _ he))
  have hHsH : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ (List.mem_append_right _ he))
  let Z := ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖
  have hZ : 0 ≤ Z := norm_nonneg _
  have hAampK : Aamp ≤ K' := (le_max_left _ _).trans hK'
  have hpathK : (n + k : ℝ) * Aamp ≤ K' := (le_max_right _ _).trans hK'
  have hdef (l : Fin (n + k)) :
      ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' (.independent l) z‖ ≤
        Aamp * Real.exp (-(c₁ * Z)) := by
    rw [chartReevaluation_raw_liftedDefect X C hC A word R' T seed E' hE
      i sign j α hlab word' (.independent l) z seedMem,
      liftedDefect_independent_eq X C hC A word (Rq := R') T seed i sign j α hlab hprefix word' l z seedMem]
    exact hind Aamp H (le_max_right _ _) hHiH i sign j α hlab selected hprefix hσ word' hword' l z hz hready
  cases direction with
  | independent l =>
    refine (hdef l).trans ?_
    apply mul_le_mul hAampK
    · exact Real.exp_le_exp.mpr (by dsimp [c₀]; nlinarith)
    · positivity
    · exact hAamp.trans hAampK
  | path =>
    have hjs : j ≤ s := by
      change j.val ≤ s.val
      rw [← hs]
      exact hσ
    obtain ⟨hu, ho, hf⟩ := hgrowth i sign j z (Fin.lt_def.mpr hprefix.2.2) hjs hz
      (fun e he => hready e (hHgH e he))
    have hsZ := hsmall Ks Hs le_rfl (fun _ he => he) i sign j z hprefix.2.2 hσ hz
      (fun e he => hready e (hHsH e he))
    have hgap : Cg * (((T.test i).geometry.determination sign j).scale j z).re ≤ (c₁ - c₀) * Z := by
      have hmul := mul_le_mul_of_nonneg_left hsZ hCg.le
      have heq : Cg * (δ * Z) = (c₁ - c₀) * Z := by
        dsimp [δ, c₀]
        field_simp [hCg.ne']
        <;> ring
      exact hmul.trans_eq heq
    have hzdom := admitted
    have hpath := StableWeightedDefect.path_bound (T.test i)
      ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩)
      ((E' i).domain sign ⟨j.castSucc, α⟩) ((E' i).domain_open sign ⟨j.castSucc, α⟩)
      ((E' i).raw sign ⟨j.castSucc, α⟩) j
      ((layerCore X C hC A word).raw_independent sign ⟨j.castSucc, α⟩)
      word' z hzdom hu Aamp c₀ c₁ Z hAamp hdef
      (fun q => (ho q).trans (Real.exp_le_exp.mpr hgap))
      (fun l hl => (hf l hl).trans (Real.exp_le_exp.mpr hgap))
    exact hpath.trans (mul_le_mul_of_nonneg_right hpathK (Real.exp_pos _).le)

/-- The same exponent bounds all labels when the request uses only the fixed set. -/
theorem layer_weightedDefect_rate_of_labels (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (R' : PacketRequest m n k b),
      requestedMainLabels (layerRequestPlan X C hC A word R').working ⊆ labels → ∀ {ι : Type}
      (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
      (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i)),
      (∀ i, ChartTestRooms (layerChartExtension A) (T.test i)) →
      (∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
        (seed i) (E' i)) →
      EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)) := by
  obtain ⟨rate, ratePos, read⟩ := layer_weightedDefect_rate_on_labels X C hC A word labels
  refine ⟨rate, ratePos, ?_⟩
  intro R' included ι T seed E' rooms reevaluate
  exact eventuallyInThreshold_mono (read R' T seed E' rooms reevaluate) fun _ _ h i sign j α mem =>
    h i sign j α mem (included (mem_requestedMainLabels.mpr mem))

end Hilbert16.OneRateLayers
