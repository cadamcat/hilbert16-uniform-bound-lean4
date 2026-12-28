import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LayerPlanLaws
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent
import Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent.RoomInputs
/-! # The request-level precision of independent layer defects

The polarized bidisk constants are chosen label by label from the
chart. Their finite minimum supplies the decay exponent independently
of the family's buffer and threshold. The family's smaller ratio of
the current scale to the leading modulus absorbs the prefactor loss.
Source: 07-regular.tex:511–526; 04-calculus.tex:42–77,101–127.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Separation
open private le_foldr_max foldr_min_le le_foldr_max_base foldr_min_base_le foldr_max_nonneg foldr_min_pos
  exp_scale_poly_absorb combine_defect_decay bidisk_defect_at_label exists_room_domain_threshold
  from Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent.RoomInputs
open private inputDefect_jet_bound_polarized from Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem layer_independentDefect_rate_of_bidisk
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m))
    (hbidisk : ∀ (j : Fin m) (α : Space j.val)
      (_hl : (layerLeadNode A).val < j.val) (_hσ : j.val ≤ layerInverseIndex A) {η : ℝ}, 0 < η →
      ∃ C₀ ε₀ M c Ct₀ Sθ cθ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ 0 ≤ Ct₀ ∧ 0 < cθ ∧
        ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
        ∀ x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val,
          (∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W) →
          (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| ≤ s) →
          η ≤ ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ →
          (∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
            ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) →
            AnalyticOnNhd ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α)
              (Metric.ball (x₀, star x₀) (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)))) ∧
            (∀ x ∈ Metric.ball x₀ (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖))),
              layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α x =
                layerPolarizedPrefix X C word A j.val j.isLt.le α (x, star x)) ∧
            (∀ p ∈ Metric.ball (x₀, star x₀) (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖))),
              ‖layerPolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤ M * Real.exp (c * s)) ∧
            ∀ pt ∈ Metric.ball (x₀, star x₀)
                (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)) / 2),
              ∀ e : ComplexSpace (n + k), ‖e‖ ≤ 1 →
                ‖fderiv ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α) pt (0, e)‖ ≤
                  500 * (Ct₀ * Real.exp (c * (s + 1))) * Sθ *
                    (3 * layerProportion X C word (layerCharge A α) * layerLeadCoeff A *
                        ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ /
                      (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)))) *
                    Real.exp (-(cθ * (layerProportion X C word (layerCharge A α) * layerLeadCoeff A *
                      ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ / 2))))
    (hpol : ∀ {d : ℕ} {f : ComplexSpace d → ℂ}
      {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R ε : ℝ},
      AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R) →
      (∀ x ∈ Metric.ball x₀ R, f x = G (x, star x)) →
      (∀ p ∈ Metric.ball (x₀, star x₀) R, ∀ e : ComplexSpace d, ‖e‖ ≤ 1 →
        ‖fderiv ℂ G p (0, e)‖ ≤ ε) →
      ∀ (word' : List (ComplexDerivativeSlot d)) (l : Fin d) {δ : ℝ}, 0 < δ →
      ((word'.length : ℝ) + 1) * δ < R →
      ‖inputDefect l (complexIndependentJet word' f) x₀‖ ≤ 2 * ε * (2 / δ) ^ word'.length) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (R' : PacketRequest m n k b),
      ∀ {ι : Type}
      (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι),
      (∀ i, ChartTestRooms (layerChartExtension A) (T.test i)) →
      EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        (sign, ⟨j.castSucc, α⟩) ∈ labels →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ l : Fin (n + k),
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ‖inputDefect l (complexIndependentJet word'
              (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)) ((T.test i).input z)‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)) := by
  classical
  let constsAt : (j : Fin m) → (α : Space j.val) →
      (hl : (layerLeadNode A).val < j.val) → (hσ : j.val ≤ layerInverseIndex A) →
      ℝ × ℝ × ℝ × ℝ × ℝ :=
    fun j α hl hσ => (bidisk_defect_at_label X C word A hbidisk hpol j α hl hσ).choose
  have hconstsAt := fun (j : Fin m) (α : Space j.val)
      (hl : (layerLeadNode A).val < j.val) (hσ : j.val ≤ layerInverseIndex A) =>
    (bidisk_defect_at_label X C word A hbidisk hpol j α hl hσ).choose_spec
  let consts : Bool × PacketLabel m → ℝ × ℝ × ℝ × ℝ × ℝ := fun lbl =>
    if h : lbl.2.1.val < m then
      if hl : (layerLeadNode A).val < (⟨lbl.2.1.val, h⟩ : Fin m).val then
        if hσ : (⟨lbl.2.1.val, h⟩ : Fin m).val ≤ layerInverseIndex A then
          constsAt ⟨lbl.2.1.val, h⟩ lbl.2.2 hl hσ
        else (1, 1, 0, 1, 1)
      else (1, 1, 0, 1, 1)
    else (1, 1, 0, 1, 1)
  have hconsts_facts : ∀ lbl ∈ labels.toList,
      1 ≤ (consts lbl).1 ∧ 0 < (consts lbl).2.1 ∧
        0 ≤ (consts lbl).2.2.1 ∧ 1 ≤ (consts lbl).2.2.2.1 ∧ 0 < (consts lbl).2.2.2.2 := by
    intro lbl _
    dsimp only [consts]
    split_ifs with h hl hσ
    · have := hconstsAt ⟨lbl.2.1.val, h⟩ lbl.2.2 hl hσ
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
    all_goals exact ⟨le_rfl, one_pos, le_rfl, le_rfl, one_pos⟩
  let C₀ : ℝ := labels.toList.foldr (fun lbl acc => max (consts lbl).1 acc) 1
  let ε₀ : ℝ := labels.toList.foldr (fun lbl acc => min (consts lbl).2.1 acc) 1
  let c : ℝ := labels.toList.foldr (fun lbl acc => max (consts lbl).2.2.1 acc) 0
  let M_pref : ℝ := labels.toList.foldr (fun lbl acc => max (consts lbl).2.2.2.1 acc) 1
  let γ : ℝ := labels.toList.foldr (fun lbl acc => min (consts lbl).2.2.2.2 acc) 1
  have hC₀1 : 1 ≤ C₀ := le_foldr_max_base labels.toList (fun lbl => (consts lbl).1) 1
  have hε₀pos : 0 < ε₀ := foldr_min_pos _ _ one_pos (fun lbl hlbl => (hconsts_facts lbl hlbl).2.1)
  have hε₀1 : ε₀ ≤ 1 := foldr_min_base_le labels.toList (fun lbl => (consts lbl).2.1) 1
  have hc0 : 0 ≤ c := foldr_max_nonneg labels.toList (fun lbl => (consts lbl).2.2.1) le_rfl
  have hM_pref1 : 1 ≤ M_pref := le_foldr_max_base labels.toList (fun lbl => (consts lbl).2.2.2.1) 1
  have hγpos : 0 < γ := foldr_min_pos _ _ one_pos (fun lbl hlbl => (hconsts_facts lbl hlbl).2.2.2.2)
  have hC₀ge : ∀ lbl ∈ labels.toList, (consts lbl).1 ≤ C₀ :=
    fun lbl hlbl => le_foldr_max _ (fun lbl => (consts lbl).1) 1 hlbl
  have hε₀le : ∀ lbl ∈ labels.toList, ε₀ ≤ (consts lbl).2.1 :=
    fun lbl hlbl => foldr_min_le _ (fun lbl => (consts lbl).2.1) 1 hlbl
  have hcge : ∀ lbl ∈ labels.toList, (consts lbl).2.2.1 ≤ c :=
    fun lbl hlbl => le_foldr_max _ (fun lbl => (consts lbl).2.2.1) 0 hlbl
  have hM_prefge : ∀ lbl ∈ labels.toList, (consts lbl).2.2.2.1 ≤ M_pref :=
    fun lbl hlbl => le_foldr_max _ (fun lbl => (consts lbl).2.2.2.1) 1 hlbl
  have hγle : ∀ lbl ∈ labels.toList, γ ≤ (consts lbl).2.2.2.2 :=
    fun lbl hlbl => foldr_min_le _ (fun lbl => (consts lbl).2.2.2.2) 1 hlbl
  let c₀ : ℝ := γ / 2
  have hc₀pos : 0 < c₀ := half_pos hγpos
  refine ⟨c₀, hc₀pos, ?_⟩
  intro R' ι T hrooms
  let Rq := (layerRequestPlan X C hC A word R').working
  let nmax : ℕ := Rq.derivatives.sup List.length
  let K_buf : ℝ := ((T.bufferBound + 1).factorial : ℝ) * Real.exp 1
  have hKbuf1 : 1 ≤ K_buf := by
    dsimp [K_buf]
    have hfac1 : (1 : ℝ) ≤ ((T.bufferBound + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (T.bufferBound + 1)
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  let C_s : ℝ := c + ((nmax + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * K_buf + 1
  have hCs_pos : 0 < C_s := by dsimp [C_s]; positivity
  let δ : ℝ := min (1 / K_buf) (c₀ / (2 * C_s))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨_K_lead, H_lead, hH_lead, hsmall_lead⟩ :=
    layer_prefix_lead_modulus_small X C hC A word R' T hrooms δ hδ_pos
  obtain ⟨H_dom_all, hH_dom_all, hdom_all⟩ :=
    exists_room_domain_threshold X C hC A word R' T hrooms
  let H₀ : RateThreshold m := ⟨H_lead.comparisons ++ H_dom_all.comparisons⟩
  have hH₀ : ∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH_lead e he
    · exact hH_dom_all e he
  let K_const : ℝ := 2 * M_pref * (8 * ((nmax : ℝ) + 1)) ^ nmax * (C₀ ^ (m + 1) / ε₀) ^ (nmax + 1)
  have hK_const_nonneg : 0 ≤ K_const := by dsimp [K_const]; positivity
  let K₀ : ℝ := K_const * (((nmax + 2).factorial : ℝ) * Real.exp (c₀ / 2) / (c₀ / 2) ^ (nmax + 2))
  refine ⟨K₀, H₀, hH₀, fun K H hK hH => ?_⟩
  intro i sign j α hlab selected hprefix hσ word' hword' l z hzRoom hready
  have hlead : (layerLeadNode A).val < j.val := hprefix.2.2
  have hready_lead : H_lead.Ready (T.test i).path z.re :=
    fun e he => hready e (hH e (List.mem_append_left _ he))
  have hready_dom : H_dom_all.Ready (T.test i).path z.re :=
    fun e he => hready e (hH e (List.mem_append_right _ he))
  obtain ⟨hW1, hs0, h1_le_Kbuf_s, hW_le_exp, hx₀_dom, hscaleNorm, hscaleRe, hlate⟩ :=
    hdom_all i sign j z hzRoom hready_dom
  set T' := T.test i
  set x₀ := T'.input z
  set L := T'.path.referenceLog j z.re
  set s := ((T'.geometry.determination sign j).scale j z).re
  set W := Real.exp (L + 1)
  set Z₀ := ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖
  have hZ₀0 : 0 ≤ Z₀ := norm_nonneg _
  have hs_le_δZ₀ : s ≤ δ * Z₀ :=
    hsmall_lead _K_lead H_lead le_rfl (fun _ h => h) i sign j z hlead hσ hzRoom hready_lead
  have hZ₀1 : 1 ≤ Z₀ := by
    have hδK : K_buf * δ ≤ 1 := by
      have h1 : δ ≤ 1 / K_buf := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ K_buf)
      have h3 : K_buf * (1 / K_buf) = 1 := mul_one_div_cancel (by linarith)
      linarith
    calc (1 : ℝ) ≤ K_buf * s := h1_le_Kbuf_s
      _ ≤ K_buf * (δ * Z₀) := mul_le_mul_of_nonneg_left hs_le_δZ₀ (by linarith)
      _ = (K_buf * δ) * Z₀ := by ring
      _ ≤ 1 * Z₀ := mul_le_mul_of_nonneg_right hδK hZ₀0
      _ = Z₀ := one_mul _
  have hlbl_mem : (sign, ⟨j.castSucc, α⟩) ∈ labels.toList :=
    Finset.mem_toList.mpr selected
  have hconsts_eq : consts (sign, ⟨j.castSucc, α⟩) = constsAt j α hlead hσ := by
    dsimp only [consts]
    have hjlt : (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m := j.isLt
    rw [dif_pos hjlt]
    change (if hl : (layerLeadNode A).val < j.val then
        if hσ' : j.val ≤ layerInverseIndex A then constsAt j α hl hσ' else (1, 1, 0, 1, 1)
      else (1, 1, 0, 1, 1)) = constsAt j α hlead hσ
    rw [dif_pos hlead, dif_pos hσ]
  have hC₀_at : (constsAt j α hlead hσ).1 ≤ C₀ := by
    rw [← hconsts_eq]; exact hC₀ge _ hlbl_mem
  have hε₀_at : ε₀ ≤ (constsAt j α hlead hσ).2.1 := by
    rw [← hconsts_eq]; exact hε₀le _ hlbl_mem
  have hc_at : (constsAt j α hlead hσ).2.2.1 ≤ c := by
    rw [← hconsts_eq]; exact hcge _ hlbl_mem
  have hM_at : (constsAt j α hlead hσ).2.2.2.1 ≤ M_pref := by
    rw [← hconsts_eq]; exact hM_prefge _ hlbl_mem
  have hγ_at : γ ≤ (constsAt j α hlead hσ).2.2.2.2 := by
    rw [← hconsts_eq]; exact hγle _ hlbl_mem
  have hword_len : word'.length ≤ nmax :=
    Finset.le_sup (f := List.length) hword'
  have hpointwise := (hconstsAt j α hlead hσ).2.2.2.2.2 nmax
    hC₀_at hε₀pos hε₀1 hε₀_at hc_at hM_at hγpos hγ_at
    hW1 hs0 hx₀_dom hscaleNorm hscaleRe hZ₀1 hlate word' hword_len l
  have hEs : Real.exp (c * s) * (W ^ (m + 1)) ^ (nmax + 1) ≤ Real.exp ((c₀ / 2) * Z₀) :=
    exp_scale_poly_absorb m nmax hc0 hKbuf1 hc₀pos hW1 hs0 hZ₀0 hW_le_exp hs_le_δZ₀
      (min_le_right _ _)
  have hγ_eq : γ * Z₀ = 2 * c₀ * Z₀ := by dsimp [c₀]; ring
  rw [hγ_eq] at hpointwise
  have hcomb := combine_defect_decay (nmax + 2) hK_const_nonneg hc₀pos hZ₀0 hEs
  refine (hpointwise.trans hcomb).trans ?_
  exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

/-- The finite set of charged labels and their polarized chart bounds
determine one exponent for the independent defects. Later requests
can add other labels and increase the derivative words and orders.
Source: 07-regular.tex:511–526; 04-calculus.tex:42–77,101–127. -/
theorem layer_independentDefect_rate_on_labels
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (R' : PacketRequest m n k b),
      ∀ {ι : Type}
      (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι),
      (∀ i, ChartTestRooms (layerChartExtension A) (T.test i)) →
      EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        (sign, ⟨j.castSucc, α⟩) ∈ labels →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ l : Fin (n + k),
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ‖inputDefect l (complexIndependentJet word'
              (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)) ((T.test i).input z)‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)) :=
  layer_independentDefect_rate_of_bidisk X C hC A word labels
    (IndepBidisk.layerPrefixWeighted_bidisk X C word A) inputDefect_jet_bound_polarized

/-- Specialize the local rates to requests with all their labels in the fixed set. -/
theorem layer_independentDefect_rate_of_labels
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (R' : PacketRequest m n k b),
      requestedMainLabels (layerRequestPlan X C hC A word R').working ⊆ labels → ∀ {ι : Type}
      (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι),
      (∀ i, ChartTestRooms (layerChartExtension A) (T.test i)) →
      EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ l : Fin (n + k),
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ‖inputDefect l (complexIndependentJet word'
              (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)) ((T.test i).input z)‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)) := by
  obtain ⟨rate, ratePos, read⟩ := layer_independentDefect_rate_on_labels X C hC A word labels
  refine ⟨rate, ratePos, ?_⟩
  intro R' included ι T rooms
  exact eventuallyInThreshold_mono (read R' T rooms) fun _ _ h i sign j α mem =>
    h i sign j α mem (included (mem_requestedMainLabels.mpr mem))

/-- The layer's independent defect exponent is chosen from the finite
labels and their polarized chart bounds before the test family.
The buffer bound and the order affect readiness and prefactors.
Source: 07-regular.tex:511–526; 04-calculus.tex:42–77,101–127. -/
theorem layer_independentDefect_requestRate
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {ι : Type}
      (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι),
      (∀ i, ChartTestRooms (layerChartExtension A) (T.test i)) →
      EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ l : Fin (n + k),
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ‖inputDefect l (complexIndependentJet word'
              (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)) ((T.test i).input z)‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)) := by
  obtain ⟨rate, positive, read⟩ :=
    layer_independentDefect_rate_of_labels X C hC A word (requestedMainLabels (layerRequestPlan X C hC A word R').working)
  exact ⟨rate, positive, fun T rooms => read R' Finset.Subset.rfl T rooms⟩

#print axioms layer_independentDefect_rate_of_labels
#print axioms layer_independentDefect_requestRate

end Hilbert16.OneRateLayers
