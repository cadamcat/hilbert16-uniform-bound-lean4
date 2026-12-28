import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.FirstChild
import Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent.RoomInputs
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.InputGrowth
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.PathIdentity
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Pointwise
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.Raw
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.RoomDomain
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # The request-level precision of stable defects

Finitely many chart labels give the minimum of the polarized bidisk
exponents. The test-family controls change the comparison threshold
and prefactor. The derivative of the retained inputs is absorbed
by half of the independent rate in the path chain rule.
Source: 07-regular.tex:511–526; 04-calculus.tex:42–77,101–127.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- Finite stable chart labels give one exponent for the independent defects. -/
theorem StableWeightedDefect.input_bound_of_labels
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (R' : PacketRequest m n k b),
      requestedMainLabels (stableRequestPlan X C hC A word R').working ⊆ labels → ∀ {ι : Type}
      (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι),
      (∀ i, ChartTestRooms (stableChartExtension A) (T.test i)) →
      EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        stableLabelPrefix X C A word sign j α → j.val ≤ stableInverseIndex A →
        ∀ word' ∈ (stableRequestPlan X C hC A word R').working.derivatives, ∀ l : Fin (n + k),
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ‖inputDefect l (complexIndependentJet word'
              (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)) ((T.test i).input z)‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖)) := by
  classical
  let constsAt : (j : Fin m) → (α : Space j.val) →
      (hl : (stableLeadNode A).val < j.val) → (hσ : j.val ≤ stableInverseIndex A) →
      ℝ × ℝ × ℝ × ℝ × ℝ :=
    fun j α hl hσ => (pointwise X C word A j α hl hσ).choose
  have hconstsAt := fun (j : Fin m) (α : Space j.val)
      (hl : (stableLeadNode A).val < j.val) (hσ : j.val ≤ stableInverseIndex A) =>
    (pointwise X C word A j α hl hσ).choose_spec
  let consts : Bool × PacketLabel m → ℝ × ℝ × ℝ × ℝ × ℝ := fun lbl =>
    if h : lbl.2.1.val < m then
      if hl : (stableLeadNode A).val < (⟨lbl.2.1.val, h⟩ : Fin m).val then
        if hσ : (⟨lbl.2.1.val, h⟩ : Fin m).val ≤ stableInverseIndex A then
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
  have hC₀1 : 1 ≤ C₀ := (roomKernel% le_foldr_max_base) labels.toList (fun lbl => (consts lbl).1) 1
  have hε₀pos : 0 < ε₀ := (roomKernel% foldr_min_pos) _ _ one_pos (fun lbl hlbl => (hconsts_facts lbl hlbl).2.1)
  have hε₀1 : ε₀ ≤ 1 := (roomKernel% foldr_min_base_le) labels.toList (fun lbl => (consts lbl).2.1) 1
  have hc0 : 0 ≤ c := (roomKernel% foldr_max_nonneg) labels.toList (fun lbl => (consts lbl).2.2.1) le_rfl
  have hM_pref1 : 1 ≤ M_pref := (roomKernel% le_foldr_max_base) labels.toList (fun lbl => (consts lbl).2.2.2.1) 1
  have hγpos : 0 < γ := (roomKernel% foldr_min_pos) _ _ one_pos (fun lbl hlbl => (hconsts_facts lbl hlbl).2.2.2.2)
  have hC₀ge : ∀ lbl ∈ labels.toList, (consts lbl).1 ≤ C₀ :=
    fun lbl hlbl => (roomKernel% le_foldr_max) _ (fun lbl => (consts lbl).1) 1 hlbl
  have hε₀le : ∀ lbl ∈ labels.toList, ε₀ ≤ (consts lbl).2.1 :=
    fun lbl hlbl => (roomKernel% foldr_min_le) _ (fun lbl => (consts lbl).2.1) 1 hlbl
  have hcge : ∀ lbl ∈ labels.toList, (consts lbl).2.2.1 ≤ c :=
    fun lbl hlbl => (roomKernel% le_foldr_max) _ (fun lbl => (consts lbl).2.2.1) 0 hlbl
  have hM_prefge : ∀ lbl ∈ labels.toList, (consts lbl).2.2.2.1 ≤ M_pref :=
    fun lbl hlbl => (roomKernel% le_foldr_max) _ (fun lbl => (consts lbl).2.2.2.1) 1 hlbl
  have hγle : ∀ lbl ∈ labels.toList, γ ≤ (consts lbl).2.2.2.2 :=
    fun lbl hlbl => (roomKernel% foldr_min_le) _ (fun lbl => (consts lbl).2.2.2.2) 1 hlbl
  let c₀ : ℝ := γ / 2
  have hc₀pos : 0 < c₀ := half_pos hγpos
  refine ⟨c₀, hc₀pos, ?_⟩
  intro R' hlabels ι T hrooms
  let Rq : PacketRequest m n k b := (stableRequestPlan X C hC A word R').working
  let nmax : ℕ := Rq.derivatives.sup List.length
  let K_buf : ℝ := ((T.bufferBound + 1).factorial : ℝ) * Real.exp 1
  have hKbuf1 : 1 ≤ K_buf := by
    dsimp [K_buf]
    have hfac1 : (1 : ℝ) ≤ ((T.bufferBound + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (T.bufferBound + 1)
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  let C_s : ℝ := ((nmax + 2 : ℕ) : ℝ) * c + ((nmax + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * K_buf + 1
  have hCs_pos : 0 < C_s := by dsimp [C_s]; positivity
  let δ : ℝ := min (1 / K_buf) (c₀ / (2 * C_s))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨_K_lead, H_lead, hH_lead, hsmall_lead⟩ :=
    stable_prefix_lead_modulus_small X C hC A word R' T hrooms δ hδ_pos
  obtain ⟨H_dom_all, hH_dom_all, hdom_all⟩ :=
    room_domain X C hC A word R' T hrooms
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
  intro i sign j α hlab hprefix hσ word' hword' l z hzRoom hready
  have hlead : (stableLeadNode A).val < j.val := hprefix.2.2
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
  set Z₀ := ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖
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
    Finset.mem_toList.mpr (hlabels (mem_requestedMainLabels.mpr hlab))
  have hconsts_eq : consts (sign, ⟨j.castSucc, α⟩) = constsAt j α hlead hσ := by
    dsimp only [consts]
    have hjlt : (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m := j.isLt
    rw [dif_pos hjlt]
    change (if hl : (stableLeadNode A).val < j.val then
        if hσ' : j.val ≤ stableInverseIndex A then constsAt j α hl hσ' else (1, 1, 0, 1, 1)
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
  have hexp_pow : Real.exp (c * s) ^ (nmax + 2) = Real.exp (((nmax + 2 : ℕ) : ℝ) * c * s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp_pow] at hpointwise
  have hEs : Real.exp (((nmax + 2 : ℕ) : ℝ) * c * s) * (W ^ (m + 1)) ^ (nmax + 1) ≤ Real.exp ((c₀ / 2) * Z₀) :=
    (roomKernel% exp_scale_poly_absorb) m nmax (mul_nonneg (by positivity) hc0) hKbuf1 hc₀pos hW1 hs0 hZ₀0 hW_le_exp hs_le_δZ₀
      (min_le_right _ _)
  have hγ_eq : γ * Z₀ = 2 * c₀ * Z₀ := by dsimp [c₀]; ring
  rw [hγ_eq] at hpointwise
  have hcomb := (roomKernel% combine_defect_decay) (nmax + 2) hK_const_nonneg hc₀pos hZ₀0 hEs
  refine (hpointwise.trans hcomb).trans ?_
  exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

/-- The selected exponent also pays the path defects after halving. -/
theorem stable_weightedDefect_rate_of_labels (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (R' : PacketRequest m n k b),
      requestedMainLabels (stableRequestPlan X C hC A word R').working ⊆ labels → ∀ {ι : Type}
      (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
      (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i)),
      (∀ i, ChartTestRooms (stableChartExtension A) (T.test i)) →
      (∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
        (seed i) (E' i)) →
      EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        stableLabelPrefix X C A word sign j α → j.val ≤ stableInverseIndex A →
        ∀ word' ∈ (stableRequestPlan X C hC A word R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖)) := by
  classical
  obtain ⟨c₁, hc₁, independent⟩ := StableWeightedDefect.input_bound_of_labels X C hC A word labels
  let c₀ := c₁ / 2
  refine ⟨c₀, half_pos hc₁, ?_⟩
  intro R' hlabels ι T seed E' hrooms hE
  obtain ⟨Ki, Hi, hHi, hind⟩ := independent R' hlabels T hrooms
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs _ (stableLeadCoeff_pos A).ne'
  obtain ⟨s, hs, _, _, hzero⟩ := PrefixLeadModulus.first_child_index (stableLeadNode A) hdep
  obtain ⟨Cg, hCg, Hg, hHg, hgrowth⟩ := StableWeightedDefect.input_growth T (stableLeadNode A) s hdep hzero
  let δ := c₁ / (2 * Cg)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Ks, Hs, hHs, hsmall⟩ := stable_prefix_lead_modulus_small X C hC A word R' T hrooms δ hδ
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
  intro K' H hK' hH i sign j α hlab hprefix hσ word' hword' direction z hz admitted hready
  have seedMem : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ := (hE i).domain ▸ admitted
  have hHiH : ∀ e ∈ Hi.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_left _ he)
  have hHgH : ∀ e ∈ Hg.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ (List.mem_append_left _ he))
  have hHsH : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ (List.mem_append_right _ he))
  let Z := ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖
  have hZ : 0 ≤ Z := norm_nonneg _
  have hAampK : Aamp ≤ K' := (le_max_left _ _).trans hK'
  have hpathK : (n + k : ℝ) * Aamp ≤ K' := (le_max_right _ _).trans hK'
  have hdef (l : Fin (n + k)) :
      ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' (.independent l) z‖ ≤
        Aamp * Real.exp (-(c₁ * Z)) := by
    rw [StableWeightedDefect.chartReevaluation_raw_liftedDefect X C hC A word R' T seed E' hE
      i sign j α hlab word' (.independent l) z seedMem,
      StableWeightedDefect.liftedDefect_independent_eq X C hC A word T seed i sign j α hlab hprefix word' l z seedMem]
    exact hind Aamp H (le_max_right _ _) hHiH i sign j α hlab hprefix hσ word' hword' l z hz hready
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
      ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩)
      ((E' i).domain sign ⟨j.castSucc, α⟩) ((E' i).domain_open sign ⟨j.castSucc, α⟩)
      ((E' i).raw sign ⟨j.castSucc, α⟩) j
      ((stableCore X C hC A word).raw_independent sign ⟨j.castSucc, α⟩)
      word' z hzdom hu Aamp c₀ c₁ Z hAamp hdef
      (fun q => (ho q).trans (Real.exp_le_exp.mpr hgap))
      (fun l hl => (hf l hl).trans (Real.exp_le_exp.mpr hgap))
    exact hpath.trans (mul_le_mul_of_nonneg_right hpathK (Real.exp_pos _).le)

#print axioms StableWeightedDefect.input_bound_of_labels
#print axioms stable_weightedDefect_rate_of_labels

end Hilbert16.OneRateLayers
