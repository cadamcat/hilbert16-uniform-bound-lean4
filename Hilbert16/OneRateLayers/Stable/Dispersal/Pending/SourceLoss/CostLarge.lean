import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.SourceLoss.CostLarge
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Eventual logarithmic losses of stable cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem eventually_poly_le_exp (C : ℝ) (P : ℕ) :
    ∀ᶠ y in atTop, C * (1 + y) ^ P ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ P * Real.exp (-(1 + y))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|C| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0] with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ P := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]; ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have key : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) ≤ Real.exp y := by
    have := hy
    rw [e1] at this
    have h3 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h3] at this
    have : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) * Real.exp y ≤
        1 * Real.exp y := mul_le_mul_of_nonneg_right this.le hexp.le
    rw [show (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) *
        Real.exp y = (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) by
      field_simp] at this
    linarith
  have h4 : C * (1 + y) ^ P ≤ |C| * (1 + y) ^ P := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
  have h5 : |C| * (1 + y) ^ P = (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) := by
    rw [show |C| * Real.exp 1 * ((1 + y) ^ P * Real.exp (-1)) =
      |C| * (1 + y) ^ P * (Real.exp 1 * Real.exp (-1)) by ring, ← Real.exp_add]; simp
  have h6 : (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) ≤
      (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- A numerical cut on the family's logarithms makes the current band scale have real part at
least one on its whole room: the retained buffer is `exp(f) / (1 + f)^p` and `p` is bounded by
the family's buffer exponent. Source: `02-flags.tex:602–630`; `04-calculus.tex:46–58`. -/
private theorem stable_current_scale_eventually_one
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) :
    ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ (H : RateThreshold m), (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
        ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
          z ∈ ((T.test i).geometry.room sign j).domain →
            H.Ready (T.test i).path z.re →
              1 ≤ (((T.test i).geometry.determination sign j).scale j z).re := by
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp 1 T.bufferBound)
  let L : ℝ := max y₀ 1
  refine ⟨⟨T.threshold.comparisons.map (fun e => (e.1, max e.2 L))⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    exact ⟨t, ht, rfl⟩
  · intro H hsub i sign j z hz hready
    obtain ⟨e, he_mem, he_eq⟩ := T.logarithm_comparisons j
    have he_in : (e.1, max e.2 L) ∈ H.comparisons :=
      hsub _ (List.mem_map.mpr ⟨e, he_mem, rfl⟩)
    have hready_e := hready (e.1, max e.2 L) he_in
    dsimp at hready_e
    rw [he_eq] at hready_e
    dsimp [RateExpression.eval] at hready_e
    have hL : L ≤ (T.test i).path.referenceLog j z.re := (le_max_right _ _).trans hready_e
    set f := (T.test i).path.referenceLog j z.re
    have hy0_le : y₀ ≤ f := (le_max_left _ _).trans hL
    have h1_le : 1 ≤ f := (le_max_right _ _).trans hL
    have hpoly : (1 : ℝ) * (1 + f) ^ T.bufferBound ≤ Real.exp f := hy₀ f hy0_le
    have hbase : 0 < 1 + f := by linarith
    have hone : 1 ≤ Real.exp f / (1 + f) ^ T.bufferBound :=
      (le_div_iff₀ (pow_pos hbase _)).2 hpoly
    have hden : (1 + f) ^ (T.test i).geometry.bufferPower ≤ (1 + f) ^ T.bufferBound :=
      pow_le_pow_right₀ (by linarith) (T.buffer_bound i)
    have hquot : Real.exp f / (1 + f) ^ T.bufferBound ≤
        Real.exp f / (1 + f) ^ (T.test i).geometry.bufferPower :=
      div_le_div_of_nonneg_left (Real.exp_pos f).le (pow_pos hbase _) hden
    have hret := (T.test i).geometry.retained_buffer sign j j z (le_refl j) hz
    have hret' : Real.exp f / (1 + f) ^ (T.test i).geometry.bufferPower ≤
        (((T.test i).geometry.determination sign j).scale j z).re := by
      simpa [f, FreePath.scale] using hret
    exact hone.trans (hquot.trans hret')

/-- The leading cost exceeds every fixed positive level after a family threshold.
Apply the proved leading comparison at δ and make the current real scale at least one.
Source: `07-regular.tex:518–524`; `04-calculus.tex:455–489`. -/
theorem stable_cost_large_eventually (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        stableLabelPrefix X C A word sign j α → j.val ≤ stableInverseIndex A →
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          1 ≤ δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ := by
  have _ := seed
  have _ := E'
  have _ := hE
  obtain ⟨Hone, hHone, hone⟩ := stable_current_scale_eventually_one T
  obtain ⟨Km, Hm, hHm, hsmall⟩ :=
    stable_prefix_lead_modulus_small X C hC A word R' T hrooms δ hδ
  refine ⟨Km, ⟨Hm.comparisons ++ Hone.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact hHm e h
    · exact hHone e h
  · intro K H hK hH i sign j α hlab hprefix hσ z hz hready
    have _ := α
    have _ := hlab
    have hscale_le :=
      hsmall K H hK (fun e he => hH e (List.mem_append.mpr (Or.inl he))) i sign j z
        hprefix.2.2 hσ hz hready
    have hscale_ge :=
      hone H (fun e he => hH e (List.mem_append.mpr (Or.inr he))) i sign j z hz hready
    exact hscale_ge.trans hscale_le

end Hilbert16.OneRateLayers
