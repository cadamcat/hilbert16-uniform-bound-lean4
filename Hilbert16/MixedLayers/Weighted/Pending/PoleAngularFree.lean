import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BandScalePhase
import Hilbert16.MixedLayers.Weighted.Pending.EnteringHeight
import Hilbert16.MixedLayers.Weighted.Pending.FreeRuleEnteringRate
import Hilbert16.MixedLayers.Weighted.Pending.FringeHeight
import Hilbert16.MixedLayers.Weighted.Pending.LogSpeedScale
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-!
# Pole margins with a constant fixed before the test bounds
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The common lower bound of the imaginary part of a retained ratio of the right shape, at one
ready point. -/
private theorem freeShapePoint {E : FlagChartExtension D} {box : Set (ComplexSpace n)} {kb j : Fin m}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) {sign : Bool} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) {V : ℂ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hU : ∃ U : ℂ, V = flagScales E (T.input z) kb * U ∧ c₁ ≤ ‖U‖ ∧ ‖U‖ ≤ c₁⁻¹ ∧
      |Complex.arg U| ≤ 1 / 16 * |z.im| * T.path.rate kb z.re)
    (hZ : 1 ≤ ((T.geometry.determination sign j).scale kb z).re ∧ 1 ≤ T.path.rate kb z.re ∧
      |z.im| * T.path.rate kb z.re / 2 ≤
        |Complex.arg ((T.geometry.determination sign j).scale kb z)|) :
    c₁ * (|z.im| * T.path.rate kb z.re / (2 * Real.pi)) ≤ |V.im| ∧ -(‖V‖ / 4) ≤ V.re ∧
      c₁ * ((T.geometry.determination sign j).scale kb z).re ≤ ‖V‖ := by
  obtain ⟨U, hV, hU1, -, hUarg⟩ := hU
  obtain ⟨hZre, hrate, hZarg⟩ := hZ
  have hscale := flagScales_input_eq_scale E T hz (hT.2.1 sign j z hz) kb
  rw [hscale] at hV
  set Z := (T.geometry.determination sign j).scale kb z
  have hφ : 0 ≤ |z.im| * T.path.rate kb z.re :=
    mul_nonneg (abs_nonneg _) (by linarith)
  have hZ1 : 1 ≤ ‖Z‖ := hZre.trans (Complex.re_le_norm Z)
  have hUarg' : |Complex.arg U| ≤ |z.im| * T.path.rate kb z.re / 16 := by linarith
  subst hV
  refine ⟨im_mul_lower hZ1 (by linarith) hU1 hc₁.le hφ hZarg hUarg',
    re_mul_lower_quarter (by linarith) hφ hZarg hUarg', ?_⟩
  rw [norm_mul]
  calc c₁ * Z.re ≤ ‖U‖ * ‖Z‖ := mul_le_mul hU1 (Complex.re_le_norm Z) (by linarith) (norm_nonneg _)
    _ = ‖Z‖ * ‖U‖ := mul_comm _ _

/-- The lattice constant of a free-rule margin. -/
private def freeMarginConstant (L : PositivePoleLattices) (c₁ : ℝ) : ℝ :=
  (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * (c₁ / (2 * Real.pi))

private theorem freeMarginConstant_pos (L : PositivePoleLattices) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    0 < freeMarginConstant L c₁ := by
  have : 0 ≤ ∑ i, (L.multiple i)⁻¹ :=
    Finset.sum_nonneg fun i _ => (inv_pos.mpr (L.multiple_positive i)).le
  unfold freeMarginConstant
  have := Real.pi_pos
  positivity

private theorem freeMarginConstant_im (L : PositivePoleLattices) {c₁ φ : ℝ} {V : ℂ} (hc₁ : 0 < c₁)
    (h : c₁ * (φ / (2 * Real.pi)) ≤ |V.im|) :
    freeMarginConstant L c₁ * φ ≤ (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * |V.im| := by
  have : 0 ≤ ∑ i, (L.multiple i)⁻¹ :=
    Finset.sum_nonneg fun i _ => (inv_pos.mpr (L.multiple_positive i)).le
  have hpos : 0 ≤ (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ := by positivity
  unfold freeMarginConstant
  calc (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * (c₁ / (2 * Real.pi)) * φ =
      (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * (c₁ * (φ / (2 * Real.pi))) := by ring
    _ ≤ _ := by gcongr

/-- The margin and its logarithm at one point, from the imaginary lower bound. -/
private theorem freeMarginPoint (L : PositivePoleLattices) {V : ℂ} {A φ Λ : ℝ} (hA : 0 < A)
    (hΛ : 0 < Λ) (hφ : 1 ≤ 2 * φ * Λ) (him : A * φ ≤ (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * |V.im|) :
    0 < min 1 (A * φ) ∧ min 1 (A * φ) ≤ 1 ∧ L.Separated V (min 1 (A * φ)) ∧
      Real.log (min 1 (A * φ))⁻¹ ≤ |Real.log A| + Real.log 2 + Real.log (2 + Λ) := by
  have hφpos : 0 < φ := by
    by_contra h; push_neg at h; nlinarith
  refine ⟨lt_min one_pos (by positivity), min_le_left _ _, ?_, log_inv_min_le hA hΛ hφ⟩
  exact L.separated_of_im V _ ((min_le_right _ _).trans him)

/-- Pole margins with the entering exceptional constant fixed first, for a retained ratio of the right
shape. The bound of the reference background after the common start is a premise of the free-rule
entering bound and is not implied by the other hypotheses. The constant is `|log A| + log 2 + Ce + 1`,
where `A` is the lattice constant of the shape and `Ce` the free-rule constant.
Source: `08-mixed.tex:129–140,595–613`; `02-flags.tex:793–836`. -/
private theorem poleAngular_of_ratioShape_free_of_background {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {kb j : Fin m} (hj : 0 < j.val) (hjk : j ≤ kb)
    {V : ComplexSpace (n + k) → ℂ} {w : ℝ} (hV : RetainedRatioShape E box kb j V w)
    (L : PositivePoleLattices) :
    ∃ Ka : ℝ, 0 ≤ Ka ∧
      ∀ (W : PacketRequest m n k b), 2 + w ≤ W.minimumSideWeight →
      ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (floor : ℝ),
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
          ∀ T : PacketTest F n b W, ChartControlledTest E box M pw εm T →
            (∀ (u : ℝ) (l : Fin m), T.geometry.commonStart < u →
              |T.path.referenceBackground u l| ≤ M) →
            FollowsFreeRules T.path → -floor ≤ T.path.anchor →
            (∀ (sign : Bool) (i : Fin m), 0 < i.val → T.path.anchor - floor ≤ (T.geometry.room sign i).start) →
            ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            ChartTestRooms E T →
              ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧ L.Separated (V (T.input z)) delta ∧
                Real.log delta⁻¹ ≤ Ka * ((T.geometry.determination sign j).scale j z).re +
                  Ka * T.path.enteringExceptional j ∧
                (z ∈ (T.geometry.room sign j).fringe →
                  Real.log delta⁻¹ ≤ Ka * ((T.geometry.determination sign j).scale j z).re) := by
  obtain ⟨c₁, hc₁, hshape⟩ := hV
  obtain ⟨Ce, hCe, hfree⟩ := freeRules_log_enteringRate_le (F := F) (b := b) j hj
  set A := freeMarginConstant L c₁ with hAdef
  have hA := freeMarginConstant_pos L hc₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKab : 0 ≤ |Real.log A| + Real.log 2 := by linarith [abs_nonneg (Real.log A)]
  refine ⟨|Real.log A| + Real.log 2 + Ce + 1, by linarith [abs_nonneg (Real.log A)], fun W hW M pw εm floor => ?_⟩
  obtain ⟨HV, hHV, hV'⟩ := hshape W hW M pw εm (1 / 16) (by norm_num)
  obtain ⟨H1, hH1, h1⟩ := bandScale_phase j kb hjk W M pw εm 1
  obtain ⟨H1', hH1', h1'⟩ := bandScale_phase j j le_rfl W M pw εm 1
  obtain ⟨H2, hH2, h2⟩ := entering_height_lower j hj W M pw εm
  obtain ⟨H3, hH3, h3⟩ := fringe_height_lower j W M pw εm
  obtain ⟨H4, hH4, h4⟩ := log_rate_le_scale j W M pw εm 1 one_pos
  obtain ⟨Hf, hHf, hf⟩ := hfree W M pw εm floor
  refine ⟨thresholdJoin HV (thresholdJoin H1 (thresholdJoin H1' (thresholdJoin H2
      (thresholdJoin H3 (thresholdJoin H4 Hf))))), thresholdJoin_comparisons hHV
    (thresholdJoin_comparisons hH1 (thresholdJoin_comparisons hH1'
      (thresholdJoin_comparisons hH2 (thresholdJoin_comparisons hH3
        (thresholdJoin_comparisons hH4 hHf))))), ?_⟩
  intro T hT hbgM hFR hanchor hstartF sign z hz hready hrooms
  have hc := hT.testControls
  simp only [ready_thresholdJoin] at hready
  obtain ⟨rV, r1, r1', r2, r3, r4, rf⟩ := hready
  have hZ := h1 T hc sign z hz r1
  have hZj := h1' T hc sign z hz r1'
  obtain ⟨him, -, -⟩ := freeShapePoint hT hz hc₁ (hV' T hT sign z hz rV hrooms) hZ
  set φ := |z.im| * T.path.rate kb z.re
  set p : Fin m := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  have hent := h2 T hc sign z hz r2
  have hrate1 := hZ.2.1
  have hφp : 1 ≤ 2 * φ * T.path.rate p z.re := by
    have : |z.im| ≤ φ := le_mul_of_one_le_right (abs_nonneg _) hrate1
    have hrp : 0 ≤ T.path.rate p z.re := by
      by_contra hneg; push_neg at hneg; nlinarith [abs_nonneg z.im]
    nlinarith
  have hratep : 0 < T.path.rate p z.re := by
    by_contra hneg; push_neg at hneg; nlinarith [abs_nonneg z.im, hφp]
  obtain ⟨hδ0, hδ1, hsep, hlog⟩ :=
    freeMarginPoint L hA hratep hφp (freeMarginConstant_im L hc₁ him)
  have hfp : Real.log (2 + T.path.rate p z.re) ≤
      Ce * T.path.enteringExceptional j + ((T.geometry.determination sign j).scale j z).re :=
    hf T hc hFR hanchor hbgM hstartF sign z hz rf
  have hReZ : 1 ≤ ((T.geometry.determination sign j).scale j z).re := hZj.1
  have hE := enteringExceptional_nonneg T.path j
  refine ⟨min 1 (A * φ), hδ0, hδ1, hsep, ?_, ?_⟩
  · set R := ((T.geometry.determination sign j).scale j z).re
    set Ej := T.path.enteringExceptional j
    have hcR : |Real.log A| + Real.log 2 ≤ (|Real.log A| + Real.log 2) * R := by
      nlinarith
    have hCeR : 0 ≤ Ce * R := mul_nonneg hCe (by linarith)
    have hCeE : Ce * Ej ≤ (|Real.log A| + Real.log 2 + Ce + 1) * Ej :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Real.log A)]) hE
    linarith
  · intro hfr
    have hfh := h3 T hc sign z hfr r3
    have hφj : 1 ≤ 2 * φ * T.path.rate j z.re := by
      have : |z.im| ≤ φ := le_mul_of_one_le_right (abs_nonneg _) hrate1
      have hrj : 0 ≤ T.path.rate j z.re := by
        by_contra hneg; push_neg at hneg; nlinarith [abs_nonneg z.im]
      nlinarith
    have hratej : 0 < T.path.rate j z.re := by
      by_contra hneg; push_neg at hneg; nlinarith [abs_nonneg z.im, hφj]
    have hlogj := log_inv_min_le hA hratej hφj
    have h4' := h4 T hc sign z hz r4
    set R := ((T.geometry.determination sign j).scale j z).re
    have hcR : |Real.log A| + Real.log 2 ≤ (|Real.log A| + Real.log 2) * R := by
      nlinarith
    have hCeR : 0 ≤ Ce * R := mul_nonneg hCe (by linarith)
    linarith

/-- Pole margins with the permitted band loss and the entering exceptional constant, with the constant chosen
before the request, the test bounds and the floor of the anchor, for tests with the chart rooms of a request whose
side weight exceeds `2 + w`, whose path follows the free-node rules and whose anchor and room starts are bounded below. Source: `08-mixed.tex:129–140,595–613`;
`02-flags.tex:627–633,793–836`. -/
theorem poleAngular_of_ratioShape_free {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {kb j : Fin m} (hj : 0 < j.val) (hjk : j ≤ kb) {V : ComplexSpace (n + k) → ℂ}
    {w : ℝ} (hV : RetainedRatioShape E box kb j V w) (L : PositivePoleLattices) :
    ∃ Ka : ℝ, 0 ≤ Ka ∧
      ∀ (W : PacketRequest m n k b), 2 + w ≤ W.minimumSideWeight →
      ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (floor : ℝ),
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
          ∀ T : PacketTest F n b W, ChartControlledTest E box M pw εm T →
            FollowsFreeRules T.path → -floor ≤ T.path.anchor →
            (∀ (sign : Bool) (i : Fin m), 0 < i.val → T.path.anchor - floor ≤ (T.geometry.room sign i).start) →
            ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            ChartTestRooms E T →
              ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧ L.Separated (V (T.input z)) delta ∧
                Real.log delta⁻¹ ≤ Ka * ((T.geometry.determination sign j).scale j z).re +
                  Ka * T.path.enteringExceptional j ∧
                (z ∈ (T.geometry.room sign j).fringe →
                  Real.log delta⁻¹ ≤ Ka * ((T.geometry.determination sign j).scale j z).re) := by
  obtain ⟨Ka, hKa, hmargin⟩ := poleAngular_of_ratioShape_free_of_background hj hjk hV L
  refine ⟨Ka, hKa, fun W hW M pw εm floor => ?_⟩
  obtain ⟨H, hH, hHmargin⟩ := hmargin W hW M pw εm floor
  exact ⟨H, hH, fun T hT => hHmargin T hT hT.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Hilbert16.MixedLayers
