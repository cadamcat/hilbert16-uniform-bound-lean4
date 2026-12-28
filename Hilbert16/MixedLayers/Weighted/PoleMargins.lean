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
import Hilbert16.MixedLayers.Weighted.Pending.ErrorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FringeHeight
import Hilbert16.MixedLayers.Weighted.Pending.LogSpeedScale
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-!
# Pole margins of a retained clock ratio on the meromorphic bands

On a band `j ≥ 1` up to the bin node `k`, a retained ratio of the shape `Z_k · U` (bounded factor `U`
with argument small against the angular phase `|Im z| Λ_k`) is separated from every fixed real pole
lattice in positive multiples by its imaginary part, which is at least a fixed multiple of
`|Im z| Λ_k ≥ 1/(2Λ_{j-1})`. The logarithm of the margin is therefore at most a constant plus
`log(2 + Λ_{j-1})`, which the entering speed bound places within the permitted band growth; on the
fringe it is at most a constant plus `log(2 + Λ_j) = o(Re Z_j)`. The same shape keeps the inverse ratio
small and away from the negative real direction.
Source: `08-mixed.tex:129–140,579–613`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ## Elementary estimates -/

theorem im_mul_eq_norm_mul_sin (Z U : ℂ) :
    (Z * U).im = ‖Z‖ * ‖U‖ * Real.sin (Complex.arg Z + Complex.arg U) := by
  rw [Real.sin_add, Complex.mul_im, ← Complex.norm_mul_cos_arg Z, ← Complex.norm_mul_sin_arg Z,
    ← Complex.norm_mul_cos_arg U, ← Complex.norm_mul_sin_arg U]
  ring

theorem re_mul_eq_norm_mul_cos (Z U : ℂ) :
    (Z * U).re = ‖Z‖ * ‖U‖ * Real.cos (Complex.arg Z + Complex.arg U) := by
  rw [Real.cos_add, Complex.mul_re, ← Complex.norm_mul_cos_arg Z, ← Complex.norm_mul_sin_arg Z,
    ← Complex.norm_mul_cos_arg U, ← Complex.norm_mul_sin_arg U]
  ring

/-- The sum of a scale argument in the right half plane and a factor argument small against it.
Source: `08-mixed.tex:599–606`. -/
theorem arg_sum_bounds {a c φ : ℝ} (ha : |a| < Real.pi / 2) (hφa : φ / 2 ≤ |a|) (hφ : 0 ≤ φ)
    (hc : |c| ≤ φ / 16) :
    φ / 4 ≤ |a + c| ∧ |a + c| ≤ 9 * Real.pi / 16 ∧ φ < Real.pi := by
  have hpi := Real.pi_pos
  have h1 : |a| - |c| ≤ |a + c| := by
    have := abs_sub_abs_le_abs_sub a (-c)
    simpa [abs_neg, sub_neg_eq_add] using this
  have h2 : |a + c| ≤ |a| + |c| := abs_add_le a c
  refine ⟨by linarith, by linarith, by linarith⟩

/-- A lower bound for the sine on the range of `arg_sum_bounds`. -/
theorem abs_sin_ge_of_bounds {s φ : ℝ} (hφ : 0 ≤ φ) (hφpi : φ < Real.pi) (hs1 : φ / 4 ≤ |s|)
    (hs2 : |s| ≤ 9 * Real.pi / 16) : φ / (2 * Real.pi) ≤ |Real.sin s| := by
  have hpi := Real.pi_pos
  have habs : |Real.sin s| = Real.sin |s| := by
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h ▸ hs2]))]
    · have hs' : -s ≤ Real.pi := by have := abs_of_neg h ▸ hs2; linarith
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : (0:ℝ) ≤ -s) hs'
      rw [Real.sin_neg] at hnn
      rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]
  rw [habs]
  have hgoal : 2 / Real.pi * (φ / 4) = φ / (2 * Real.pi) := by field_simp; ring
  rcases le_or_gt |s| (Real.pi / 2) with h | h
  · calc φ / (2 * Real.pi) = 2 / Real.pi * (φ / 4) := hgoal.symm
      _ ≤ 2 / Real.pi * |s| := by gcongr
      _ ≤ Real.sin |s| := Real.mul_le_sin (abs_nonneg s) h
  · have hrefl : Real.sin |s| = Real.sin (Real.pi - |s|) := (Real.sin_pi_sub _).symm
    have hle : 2 / Real.pi * (Real.pi - |s|) ≤ Real.sin (Real.pi - |s|) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have h78 : 2 / Real.pi * (7 * Real.pi / 16) ≤ 2 / Real.pi * (Real.pi - |s|) := by
      gcongr; linarith
    have h78' : 2 / Real.pi * (7 * Real.pi / 16) = 7 / 8 := by field_simp; ring
    have hsmall : φ / (2 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [hrefl]; linarith

/-- The cosine is at least `-1/2` on the range of `arg_sum_bounds`. -/
theorem cos_ge_of_bounds {s : ℝ} (hs : |s| ≤ 9 * Real.pi / 16) : -(1 / 2) ≤ Real.cos s := by
  have hpi := Real.pi_pos
  rw [← Real.cos_abs]
  have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [← h23]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith) (by linarith)

/-- On the range of `arg_sum_bounds` the cosine is at least `-1/4`:
`cos (9π/16) = -sin (π/16) ≥ -π/16 ≥ -1/4`. -/
theorem cos_ge_quarter_of_bounds {s : ℝ} (hs : |s| ≤ 9 * Real.pi / 16) : -(1 / 4) ≤ Real.cos s := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  rw [← Real.cos_abs]
  have h916 : Real.cos (9 * Real.pi / 16) = -Real.sin (Real.pi / 16) := by
    have : 9 * Real.pi / 16 = Real.pi / 16 + Real.pi / 2 := by ring
    rw [this, Real.cos_add_pi_div_two]
  have hsin : Real.sin (Real.pi / 16) ≤ Real.pi / 16 := Real.sin_le (by positivity)
  have hmono : Real.cos (9 * Real.pi / 16) ≤ Real.cos |s| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith) hs
  linarith

/-- The imaginary part of a product of a scale in the right half plane and a factor with small
argument. Source: `08-mixed.tex:599–606`. -/
theorem im_mul_lower {Z U : ℂ} {c φ : ℝ} (hZ1 : 1 ≤ ‖Z‖) (hZre : 0 < Z.re) (hU : c ≤ ‖U‖)
    (hc : 0 ≤ c) (hφ : 0 ≤ φ) (hZarg : φ / 2 ≤ |Complex.arg Z|) (hUarg : |Complex.arg U| ≤ φ / 16) :
    c * (φ / (2 * Real.pi)) ≤ |(Z * U).im| := by
  have ha : |Complex.arg Z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZre)
  obtain ⟨h1, h2, h3⟩ := arg_sum_bounds ha hZarg hφ hUarg
  have hs := abs_sin_ge_of_bounds hφ h3 h1 h2
  rw [im_mul_eq_norm_mul_sin, abs_mul, abs_mul, abs_norm, abs_norm]
  have hpos : 0 ≤ φ / (2 * Real.pi) := by positivity
  calc c * (φ / (2 * Real.pi)) ≤ ‖U‖ * |Real.sin (Complex.arg Z + Complex.arg U)| :=
        mul_le_mul hU hs hpos (norm_nonneg _)
    _ = 1 * ‖U‖ * |Real.sin (Complex.arg Z + Complex.arg U)| := by ring
    _ ≤ ‖Z‖ * ‖U‖ * |Real.sin (Complex.arg Z + Complex.arg U)| := by gcongr

/-- The real part of the same product is at least minus half its norm.
Source: `08-mixed.tex:544–548`. -/
theorem re_mul_lower {Z U : ℂ} {φ : ℝ} (hZre : 0 < Z.re) (hφ : 0 ≤ φ)
    (hZarg : φ / 2 ≤ |Complex.arg Z|) (hUarg : |Complex.arg U| ≤ φ / 16) :
    -(‖Z * U‖ / 2) ≤ (Z * U).re := by
  have ha : |Complex.arg Z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZre)
  obtain ⟨-, h2, -⟩ := arg_sum_bounds ha hZarg hφ hUarg
  have hcos := cos_ge_of_bounds h2
  rw [re_mul_eq_norm_mul_cos, norm_mul]
  have : 0 ≤ ‖Z‖ * ‖U‖ := by positivity
  nlinarith

/-- The real part of the same product is at least minus a quarter of its norm.
Source: `08-mixed.tex:544–548`. -/
theorem re_mul_lower_quarter {Z U : ℂ} {φ : ℝ} (hZre : 0 < Z.re) (hφ : 0 ≤ φ)
    (hZarg : φ / 2 ≤ |Complex.arg Z|) (hUarg : |Complex.arg U| ≤ φ / 16) :
    -(‖Z * U‖ / 4) ≤ (Z * U).re := by
  have ha : |Complex.arg Z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZre)
  obtain ⟨-, h2, -⟩ := arg_sum_bounds ha hZarg hφ hUarg
  have hcos := cos_ge_quarter_of_bounds h2
  rw [re_mul_eq_norm_mul_cos, norm_mul]
  have : 0 ≤ ‖Z‖ * ‖U‖ := by positivity
  nlinarith

/-- A complex number is separated from a real lattice list by a fixed fraction of its imaginary part.
Source: `08-mixed.tex:595–596`. -/
theorem PositivePoleLattices.separated_of_im (L : PositivePoleLattices) (w : ℂ) (delta : ℝ)
    (h : delta ≤ (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * |w.im|) : L.Separated w delta := by
  intro i q
  have hmi := L.multiple_positive i
  have hS : (L.multiple i)⁻¹ ≤ 1 + ∑ i, (L.multiple i)⁻¹ := by
    have hsum : (L.multiple i)⁻¹ ≤ ∑ i, (L.multiple i)⁻¹ :=
      Finset.single_le_sum (f := fun i => (L.multiple i)⁻¹)
        (fun i _ => (inv_pos.mpr (L.multiple_positive i)).le) (Finset.mem_univ i)
    linarith
  have hm0 : (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ ≤ L.multiple i := by
    rw [inv_le_comm₀ (by linarith [inv_pos.mpr hmi]) hmi]; exact hS
  have him : |(((L.multiple i : ℂ) * w) - ((L.offset i + L.period i * q : ℝ) : ℂ)).im| =
      L.multiple i * |w.im| := by
    simp [Complex.mul_im, abs_mul, abs_of_pos hmi]
  calc delta ≤ (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * |w.im| := h
    _ ≤ L.multiple i * |w.im| := by gcongr
    _ = _ := him.symm
    _ ≤ _ := Complex.abs_im_le_norm _

/-- The logarithm of the margin `min 1 (A φ)` when `φ ≥ 1/(2Λ)`. -/
theorem log_inv_min_le {A φ Λ : ℝ} (hA : 0 < A) (hΛ : 0 < Λ) (hφ : 1 ≤ 2 * φ * Λ) :
    Real.log (min 1 (A * φ))⁻¹ ≤ |Real.log A| + Real.log 2 + Real.log (2 + Λ) := by
  have hφpos : 0 < φ := by
    by_contra h; push_neg at h; nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogΛ : 0 ≤ Real.log (2 + Λ) := Real.log_nonneg (by linarith)
  rcases le_total 1 (A * φ) with h | h
  · rw [min_eq_left h, inv_one, Real.log_one]; positivity
  · rw [min_eq_right h, Real.log_inv, Real.log_mul hA.ne' hφpos.ne']
    have hφ' : Real.log (1 / (2 * Λ)) ≤ Real.log φ := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hΛ.ne'] at hφ'
    have hΛ2 : Real.log Λ ≤ Real.log (2 + Λ) := Real.log_le_log hΛ (by linarith)
    have := neg_abs_le (Real.log A)
    linarith

theorem enteringExceptional_nonneg (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      exact Real.log_nonneg (by linarith [P.uncapped_positive _ x hx])
  · exact le_refl 0

/-! ## Pole margins -/

/-- The common lower bound of the imaginary part of a retained ratio of the right shape, at one
ready point. -/
private theorem shape_point {E : FlagChartExtension D} {box : Set (ComplexSpace n)} {kb j : Fin m}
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

/-- The margin and its logarithm at one point, from the imaginary lower bound. -/
private theorem margin_point (L : PositivePoleLattices) {V : ℂ} {A φ Λ : ℝ} (hA : 0 < A)
    (hΛ : 0 < Λ) (hφ : 1 ≤ 2 * φ * Λ) (him : A * φ ≤ (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * |V.im|) :
    0 < min 1 (A * φ) ∧ min 1 (A * φ) ≤ 1 ∧ L.Separated V (min 1 (A * φ)) ∧
      Real.log (min 1 (A * φ))⁻¹ ≤ |Real.log A| + Real.log 2 + Real.log (2 + Λ) := by
  have hφpos : 0 < φ := by
    by_contra h; push_neg at h; nlinarith
  refine ⟨lt_min one_pos (by positivity), min_le_left _ _, ?_, log_inv_min_le hA hΛ hφ⟩
  exact L.separated_of_im V _ ((min_le_right _ _).trans him)

/-- The lattice constant of a margin. -/
private def marginConstant (L : PositivePoleLattices) (c₁ : ℝ) : ℝ :=
  (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * (c₁ / (2 * Real.pi))

private theorem marginConstant_pos (L : PositivePoleLattices) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    0 < marginConstant L c₁ := by
  have : 0 ≤ ∑ i, (L.multiple i)⁻¹ :=
    Finset.sum_nonneg fun i _ => (inv_pos.mpr (L.multiple_positive i)).le
  unfold marginConstant
  have := Real.pi_pos
  positivity

private theorem marginConstant_im (L : PositivePoleLattices) {c₁ φ : ℝ} {V : ℂ} (hc₁ : 0 < c₁)
    (h : c₁ * (φ / (2 * Real.pi)) ≤ |V.im|) :
    marginConstant L c₁ * φ ≤ (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * |V.im| := by
  have : 0 ≤ ∑ i, (L.multiple i)⁻¹ :=
    Finset.sum_nonneg fun i _ => (inv_pos.mpr (L.multiple_positive i)).le
  have hpos : 0 ≤ (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ := by positivity
  unfold marginConstant
  calc (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * (c₁ / (2 * Real.pi)) * φ =
      (1 + ∑ i, (L.multiple i)⁻¹)⁻¹ * (c₁ * (φ / (2 * Real.pi))) := by ring
    _ ≤ _ := by gcongr

/-- Pole margins with the permitted band loss, and without the entering constant on the fringe, for a
retained ratio of the right shape. This is the angular form of the pole field of a weighted chart.
Source: `08-mixed.tex:129–140,595–613`; `02-flags.tex:627–633`. -/
theorem poleAngular_of_ratioShape {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {kb j : Fin m} (hj : 0 < j.val) (hjk : j ≤ kb) {V : ComplexSpace (n + k) → ℂ}
    {w : ℝ} (hV : RetainedRatioShape E box kb j V w) (L : PositivePoleLattices)
    (W : PacketRequest m n k b) (hW : 2 + w ≤ W.minimumSideWeight) (M : ℝ) (pw : ℕ)
    (εm : VanishingModulus) :
    ∃ (Ka : ℝ) (H : RateThreshold m), 0 ≤ Ka ∧ (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, ChartControlledTest E box M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re → ChartTestRooms E T →
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧ L.Separated (V (T.input z)) delta ∧
          Real.log delta⁻¹ ≤ Ka * ((T.geometry.determination sign j).scale j z).re +
            Ka * T.path.enteringExceptional j ∧
          (z ∈ (T.geometry.room sign j).fringe →
            Real.log delta⁻¹ ≤ Ka * ((T.geometry.determination sign j).scale j z).re) := by
  obtain ⟨c₁, hc₁, hshape⟩ := hV
  obtain ⟨HV, hHV, hV⟩ := hshape W hW M pw εm (1 / 16) (by norm_num)
  obtain ⟨H1, hH1, h1⟩ := bandScale_phase j kb hjk W M pw εm 1
  obtain ⟨H1', hH1', h1'⟩ := bandScale_phase j j le_rfl W M pw εm 1
  obtain ⟨H2, hH2, h2⟩ := entering_height_lower j hj W M pw εm
  obtain ⟨H3, hH3, h3⟩ := fringe_height_lower j W M pw εm
  obtain ⟨H4, hH4, h4⟩ := log_rate_le_scale j W M pw εm 1 one_pos
  obtain ⟨H5, hH5, h5⟩ := vanishingModulus_le_of_ready (F := F) (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) εm 1 one_pos
  set A := marginConstant L c₁ with hAdef
  have hA := marginConstant_pos L hc₁
  set Ka : ℝ := |Real.log A| + Real.log 2 + |M| + 1 with hKadef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Ka, thresholdJoin HV (thresholdJoin H1 (thresholdJoin H1' (thresholdJoin H2 (thresholdJoin H3 (thresholdJoin H4 H5))))), by positivity,
    thresholdJoin_comparisons hHV (thresholdJoin_comparisons hH1
      (thresholdJoin_comparisons hH1' (thresholdJoin_comparisons hH2
        (thresholdJoin_comparisons hH3 (thresholdJoin_comparisons hH4 hH5))))), ?_⟩
  intro T hT sign z hz hready hrooms
  have hc := hT.testControls
  simp only [ready_thresholdJoin] at hready
  obtain ⟨rV, r1, r1', r2, r3, r4, r5⟩ := hready
  have hZ := h1 T hc sign z hz r1
  have hZj := h1' T hc sign z hz r1'
  obtain ⟨him, -, -⟩ := shape_point hT hz hc₁ (hV T hT sign z hz rV hrooms) hZ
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
    margin_point L hA hratep hφp (marginConstant_im L hc₁ him)
  -- the entering speed bound
  have hstart : T.path.start < z.re := by
    have h0 := hz.1
    have := T.geometry.path_start
    have := T.geometry.common_start sign j
    linarith
  have hex := T.geometry.exceptional_speed_bound sign j hj z hz
  have herr : T.geometry.error.value z.re ≤ 1 := (hc.2.2.2 z.re (by
      have h0 := hz.1; rw [T.geometry.common_start sign j] at h0; exact h0.le)).trans
    (h5 T.path z.re hstart r5)
  have hE := enteringExceptional_nonneg T.path j
  have hReZ : 1 ≤ ((T.geometry.determination sign j).scale j z).re := hZj.1
  have hconst : T.geometry.constant * T.path.enteringExceptional j ≤
      |M| * T.path.enteringExceptional j :=
    mul_le_mul_of_nonneg_right (hc.1.trans (le_abs_self M)) hE
  have herrZ : T.geometry.error.value z.re * ((T.geometry.determination sign j).scale j z).re ≤
      ((T.geometry.determination sign j).scale j z).re := by
    have := T.geometry.error.nonnegative z.re
    nlinarith
  refine ⟨min 1 (A * φ), hδ0, hδ1, hsep, ?_, ?_⟩
  · have hlogp : Real.log (2 + T.path.rate p z.re) ≤
        |M| * T.path.enteringExceptional j + ((T.geometry.determination sign j).scale j z).re := by
      have : T.path.rate ⟨j.val - 1, by omega⟩ z.re = T.path.rate p z.re := rfl
      linarith
    have hKa0 : 0 ≤ |Real.log A| + Real.log 2 := by positivity
    set R := ((T.geometry.determination sign j).scale j z).re
    set Ej := T.path.enteringExceptional j
    have hcR : |Real.log A| + Real.log 2 ≤ (|Real.log A| + Real.log 2) * R := by
      simpa using mul_le_mul_of_nonneg_left hReZ hKa0
    have hR : 0 ≤ R := by linarith
    have hsplit : Ka * R + Ka * Ej =
        (|Real.log A| + Real.log 2) * R + R + |M| * Ej + (|M| * R + (|Real.log A| + Real.log 2 + 1) * Ej) := by
      rw [hKadef]; ring
    have hrest : 0 ≤ |M| * R + (|Real.log A| + Real.log 2 + 1) * Ej := by positivity
    rw [hsplit]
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
    have hKa0 : 0 ≤ |Real.log A| + Real.log 2 := by positivity
    set R := ((T.geometry.determination sign j).scale j z).re
    have hcR : |Real.log A| + Real.log 2 ≤ (|Real.log A| + Real.log 2) * R := by
      simpa using mul_le_mul_of_nonneg_left hReZ hKa0
    have hR : 0 ≤ R := by linarith
    have hsplit : Ka * R = (|Real.log A| + Real.log 2) * R + 1 * R + |M| * R := by
      rw [hKadef]; ring
    have hrest : 0 ≤ |M| * R := by positivity
    rw [hsplit]
    linarith

/-- Fringe pole margins below any fixed multiple of the band growth, up to a constant fixed first.
Source: `08-mixed.tex:609–613`; `02-flags.tex:627–633`. -/
theorem poleFringe_of_ratioShape {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {kb j : Fin m} (hjk : j ≤ kb) {V : ComplexSpace (n + k) → ℂ}
    {w : ℝ} (hV : RetainedRatioShape E box kb j V w) (L : PositivePoleLattices)
    (W : PacketRequest m n k b) (hW : 2 + w ≤ W.minimumSideWeight) (M : ℝ) (pw : ℕ)
    (εm : VanishingModulus) :
    ∃ Ka : ℝ, 0 ≤ Ka ∧ ∀ eps : ℝ, 0 < eps →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, ChartControlledTest E box M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).fringe → H.Ready T.path z.re → ChartTestRooms E T →
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧ L.Separated (V (T.input z)) delta ∧
          Real.log delta⁻¹ ≤ Ka + eps * ((T.geometry.determination sign j).scale j z).re := by
  obtain ⟨c₁, hc₁, hshape⟩ := hV
  set A := marginConstant L c₁ with hAdef
  have hA := marginConstant_pos L hc₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨|Real.log A| + Real.log 2, by positivity, fun eps heps => ?_⟩
  obtain ⟨HV, hHV, hV⟩ := hshape W hW M pw εm (1 / 16) (by norm_num)
  obtain ⟨H1, hH1, h1⟩ := bandScale_phase j kb hjk W M pw εm 1
  obtain ⟨H3, hH3, h3⟩ := fringe_height_lower j W M pw εm
  obtain ⟨H4, hH4, h4⟩ := log_rate_le_scale j W M pw εm eps heps
  refine ⟨thresholdJoin HV (thresholdJoin H1 (thresholdJoin H3 H4)), thresholdJoin_comparisons hHV
    (thresholdJoin_comparisons hH1 (thresholdJoin_comparisons hH3 hH4)), ?_⟩
  intro T hT sign z hfr hready hrooms
  have hz : z ∈ (T.geometry.room sign j).domain := hfr.1
  have hc := hT.testControls
  simp only [ready_thresholdJoin] at hready
  obtain ⟨rV, r1, r3, r4⟩ := hready
  have hZ := h1 T hc sign z hz r1
  obtain ⟨him, -, -⟩ := shape_point hT hz hc₁ (hV T hT sign z hz rV hrooms) hZ
  set φ := |z.im| * T.path.rate kb z.re
  have hfh := h3 T hc sign z hfr r3
  have hrate1 := hZ.2.1
  have hφj : 1 ≤ 2 * φ * T.path.rate j z.re := by
    have : |z.im| ≤ φ := le_mul_of_one_le_right (abs_nonneg _) hrate1
    have hrj : 0 ≤ T.path.rate j z.re := by
      by_contra hneg; push_neg at hneg; nlinarith [abs_nonneg z.im]
    nlinarith
  have hratej : 0 < T.path.rate j z.re := by
    by_contra hneg; push_neg at hneg; nlinarith [abs_nonneg z.im, hφj]
  obtain ⟨hδ0, hδ1, hsep, hlog⟩ := margin_point L hA hratej hφj (marginConstant_im L hc₁ him)
  have h4' := h4 T hc sign z hz r4
  exact ⟨_, hδ0, hδ1, hsep, by linarith⟩

/-- The inverse of a retained ratio of the right shape is small and away from the negative real
direction. Source: `08-mixed.tex:544–548,579–610`. -/
theorem poleSector_of_ratioShape {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {kb j : Fin m} (hjk : j ≤ kb) {V : ComplexSpace (n + k) → ℂ}
    {w : ℝ} (hV : RetainedRatioShape E box kb j V w) {r : ℝ} (hr : 0 < r)
    (W : PacketRequest m n k b) (hW : 2 + w ≤ W.minimumSideWeight) (M : ℝ) (pw : ℕ)
    (εm : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, ChartControlledTest E box M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re → ChartTestRooms E T →
        poleRatioSector r (V (T.input z)) := by
  obtain ⟨c₁, hc₁, hshape⟩ := hV
  obtain ⟨HV, hHV, hV⟩ := hshape W hW M pw εm (1 / 16) (by norm_num)
  obtain ⟨H1, hH1, h1⟩ := bandScale_phase j kb hjk W M pw εm (max 1 (1 / (c₁ * r)))
  refine ⟨thresholdJoin HV H1, thresholdJoin_comparisons hHV hH1, ?_⟩
  intro T hT sign z hz hready hrooms
  have hc := hT.testControls
  simp only [ready_thresholdJoin] at hready
  obtain ⟨rV, r1⟩ := hready
  have hZ := h1 T hc sign z hz r1
  have hZ' : 1 ≤ ((T.geometry.determination sign j).scale kb z).re ∧ 1 ≤ T.path.rate kb z.re ∧
      |z.im| * T.path.rate kb z.re / 2 ≤
        |Complex.arg ((T.geometry.determination sign j).scale kb z)| :=
    ⟨(le_max_left _ _).trans hZ.1, hZ.2.1, hZ.2.2⟩
  obtain ⟨-, hre, hnorm⟩ := shape_point hT hz hc₁ (hV T hT sign z hz rV hrooms) hZ'
  set w := V (T.input z)
  have hbig : 1 / r ≤ ‖w‖ := by
    have h2 : 1 / (c₁ * r) ≤ ((T.geometry.determination sign j).scale kb z).re :=
      (le_max_right _ _).trans hZ.1
    calc 1 / r = c₁ * (1 / (c₁ * r)) := by field_simp
      _ ≤ c₁ * ((T.geometry.determination sign j).scale kb z).re := by gcongr
      _ ≤ ‖w‖ := hnorm
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hbig
  have hw : w ≠ 0 := norm_pos_iff.mp hw0
  refine ⟨hw, ?_, ?_⟩
  · rw [norm_inv]
    rw [inv_le_comm₀ hw0 hr]
    simpa [one_div] using hbig
  · rw [Complex.inv_re, norm_inv, Complex.normSq_eq_norm_sq]
    have h2 : 0 < ‖w‖ ^ 2 := by positivity
    rw [le_div_iff₀ h2]
    have heq : -(‖w‖⁻¹ / 4) * ‖w‖ ^ 2 = -(‖w‖ / 4) := by field_simp
    linarith

/-- Pole margins below any fixed multiple of the cost of the band's source mechanism, up to a constant
fixed first, when the entering speed is negligible against that cost.
Source: `08-mixed.tex:595–613,651–662,707–727`. -/
theorem poleCost_of_ratioShape {E E' : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {kb j : Fin m} (hj : 0 < j.val) (hjk : j ≤ kb) {V : ComplexSpace (n + k) → ℂ}
    {w : ℝ} (hV : RetainedRatioShape E box kb j V w) {node : Fin m} {cos : Option (Fin m)}
    (hcost : EnteringSpeedCostControl E E' box j node cos) (L : PositivePoleLattices)
    (W : PacketRequest m n k b) (hW : 2 + w ≤ W.minimumSideWeight) (M : ℝ) (pw : ℕ)
    (εm : VanishingModulus) :
    ∃ Ka : ℝ, 0 ≤ Ka ∧ ∀ eps : ℝ, 0 < eps →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, ChartControlledTest E box M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re → ChartTestRooms E T →
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧ L.Separated (V (T.input z)) delta ∧
          Real.log delta⁻¹ ≤ Ka + eps * mechanismCost E' node cos (T.input z) := by
  obtain ⟨c₁, hc₁, hshape⟩ := hV
  obtain ⟨K₀, hK₀⟩ := hcost
  set A := marginConstant L c₁ with hAdef
  have hA := marginConstant_pos L hc₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨|Real.log A| + Real.log 2 + |K₀|, by positivity, fun eps heps => ?_⟩
  obtain ⟨HV, hHV, hV⟩ := hshape W hW M pw εm (1 / 16) (by norm_num)
  obtain ⟨H1, hH1, h1⟩ := bandScale_phase j kb hjk W M pw εm 1
  obtain ⟨H2, hH2, h2⟩ := entering_height_lower j hj W M pw εm
  obtain ⟨HC, hHC, hC⟩ := hK₀ W M pw εm eps heps
  refine ⟨thresholdJoin HV (thresholdJoin H1 (thresholdJoin H2 HC)), thresholdJoin_comparisons hHV
    (thresholdJoin_comparisons hH1 (thresholdJoin_comparisons hH2 hHC)), ?_⟩
  intro T hT sign z hz hready hrooms
  have hc := hT.testControls
  simp only [ready_thresholdJoin] at hready
  obtain ⟨rV, r1, r2, rC⟩ := hready
  have hZ := h1 T hc sign z hz r1
  obtain ⟨him, -, -⟩ := shape_point hT hz hc₁ (hV T hT sign z hz rV hrooms) hZ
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
  obtain ⟨hδ0, hδ1, hsep, hlog⟩ := margin_point L hA hratep hφp (marginConstant_im L hc₁ him)
  have hC' := hC T hT sign z hz rC
  have := le_abs_self K₀
  exact ⟨_, hδ0, hδ1, hsep, by linarith⟩

end Hilbert16.MixedLayers
