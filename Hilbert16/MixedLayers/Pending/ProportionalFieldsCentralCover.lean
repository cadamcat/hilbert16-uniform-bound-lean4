import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeadChild
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartPrimaryNorm
import Hilbert16.OneRateLayers.Pending.ClockSectorBounds
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedComparableChart

variable (X : MixedComparableChart G c₀ word A)

private lemma mixed_boxRoom_clock_bound :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ w ∈ X.boxRoom, ‖(X.baseData.clock 0).value w‖ ≤ K₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center X.radius
  have hK_compact : IsCompact Kset := isCompact_closedBall center X.radius
  have hK_nonempty : Kset.Nonempty :=
    ⟨center, Metric.mem_closedBall_self X.radius_pos.le⟩
  have hK_ord : Kset ⊆ X.baseData.ordinaryDomain := by
    intro w hw
    apply X.ball_inside
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hw).trans_lt (by nlinarith [X.radius_pos])
  have hK_dom : Kset ⊆ (X.baseData.clock 0).domain := by
    intro w hw
    have hord := hK_ord hw
    change w ∈ X.baseExtension.domain ∩ (X.baseData.clock 0).domain ∩
      (X.baseData.clock 1).domain ∩ ⋂ j, (X.baseData.bounded j).domain at hord
    exact hord.1.1.2
  have hcont : ContinuousOn (fun w => ‖(X.baseData.clock 0).value w‖) Kset :=
    ((X.baseData.clock 0).analytic.continuousOn.mono hK_dom).norm
  obtain ⟨w₀, hw₀, hmax⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
  refine ⟨max 1 ‖(X.baseData.clock 0).value w₀‖, by positivity, ?_⟩
  intro w hw
  have hwK : w ∈ Kset := Metric.ball_subset_closedBall hw.1.2
  exact (hmax hwK).trans (le_max_right _ _)

private lemma mixed_complexOrdinaryPart_input {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

/- Proof sketch. As `mixed_central_coverage` (Pending/MixedCoverage.lean) for an arbitrary request `W` whose side weight
dominates `2 + 4 ∑ |mixedRatioCoeff A l|` and tests whose ordinary values lie in the box room: `layerClock_sector`-type
argument for `L` (sector of the passage), `‖W/L - c₀‖ = ‖H‖/‖L‖` and `‖W - c₀ L‖ = ‖H‖ < Hb/2` (box room) against
`ratioRadius · Re L` for `Re L` large; ordinary part and coefficient point from the box room. -/
theorem central_cover : ∀ (W : PacketRequest m n k b), 2 + 4 * ∑ l, |mixedRatioCoeff A l| ≤ W.minimumSideWeight →
    ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus), ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ X.boxRoom) →
        ChartTestRooms (X.baseExtension.restrict X.radius X.radius_pos) T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j.val ≤ (mixedLeadNode A).val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ mixedCentralDomain X.passage (X.baseData.restrict X.radius X.radius_pos) := by
  intro W hW M p ε
  let i : Fin m := mixedLeadNode A
  let c : Space m := (mixedPrimary A).coefficient
  let α : ℝ := mixedLeadCoeff A
  have hα : 0 < α := mixedLeadCoeff_pos A
  have hlow : ∀ l, l < i → c l = 0 := (mixedPrimary A).positive_leading.choose_spec.2
  have hcoeff : clockCoefficients (A.clockExpression 0) = c := by
    have hr := (mixed_first_clock_primary A).choose_spec
    change clockCoefficients (A.clockExpression 0) = (mixedPrimary A).coefficient
    rw [hr]
    rfl
  have hαeq : α = c i := rfl
  have hratio : ∀ l, mixedRatioCoeff A l = if l = i then 0 else c l / c i := by
    intro l
    unfold mixedRatioCoeff
    rfl
  have hweight_eq : 2 + 4 * ∑ l, |mixedRatioCoeff A l| =
      2 + 4 * ∑ l, |if l = i then 0 else c l / c i| := by
    congr 2
  obtain ⟨H₁, hH₁, hdom⟩ := chart_primary_dominance c i hα hlow M p ε
  obtain ⟨K₀, hK₀nn, hK₀⟩ := X.mixed_boxRoom_clock_bound
  obtain ⟨T₀, hT₀, hsector⟩ := clockSector_of_bounds (α / 2)
    ((∑ l, |c l|) * Real.exp 1) K₀
    (max X.passage.threshold (X.baseRooms.detuningBound / (2 * X.passage.ratioRadius)))
    X.passage.slope p (half_pos hα)
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, ε.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds zero_lt_one))
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m :=
    ⟨H₁.comparisons ++ (.logarithm i, T₀) ::
      (.logarithm last, Real.exp u₁) :: allGapComparisons m 0⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_append, List.mem_cons] at he
    rcases he with he₁ | rfl | rfl | he_gap
    · exact hH₁ e he₁
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
    · obtain ⟨a', b', hab, rfl⟩ := mem_allGapComparisons.mp he_gap
      exact Or.inr ⟨a', b', hab, rfl⟩
  intro T hbox hrooms hM hp_buf hp_poly herr sign j z hj hz hr
  have hji : j ≤ i := Fin.le_def.mpr hj
  have hside : 2 + 4 * ∑ l, |if l = i then 0 else c l / c i| ≤ T.geometry.sideWeight := by
    rw [← hweight_eq]
    exact hW.trans T.side_weight_guard
  have hdom' := hdom X.extension T hrooms hside hM hp_buf hp_poly herr sign j z hji hz
    (fun e he => hr e (List.mem_append_left _ he))
  have hbg : ∀ l, (T.geometry.determination sign j).background z l =
      X.extension.background (T.ordinary.value z) l := hrooms.1 sign j z hz
  have hstart : T.path.start < z.re := by
    have h1 := hz.1
    rw [T.geometry.common_start] at h1
    exact lt_of_le_of_lt T.geometry.path_start h1
  have hlast : T.path.smallestNode = last := by
    apply Fin.ext
    have h := T.path.smallest_last
    simp only [last]
    omega
  have hu₁_le : u₁ ≤ z.re := by
    have h₂ := hr (.logarithm last, Real.exp u₁) (by simp [H])
    change Real.exp u₁ ≤ T.path.referenceLog last z.re at h₂
    rw [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h₂
    exact h₂
  have herr_one : T.geometry.error.value z.re ≤ 1 := (herr z.re).trans (hu₁ z.re hu₁_le)
  have hgap : ∀ l, i < l → T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re := by
    intro l hil
    have hmem : (gapExpression i l, (0 : ℝ)) ∈ allGapComparisons m 0 :=
      mem_allGapComparisons.mpr ⟨i, l, hil, rfl⟩
    have hgap' := hr (gapExpression i l, 0) (by simp [H, hmem])
    change 0 ≤ T.path.referenceLog i z.re + -1 * T.path.referenceLog l z.re at hgap'
    linarith
  set Z := fun l => (T.geometry.determination sign j).scale l z
  have hscale : ∀ l, flagScales X.extension (T.input z) l = Z l := by
    intro l
    exact flagScales_input_eq_scale X.extension T hz (hrooms.1 sign j z hz) l
  have hsum_norm : ‖∑ l, (c l : ℂ) * Z l‖ ≤
      (∑ l, |c l|) * Real.exp 1 * Real.exp (T.path.referenceLog i z.re) := by
    have h := chart_primary_norm_le c i hlow T hji hz herr_one hgap
    simpa [Z, FreePath.scale] using h
  set Y : MixedChartData A X.extension := X.data
  set w : ComplexSpace n := T.ordinary.value z
  set q : ℂ × ℂ := (Y.point (T.input z)).1
  set L : ℂ := q.1
  set V : ℂ := q.2
  set det : ℂ := mixedDetuning Y c₀ w
  have hwOrd : complexOrdinaryPart (T.input z) = w := by
    simpa [w] using mixed_complexOrdinaryPart_input T z
  have hwbox : w ∈ X.boxRoom := hbox sign j z hz
  have hdet_norm : ‖det‖ < X.baseRooms.detuningBound / 2 := by
    have hh := hwbox.2
    have hdb : X.rooms.detuningBound = X.baseRooms.detuningBound := rfl
    simpa [det, w, Y, MixedComparableChart.data, hdb] using hh.2
  have hordinary : complexOrdinaryPart (T.input z) ∈ Y.ordinaryDomain := by
    rw [hwOrd]
    exact hwbox.1.1
  have hcoeffBox₀ : (Y.point (T.input z)).2 ∈
      mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius
        (mixedTreeSize G).parameterRadius := by
    have hh := hwbox.2
    simpa [MixedChartData.point, hwOrd, w, Y, MixedComparableChart.data] using hh.1
  have hcoeffBox : (Y.point (T.input z)).2 ∈
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius)
        (5 / 4 * (mixedTreeSize G).parameterRadius) := by
    simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hcoeffBox₀ ⊢
    rcases hcoeffBox₀ with ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁.trans ?_, h₂.trans ?_, h₃.trans ?_, h₄.trans ?_⟩ <;>
      have hp := (mixedTreeSize G).amplitude_positive <;>
      have hi := (mixedTreeSize G).input_positive <;>
      have hpa := (mixedTreeSize G).parameter_positive <;>
      norm_num <;> nlinarith
  have hq0 : L = (∑ l, (c l : ℂ) * Z l) + (Y.clock 0).value w := by
    change flagComplexClock X.extension (A.clockExpression 0) (Y.clock 0) (T.input z) = _
    simp only [flagComplexClock]
    rw [hcoeff]
    have hsum : ∑ l, (c l : ℂ) *
        flagScales X.extension (T.input z) l = ∑ l, (c l : ℂ) * Z l := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [hscale]
    simpa [q, L, Y, MixedComparableChart.data, MixedChartData.point, hwOrd] using congrArg
      (fun s : ℂ => s + (Y.clock 0).value w) hsum
  have hq1 : V = flagComplexClock X.extension (A.clockExpression 1) (Y.clock 1) (T.input z) := by
    change (Y.point (T.input z)).1.2 = _
    rfl
  have hdet_eq : V - (c₀ : ℂ) * L = det := by
    simp only [q, L, V, det, MixedChartData.point, flagComplexClock, mixedDetuning, hwOrd]
    rw [X.proportional, hcoeff]
    have hsum : ∑ l, ((c₀ • c) l : ℂ) * flagScales X.extension (T.input z) l =
        (c₀ : ℂ) * ∑ l, (c l : ℂ) * flagScales X.extension (T.input z) l := by
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      ring
    rw [hsum]
    ring
  have hrem : ‖(Y.clock 0).value w‖ ≤ K₀ := by
    change ‖(X.baseData.clock 0).value w‖ ≤ K₀
    exact hK₀ w hwbox
  have hx_nonneg : 0 ≤ T.path.referenceLog i z.re := by
    have hlog := hr (.logarithm i, T₀) (by simp [H])
    change T₀ ≤ T.path.referenceLog i z.re at hlog
    exact hT₀.trans hlog
  have hscale_re : Real.exp (T.path.referenceLog i z.re) /
      (1 + T.path.referenceLog i z.re) ^ T.geometry.bufferPower ≤ (Z i).re := by
    have hbuf := T.geometry.retained_buffer sign j i z hji hz
    simpa [Z, FreePath.scale] using hbuf
  have hdenom : (1 + T.path.referenceLog i z.re) ^ T.geometry.bufferPower ≤
      (1 + T.path.referenceLog i z.re) ^ p :=
    pow_le_pow_right₀ (by linarith) hp_buf
  have hpow_denom_pos : 0 < (1 + T.path.referenceLog i z.re) ^ p :=
    pow_pos (by linarith) p
  have hscale_re_p : Real.exp (T.path.referenceLog i z.re) /
      (1 + T.path.referenceLog i z.re) ^ p ≤ (Z i).re := by
    have hbufdenom_pos : 0 < (1 + T.path.referenceLog i z.re) ^ T.geometry.bufferPower :=
      pow_pos (by linarith) _
    have hfrac := div_le_div_of_nonneg_left
      (Real.exp_pos (T.path.referenceLog i z.re)).le hbufdenom_pos hdenom
    exact hfrac.trans hscale_re
  have hsum_re : α / 2 * (Real.exp (T.path.referenceLog i z.re) /
      (1 + T.path.referenceLog i z.re) ^ p) ≤ (∑ l, (c l : ℂ) * Z l).re := by
    have hdom_re := hdom'
    rw [← hαeq] at hdom_re
    have hscaled := mul_le_mul_of_nonneg_left hscale_re_p (half_pos hα).le
    exact hscaled.trans hdom_re
  have hL_re : (α / 2 * Real.exp (T.path.referenceLog i z.re) /
      (1 + T.path.referenceLog i z.re) ^ p) - K₀ ≤ L.re := by
    have hreal : -K₀ ≤ ((Y.clock 0).value w).re := by
      have := Complex.abs_re_le_norm ((Y.clock 0).value w)
      have h := this.trans hrem
      exact (abs_le.mp h).1
    calc
      (α / 2 * Real.exp (T.path.referenceLog i z.re) /
          (1 + T.path.referenceLog i z.re) ^ p) - K₀ =
          α / 2 * (Real.exp (T.path.referenceLog i z.re) /
            (1 + T.path.referenceLog i z.re) ^ p) - K₀ := by ring
      _ ≤ (∑ l, (c l : ℂ) * Z l).re + ((Y.clock 0).value w).re := by
        linarith [hsum_re, hreal]
      _ = L.re := by rw [hq0, Complex.add_re]
  have hL_norm : ‖L‖ ≤ ((∑ l, |c l|) * Real.exp 1) *
      Real.exp (T.path.referenceLog i z.re) + K₀ := by
    rw [hq0]
    have := norm_add_le (∑ l, (c l : ℂ) * Z l) ((Y.clock 0).value w)
    have hsum_norm' := hsum_norm
    linarith
  have hsectorL : L ∈ clockSector X.passage.threshold X.passage.slope := by
    have hsec := hsector (T.path.referenceLog i z.re) (by
      change T₀ ≤ T.path.referenceLog i z.re
      exact hr (.logarithm i, T₀) (by simp [H])) L hL_re hL_norm
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hsec.1, hsec.2⟩
  have hdet_lead : X.baseRooms.detuningBound / (2 * X.passage.ratioRadius) < L.re := by
    have hsec := hsector (T.path.referenceLog i z.re) (by
      change T₀ ≤ T.path.referenceLog i z.re
      exact hr (.logarithm i, T₀) (by simp [H])) L hL_re hL_norm
    exact lt_of_le_of_lt (le_max_right _ _) hsec.1
  have hδ : 0 < X.passage.ratioRadius := X.passage.ratioRadius_positive
  have hdet_lt : ‖det‖ < X.passage.ratioRadius * L.re := by
    have hmul : X.baseRooms.detuningBound / 2 < X.passage.ratioRadius * L.re := by
      have h := (div_lt_iff₀ (by positivity : 0 < 2 * X.passage.ratioRadius)).mp hdet_lead
      nlinarith
    exact hdet_norm.trans hmul
  have hL_re_pos : 0 < L.re := by
    have h := X.baseRooms.detuningBound_pos
    have hden : 0 < 2 * X.passage.ratioRadius := by positivity
    exact lt_trans (div_pos h hden) hdet_lead
  have hL_ne : L ≠ 0 := by
    intro h
    rw [h] at hL_re_pos
    simp at hL_re_pos
  have hL_norm_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  have hL_re_norm : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hratio_norm : ‖det‖ / ‖L‖ < X.passage.ratioRadius := by
    apply (div_lt_iff₀ hL_norm_pos).2
    calc
      ‖det‖ < X.passage.ratioRadius * L.re := hdet_lt
      _ ≤ X.passage.ratioRadius * ‖L‖ :=
        mul_le_mul_of_nonneg_left hL_re_norm hδ.le
  have hratio_eq : V / L - (c₀ : ℂ) = det / L := by
    rw [← hdet_eq]
    field_simp [hL_ne]
  have hcomparable : (L, V) ∈
      mixedComparableDomain c₀ X.passage.threshold X.passage.slope X.passage.ratioRadius := by
    refine ⟨hsectorL, ?_, ?_⟩
    · rw [hratio_eq, norm_div]
      exact hratio_norm
    · rw [hdet_eq]
      exact (Complex.abs_re_le_norm _).trans_lt hdet_lt
  have hcentral : T.input z ∈
      mixedCentralDomain X.passage (X.baseData.restrict X.radius X.radius_pos) := by
    refine ⟨?_, ?_, hcoeffBox⟩
    · exact hordinary
    · exact hcomparable
  exact hcentral

end MixedComparableChart

end Hilbert16.MixedLayers
