import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartPrimaryNorm
import Hilbert16.OneRateLayers.Pending.ClockSectorBounds
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LayerClockSector
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The stable clock stays in the passage sector up to the leading band

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}

/- Proof sketch. Let `c := (stablePrimary A).coefficient`, `i := stableLeadNode A`, `A₀ := stableLeadCoeff A = c i`
(`stableLeadCoeff_pos`; `hlow` from `(stablePrimary A).positive_leading.choose_spec.2`). By `stable_clock_primary A`
(`choose_spec`, `stablePrimary`) `clockCoefficients (A.clockExpression 0) = c`, so with
`flagScales_input_eq_scale E T hz hT.1` and `complexOrdinaryPart (T.input z) = T.ordinary.value z`
(`PacketTest.input`, `Fin.append_left`): `flagComplexClock … (T.input z) = ∑ l, c l * Z l + Y.clock.value (T.ordinary.value z)`
with `Z l = (T.geometry.determination sign j).scale l z`. Take `H₁` from `chart_primary_dominance c i … M p ε`;
`T₀` from `clockSector_of_bounds (A₀ / 2) ((∑ l, |c l|) * Real.exp 1) K₀ Φ.sectorThreshold Φ.sectorSlope p`;
`u₁` with `ε.value u ≤ 1` for `u ≥ u₁` (`ε.tends_zero`); `H := H₁ ++ [(.logarithm i, T₀), (.logarithm ⟨m - 1, _⟩,
Real.exp u₁)] ++` the gaps `(gap i l, 0)` for `l > i` (all `ChartComparison`). Readiness gives `L_i ≥ T₀`, `z.re ≥ u₁`
(`T.path.smallest_log`, `smallest_last`: the smallest node is `⟨m - 1, _⟩`; `z.re >` the room start `≥ T.path.start`
by `common_start`, `path_start`), and `L_l ≤ L_i` for `l > i`. Side weight: `T.side_weight_guard`, `hW`, and
`stablePlanSideWeight` is the weight of `chart_primary_dominance` (`stableRatioCoeff`). Then
`Re q ≥ A₀/2 * Re Z_i - K₀ ≥ A₀/2 * exp L_i / (1 + L_i) ^ p - K₀` (`T.geometry.retained_buffer sign j i z hj hz`,
`bufferPower ≤ p`, `1 ≤ 1 + L_i`) and `‖q‖ ≤ (∑ |c l|) * e * exp L_i + K₀` (`chart_primary_norm_le`, `hK₀`); conclude
by `clockSector_of_bounds` at `x = L_i`. -/
private theorem complexOrdinaryPart_input {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

/-- On the far rooms of the bands up to the leading node, for chart-room tests of a request with the
stable side weight, the complex stable clock lies in the passage sector. -/
theorem stableClock_sector (Φ : StableComplexPassage B) (A : PrimitiveFlagMap (.stable S C) D)
    (E : FlagChartExtension D) (Y : StableChartData A E) (W : PacketRequest m n k b)
    (hW : stablePlanSideWeight A ≤ W.minimumSideWeight) (K₀ : ℝ)
    (hK₀ : ∀ (T : PacketTest F n b W) sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain →
      ‖Y.clock.value (T.ordinary.value z)‖ ≤ K₀)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, ChartTestRooms E T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j.val ≤ (stableLeadNode A).val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          flagComplexClock E (A.clockExpression 0) Y.clock (T.input z) ∈
            clockSector Φ.sectorThreshold Φ.sectorSlope := by
  set c : Space m := (stablePrimary A).coefficient with hc_def
  set i : Fin m := stableLeadNode A with hi_def
  have hci : 0 < c i := stableLeadCoeff_pos A
  have hlow : ∀ l, l < i → c l = 0 := (stablePrimary A).positive_leading.choose_spec.2
  obtain ⟨H₁, hH₁, hdom⟩ := chart_primary_dominance (C := D) c i hci hlow M p ε
  obtain ⟨T₀, hT₀pos, hT₀⟩ := clockSector_of_bounds (stableLeadCoeff A / 2)
    ((∑ l, |c l|) * Real.exp 1) K₀ Φ.sectorThreshold Φ.sectorSlope p (half_pos hci)
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, ε.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds zero_lt_one))
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m :=
    ⟨H₁.comparisons ++ (.logarithm i, T₀) :: (.logarithm last, Real.exp u₁) :: allGapComparisons m 0⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_append, List.mem_cons] at he
    rcases he with he1 | rfl | rfl | he_gap
    · exact hH₁ e he1
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
    · obtain ⟨a, b', hab, rfl⟩ := mem_allGapComparisons.mp he_gap
      exact Or.inr ⟨a, b', hab, rfl⟩
  intro T hT hM hp_buf hp_poly herr sign j z hj hz hr
  have hji : j ≤ i := Fin.le_def.mpr hj
  have hbg : ∀ l, (T.geometry.determination sign j).background z l =
      E.background (T.ordinary.value z) l := hT.1 sign j z hz
  have hr_H₁ : H₁.Ready T.path z.re := fun e he => hr e (by simp [H, he])
  have hT₀_le : T₀ ≤ T.path.referenceLog i z.re := by
    have h := hr (.logarithm i, T₀) (by simp [H])
    exact h
  have hstart : T.path.start < z.re := by
    have h1 := hz.1
    rw [T.geometry.common_start] at h1
    exact lt_of_le_of_lt T.geometry.path_start h1
  have hlast : T.path.smallestNode = last := by
    apply Fin.ext
    have := T.path.smallest_last
    simp only [last]; omega
  have hu₁_le : u₁ ≤ z.re := by
    have h2 := hr (.logarithm last, Real.exp u₁) (by simp [H])
    change Real.exp u₁ ≤ T.path.referenceLog last z.re at h2
    rw [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h2
    exact h2
  have herr_one : T.geometry.error.value z.re ≤ 1 := (herr z.re).trans (hu₁ z.re hu₁_le)
  have hgap : ∀ l, i < l → T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re := by
    intro l hil
    have hgap_in : (gapExpression i l, (0 : ℝ)) ∈ allGapComparisons m 0 :=
      mem_allGapComparisons.mpr ⟨i, l, hil, rfl⟩
    have h3 := hr (gapExpression i l, 0) (by simp [H, hgap_in])
    change 0 ≤ T.path.referenceLog i z.re + -1 * T.path.referenceLog l z.re at h3
    linarith
  have hweight : 2 + 4 * ∑ l, |if l = i then 0 else c l / c i| ≤ T.geometry.sideWeight := by
    have hw_eq : (2 : ℝ) + 4 * ∑ l, |if l = i then 0 else c l / c i| = stablePlanSideWeight A := by
      unfold stablePlanSideWeight stableRatioCoeff stableLeadNode stableLeadCoeff
      rfl
    rw [hw_eq]
    exact hW.trans T.side_weight_guard
  have h_dom := hdom E T hT hweight hM hp_buf hp_poly herr sign j z hji hz hr_H₁
  set Z := fun l => (T.geometry.determination sign j).scale l z
  set S_sum := ∑ l, (c l : ℂ) * Z l
  set Y_val := Y.clock.value (T.ordinary.value z)
  have hq_eq : flagComplexClock E (A.clockExpression 0) Y.clock (T.input z) = S_sum + Y_val := by
    unfold flagComplexClock
    rw [complexOrdinaryPart_input T z]
    have hr_exp : A.clockExpression 0 = .primary (stable_clock_primary A).choose :=
      (stable_clock_primary A).choose_spec
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [flagScales_input_eq_scale E T hz hbg l]
    congr 1
    rw [hr_exp]
    rfl
  let q := flagComplexClock E (A.clockExpression 0) Y.clock (T.input z)
  set x := T.path.referenceLog i z.re with hx_def
  have hx_nonneg : 0 ≤ x := hT₀pos.trans hT₀_le
  have h1x : 1 ≤ 1 + x := by linarith
  have hpow : (1 + x) ^ T.geometry.bufferPower ≤ (1 + x) ^ p :=
    pow_le_pow_right₀ h1x hp_buf
  have hquot : Real.exp x / (1 + x) ^ p ≤ Real.exp x / (1 + x) ^ T.geometry.bufferPower :=
    div_le_div_of_nonneg_left (Real.exp_pos x).le (pow_pos (by linarith) _) hpow
  have hbuf := T.geometry.retained_buffer sign j i z hji hz
  have hscale_eq : T.path.scale i z.re = Real.exp x := rfl
  rw [hscale_eq] at hbuf
  have hZi : Real.exp x / (1 + x) ^ p ≤ (Z i).re := hquot.trans hbuf
  have hS_re : (stableLeadCoeff A / 2) * Real.exp x / (1 + x) ^ p ≤ S_sum.re := by
    rw [mul_div_assoc]
    have h1 : (stableLeadCoeff A / 2) * (Real.exp x / (1 + x) ^ p) ≤ (c i / 2) * (Z i).re := by
      exact mul_le_mul_of_nonneg_left hZi (half_pos hci).le
    exact h1.trans h_dom
  have hY_norm : ‖Y_val‖ ≤ K₀ := hK₀ T sign j z hz
  have hY_re : -K₀ ≤ Y_val.re := by
    have h1 := (Complex.abs_re_le_norm Y_val).trans hY_norm
    exact (abs_le.mp h1).1
  have hq_re : (stableLeadCoeff A / 2) * Real.exp x / (1 + x) ^ p - K₀ ≤ q.re := by
    change _ ≤ (flagComplexClock E (A.clockExpression 0) Y.clock (T.input z)).re
    rw [hq_eq, Complex.add_re]
    linarith
  have hS_norm : ‖S_sum‖ ≤ (∑ l, |c l|) * Real.exp 1 * Real.exp x := by
    have h := chart_primary_norm_le c i hlow T hji hz herr_one hgap
    rw [hscale_eq] at h
    exact h
  have hq_norm : ‖q‖ ≤ ((∑ l, |c l|) * Real.exp 1) * Real.exp x + K₀ := by
    change ‖flagComplexClock E (A.clockExpression 0) Y.clock (T.input z)‖ ≤ _
    rw [hq_eq]
    have h_add := norm_add_le S_sum Y_val
    linarith
  exact hT₀ x hT₀_le q hq_re hq_norm

end Hilbert16.OneRateLayers
