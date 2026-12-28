import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.RatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.ShiftSlots
import Hilbert16.MixedLayers.Weighted.PoleDefs
/-!
# Shifted points near an extraction point keep the rooms of both stages

Around an extraction point `y` of the stage-false room with a slot margin, perturb the extracted (early) slots by at
most `r`, keep the other slots, and shift the clocks and the coefficient point by `v` with `‖v‖ < r`, `r = c₁ δ / W`.
Then the shifted point lies in the joint wide room of stage `false` (so both stage values are holomorphic there), and
it satisfies the hypotheses of the stage comparison with half the pole margin. The retained ratio moves by at most
`δ / (64 M)` because it moves relatively by `‖Δ slots‖ / κ.slot` and is at most `W`.
Source: `08-mixed.tex:646–675,1130–1135`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. Model: the private `fastTaylorFalse_polydisc_room` (Weighted/Pending/FastTaylorFalse.lean:1126–1361),
whose first half is reused verbatim. Put `M := fastFiberOrder ν` (`1 ≤ M`), `T := 1 + (5 + 2 (|fastChargeWeight ν| + |ω|))`,
`Bclock := 1 + |fastChargeWeight ν| + |ω|` (`ω = fastOmega S`), and
`c₁ := min 1 (min (κ.slot / (64 M T)) (min Bclock⁻¹ (min (κ.amplitude / 8) (min (κ.state / 8) (κ.parameter / 8)))))`
divided by `4 T` (any positive constant with these bounds works), `r := c₁ δ / W ≤ c₁`.
(1) Slots: `z := fun t => if early t then x.1 t else y.1 t` has `‖z - y.1‖ ≤ r`; `fastTaylorFalse_shifted_slots`
(FastTaylorFalse/ShiftSlots.lean; its radius hypotheses follow from the choice of `c₁`) gives for `z' := fastSlotShift … v.1 z`:
`‖z' - y.1‖ ≤ T r`, `‖z' t‖ < 2 κ.slot` for all `t`, and the inverse slot unchanged (`hlate` and the definition of `z`).
Since `T r ≤ κ.slot / 4`, `‖z' t‖ ≤ 5/4 κ.slot + κ.slot/4 = 3/2 κ.slot`.
(2) Ratio: `fastTaylorFalse_ratio_motion` (RatioMotion.lean) gives `Regular (z', y.2)` and
`‖C' - C‖ ≤ ‖C‖ ‖z' - y.1‖ / κ.slot ≤ W T r / κ.slot ≤ δ / (64 M)` (using `‖C‖ ≤ W`, `c₁ ≤ κ.slot/(64 M T)`).
Hence `‖C'‖ ≤ 2 W`; with `240 ≤ ‖C‖` and `300 ε 2^p ≤ ‖C‖`: `128 ε 2^p < ‖C'‖` and `64 (N_p + 1) < ‖C'‖`
(`N_p = ⌊ε 2^p⌋₊ + 1 ≤ ε 2^p + 1`, `Nat.floor_le`), and `-‖C'‖/2 < Re C'` from `-‖C‖/3 ≤ Re C`.
(3) Margins: `δ - M ‖C' - C‖ ≥ δ / 2` gives `mixedChartPoleMargin … (C', 0, η') (δ/2)` (`norm_sub_norm_le`,
`|l| ≤ M`), hence `mixedChartPoleFree M C' 0`. Pole-free disk: for `‖z₀‖ ≤ ‖D'‖`, `D' := fastSlotAt g z' .shift`, write
`C' - z₀ = C - w` with `w := z₀ + (C - C')`, `‖w‖ ≤ ‖D‖ + T r + δ/(64M) ≤ ‖D‖ + δ/(16 M)` (`‖D' - D‖ ≤ ‖z' - y.1‖`);
apply `hpf` at `w` (`mixedChartPoleFree` only reads `c - β`).
(4) Coefficient point `q.2 = fastCoefficientPoint y.2 + v.2`: amplitudes, state and parameter move by at most
`‖v.2‖ ≤ ‖v‖ < r ≤ κ.amplitude/8` etc. (`fastAmplitudes` is additive and `‖fastAmplitudes w‖ ≤ ‖w‖`), so they are
`≤ 3/2 κ` (and `< 2 κ`).
(5) Joint wide room: `y.2 ∈ ordinaryDomain`; amplitude/state/parameter `< 2 κ`; slots `< 2 κ.slot`; the unit factor
`g.ratioUnit E y.2 * (1 + ∑ numerator · z') ≠ 0` (`hunit`, and `‖∑ numerator · z'‖ ≤ 1/4` by
`fastPoleRatio_corrections_small`); stage-false clause from (2), (3) (chart domain radius `2 κ.parameter`); `hunit`. -/
set_option maxHeartbeats 3200000 in
/-- Shifted points within `c₁ δ / W` of an extraction point (early slots perturbed, the others frozen) lie in the joint
wide room of stage `false` and satisfy the hypotheses of the stage comparison with half the pole margin; their ratio is
at most `2 W`. Source: `08-mixed.tex:646–675,1130–1135`. -/
theorem fastStageDiff_polydisc_room {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (p : ℤ) (W δ : ℝ), 1 ≤ W → 0 < δ → δ ≤ 1 →
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ (fastChartData A).ordinaryDomain →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 5 / 4 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ ≤ 5 / 4 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ ≤ 5 / 4 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot) →
      (fastPoleRatio g (fastExtension D)).Regular y →
      300 * κ.cutoff * (2 : ℝ) ^ p ≤ ‖(fastPoleRatio g (fastExtension D)).value y‖ →
      240 ≤ ‖(fastPoleRatio g (fastExtension D)).value y‖ →
      -‖(fastPoleRatio g (fastExtension D)).value y‖ / 3 ≤ ((fastPoleRatio g (fastExtension D)).value y).re →
      ‖(fastPoleRatio g (fastExtension D)).value y‖ ≤ W →
      (∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ fastFiberOrder ν →
        δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (fastPoleRatio g (fastExtension D)).value y‖) →
      (∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ + δ / (16 * (fastFiberOrder ν : ℝ)) →
        mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value y) z) →
      ∀ (early : Fin (Fintype.card (FastSlotIndex g)) → Prop) [DecidablePred early],
      ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot →
      ∀ x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ c₁ * δ / W) →
      ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < c₁ * δ / W →
      ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2),
          fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈
        fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p ∧
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2 + v.2)‖ ≤ 3 / 2 * κ.amplitude ∧
      ‖(fastCoefficientPoint (fastChartData A) y.2 + v.2).2.2.1‖ < 3 / 2 * κ.state ∧
      ‖(fastCoefficientPoint (fastChartData A) y.2 + v.2).2.2.2 - complexify S.parameterCenter‖ <
        3 / 2 * κ.parameter ∧
      (∀ t, t ≠ (fastPoleRatio g (fastExtension D)).inverseSlot →
        ‖fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t) t‖ ≤
          3 / 2 * κ.slot) ∧
      ((fastPoleRatio g (fastExtension D)).value
          (fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2),
        (0 : ℂ), (fastCoefficientPoint (fastChartData A) y.2 + v.2).2.2.2) ∈
        mixedFastChartDomain S (fastCutoff κ.cutoff p) (fastFiberOrder ν) (2 * κ.parameter) ∧
      (∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1
          (fun t => if early t then x.1 t else y.1 t)) .shift trivial‖ →
        mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value
          (fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2)) z) ∧
      mixedChartPoleMargin S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value
          (fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2), 0,
        (fastCoefficientPoint (fastChartData A) y.2 + v.2).2.2.2) (δ / 2) ∧
      128 * κ.cutoff * (2 : ℝ) ^ p < ‖(fastPoleRatio g (fastExtension D)).value
          (fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2)‖ ∧
      ‖(fastPoleRatio g (fastExtension D)).value
          (fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2)‖ ≤ 2 * W := by
  classical
  let M := fastFiberOrder ν
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_right ⌈ν⌉₊ 1)
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM
  let Bclock := 1 + |fastChargeWeight ν| + |(fastOmega S : ℝ)|
  let T := 1 + (5 + 2 * (|fastChargeWeight ν| + |(fastOmega S : ℝ)|))
  have hBclock : 0 < Bclock := by dsimp [Bclock]; positivity
  have hT1 : 1 ≤ T := by
    dsimp [T]; linarith [abs_nonneg (fastChargeWeight ν), abs_nonneg (fastOmega S : ℝ)]
  have hT : 0 < T := zero_lt_one.trans_le hT1
  let s := min (κ.slot / (64 * (M : ℝ) * T)) (min Bclock⁻¹
    (min (κ.amplitude / 8) (min (κ.state / 8) (κ.parameter / 8))))
  have hs : 0 < s := by
    dsimp [s]
    refine lt_min (div_pos κ.slot_pos (by positivity)) (lt_min (inv_pos.mpr hBclock) ?_)
    exact lt_min (by linarith [κ.amplitude_pos])
      (lt_min (by linarith [κ.state_pos]) (by linarith [κ.parameter_pos]))
  have hsslot : s ≤ κ.slot / (64 * (M : ℝ) * T) := min_le_left _ _
  have hs2 : s ≤ min Bclock⁻¹ (min (κ.amplitude / 8) (min (κ.state / 8) (κ.parameter / 8))) :=
    min_le_right _ _
  have hsclock : s ≤ Bclock⁻¹ := hs2.trans (min_le_left _ _)
  have hs3 : s ≤ min (κ.amplitude / 8) (min (κ.state / 8) (κ.parameter / 8)) :=
    hs2.trans (min_le_right _ _)
  have hsamp : s ≤ κ.amplitude / 8 := hs3.trans (min_le_left _ _)
  have hs4 : s ≤ min (κ.state / 8) (κ.parameter / 8) := hs3.trans (min_le_right _ _)
  have hsstate : s ≤ κ.state / 8 := hs4.trans (min_le_left _ _)
  have hsparam : s ≤ κ.parameter / 8 := hs4.trans (min_le_right _ _)
  refine ⟨s, hs, ?_⟩
  intro p W δ hW hδ hδ1 y hord hunit hamp hstate hparam hslots hreg hcutval hbig hsector hCW hsep hfree
    early _ hlate x hxord hxslots v hv
  let r := s * δ / W
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hr : 0 < r := div_pos (mul_pos hs hδ) hWpos
  have hrc : r ≤ s := (div_le_iff₀ hWpos).mpr (mul_le_mul_of_nonneg_left (hδ1.trans hW) hs.le)
  have hTs : T * s ≤ κ.slot / (64 * (M : ℝ)) := by
    calc T * s ≤ T * (κ.slot / (64 * (M : ℝ) * T)) := mul_le_mul_of_nonneg_left hsslot hT.le
      _ = κ.slot / (64 * (M : ℝ)) := by
          field_simp
  have hTr : T * r = (T * s) * (δ / W) := by dsimp [r]; ring
  have hTs1 : T * s ≤ 1 / (64 * (M : ℝ)) :=
    hTs.trans (div_le_div_of_nonneg_right (κ.slot_le.trans (by norm_num : (1 : ℝ) / 16 ≤ 1))
      (by positivity))
  have hTr_bound : T * r ≤ δ / (64 * (M : ℝ)) := by
    rw [hTr]
    calc (T * s) * (δ / W) ≤ (1 / (64 * (M : ℝ))) * δ :=
          mul_le_mul hTs1 (div_le_self hδ.le hW) (by positivity) (by positivity)
      _ = δ / (64 * (M : ℝ)) := by ring
  have hTr_slot : T * r ≤ κ.slot / 4 := by
    rw [hTr]
    calc (T * s) * (δ / W) ≤ (κ.slot / (64 * (M : ℝ))) * 1 := by
          apply mul_le_mul hTs ?_ (by positivity) (le_of_lt (div_pos κ.slot_pos (by positivity)))
          rw [div_le_one hWpos]; exact hδ1.trans hW
      _ = κ.slot / (64 * (M : ℝ)) := by ring
      _ ≤ κ.slot / 4 := by
          apply div_le_div_of_nonneg_left κ.slot_pos.le (by norm_num : (0 : ℝ) < 4)
          nlinarith [hM]
  have hrslot : r ≤ κ.slot / (4 * T) := by
    refine hrc.trans ?_
    have h4 : (4 : ℝ) * T ≤ 64 * (M : ℝ) * T := by nlinarith [hM, hT]
    calc s ≤ κ.slot / (64 * (M : ℝ) * T) := hsslot
      _ ≤ κ.slot / (4 * T) := div_le_div_of_nonneg_left κ.slot_pos.le (by positivity) h4
  have hrclock : r ≤ Bclock⁻¹ := hrc.trans hsclock
  have hramp : r ≤ κ.amplitude / 8 := hrc.trans hsamp
  have hrstate : r ≤ κ.state / 8 := hrc.trans hsstate
  have hrparam : r ≤ κ.parameter / 8 := hrc.trans hsparam
  have hδ64le : δ / (64 * (M : ℝ)) ≤ 1 / 64 := by
    have h1 : δ / (64 * (M : ℝ)) ≤ 1 / (64 * (M : ℝ)) :=
      div_le_div_of_nonneg_right hδ1 (by positivity)
    have h2 : 1 / (64 * (M : ℝ)) ≤ 1 / 64 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 64) (by nlinarith [hM])
    linarith
  let z : Fin (Fintype.card (FastSlotIndex g)) → ℂ := fun t => if early t then x.1 t else y.1 t
  have hzy : ‖z - y.1‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro t
    by_cases ht : early t
    · simpa [z, ht] using hxslots t
    · simp [z, ht, hr.le]
  have hinv : z (fastPoleRatio g (fastExtension D)).inverseSlot =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot := by simp [z, hlate]
  have hvclock : ‖v.1‖ ≤ r := (norm_fst_le v).trans hv.le
  have hSlots32 : ∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot :=
    fun t => (hslots t).trans (by linarith [κ.slot_pos])
  have hshift := fastTaylorFalse_shifted_slots g Φ κ ν r hr.le hrslot hrclock y.1 z hSlots32 hzy v.1 hvclock
  let z' := fastSlotShift g (fastOmega S : ℝ) ν v.1 z
  have hΔ : ‖z' - y.1‖ ≤ T * r := hshift.1
  have hz' : ∀ t, ‖z' t‖ < 2 * κ.slot := hshift.2.1
  have hinv' : z' (fastPoleRatio g (fastExtension D)).inverseSlot =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot := hshift.2.2.trans hinv
  have hy2 : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := fun t => (hSlots32 t).trans (by linarith [κ.slot_pos])
  have hratio := fastTaylorFalse_ratio_motion g Φ κ y.1 z' y.2 hy2 (fun t => (hz' t).le) hinv' hreg
  let c₀ := (fastPoleRatio g (fastExtension D)).value y
  let c' := (fastPoleRatio g (fastExtension D)).value (z', y.2)
  have hCW' : ‖c₀‖ ≤ W := hCW
  have hbig' : 240 ≤ ‖c₀‖ := hbig
  have hsector₀ : -‖c₀‖ / 3 ≤ c₀.re := hsector
  have hcutval' : 300 * κ.cutoff * (2 : ℝ) ^ p ≤ ‖c₀‖ := hcutval
  have hratio_bound : W * (T * r) / κ.slot ≤ δ / (64 * (M : ℝ)) := by
    have heq : W * (T * r) / κ.slot = (T * s) * δ / κ.slot := by
      dsimp [r]; field_simp
    rw [heq]
    have h1 : (T * s) / κ.slot ≤ 1 / (64 * (M : ℝ)) := by
      rw [div_le_div_iff₀ κ.slot_pos (by positivity : (0 : ℝ) < 64 * (M : ℝ))]
      have h7 : (T * s) * (64 * (M : ℝ)) ≤ (κ.slot / (64 * (M : ℝ))) * (64 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hTs (by positivity)
      have h8 : (κ.slot / (64 * (M : ℝ))) * (64 * (M : ℝ)) = κ.slot :=
        div_mul_cancel₀ κ.slot (by positivity)
      linarith
    calc (T * s) * δ / κ.slot = ((T * s) / κ.slot) * δ := by ring
      _ ≤ (1 / (64 * (M : ℝ))) * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      _ = δ / (64 * (M : ℝ)) := by ring
  have hcmove : ‖c' - c₀‖ ≤ δ / (64 * (M : ℝ)) := by
    calc ‖c' - c₀‖ ≤ ‖c₀‖ * ‖z' - y.1‖ / κ.slot := hratio.2
      _ ≤ W * (T * r) / κ.slot :=
          div_le_div_of_nonneg_right (mul_le_mul hCW' hΔ (norm_nonneg _) hWpos.le) κ.slot_pos.le
      _ ≤ δ / (64 * (M : ℝ)) := hratio_bound
  have hcsize : ‖c'‖ ≤ 2 * W := by
    have htri : ‖c'‖ ≤ ‖c' - c₀‖ + ‖c₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (c' - c₀) c₀
    linarith
  have hc'ge : ‖c₀‖ - δ / (64 * (M : ℝ)) ≤ ‖c'‖ := by
    have h1 : ‖c₀‖ ≤ ‖c₀ - c'‖ + ‖c'‖ := by
      have h := norm_add_le (c₀ - c') c'
      rw [sub_add_cancel] at h
      exact h
    have h2 : ‖c₀ - c'‖ = ‖c' - c₀‖ := norm_sub_rev _ _
    linarith
  have hpcut : 128 * κ.cutoff * (2 : ℝ) ^ p < ‖c'‖ := by
    have h1 : 128 * κ.cutoff * (2 : ℝ) ^ p = (32 / 75) * (300 * κ.cutoff * (2 : ℝ) ^ p) := by
      ring
    have h2 : (32 / 75 : ℝ) * (300 * κ.cutoff * (2 : ℝ) ^ p) ≤ (32 / 75) * ‖c₀‖ :=
      mul_le_mul_of_nonneg_left hcutval' (by norm_num)
    have h3 : (32 / 75 : ℝ) * ‖c₀‖ + 2 * (δ / (64 * (M : ℝ))) < ‖c₀‖ := by
      nlinarith [hbig', hδ64le]
    linarith
  have hchartcut : 64 * ((fastCutoff κ.cutoff p : ℝ) + 1) < ‖c'‖ := by
    have hNp : (fastCutoff κ.cutoff p : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p + 1 := by
      have h0 : (0 : ℝ) ≤ κ.cutoff * (2 : ℝ) ^ p :=
        le_of_lt (mul_pos κ.cutoff_pos (zpow_pos (by norm_num) p))
      have h1 := Nat.floor_le h0
      unfold fastCutoff
      push_cast
      linarith
    have h6 : 64 * ((fastCutoff κ.cutoff p : ℝ) + 1) ≤ 64 * (κ.cutoff * (2 : ℝ) ^ p) + 128 := by
      linarith
    have h7 : 64 * (κ.cutoff * (2 : ℝ) ^ p) ≤ (64 / 300) * ‖c₀‖ := by
      have h8 := mul_le_mul_of_nonneg_left hcutval' (by norm_num : (0 : ℝ) ≤ 64 / 300)
      linarith [h8]
    have h9 : (64 / 300 : ℝ) * ‖c₀‖ + 128 + δ / (64 * (M : ℝ)) < ‖c₀‖ := by
      nlinarith [hbig', hδ64le]
    linarith
  have hctri : ‖c'‖ ≤ ‖c₀‖ + δ / (64 * (M : ℝ)) := by
    have h1 : ‖c'‖ ≤ ‖c' - c₀‖ + ‖c₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (c' - c₀) c₀
    linarith
  have hsector' : -‖c'‖ / 2 < c'.re := by
    have h1 : c'.re = c₀.re + (c' - c₀).re := by
      have heq : c' = c₀ + (c' - c₀) := by ring
      have h := congrArg Complex.re heq
      simpa only [Complex.add_re] using h
    have h2 : -‖c' - c₀‖ ≤ (c' - c₀).re :=
      (abs_le.mp (Complex.abs_re_le_norm (c' - c₀))).1
    have hb1 : -‖c₀‖ / 3 - δ / (64 * (M : ℝ)) ≤ c'.re := by linarith
    have hb2 : -‖c'‖ / 2 ≤ -(‖c₀‖ - δ / (64 * (M : ℝ))) / 2 := by linarith
    have hb3 : -(‖c₀‖ - δ / (64 * (M : ℝ))) / 2 < -‖c₀‖ / 3 - δ / (64 * (M : ℝ)) := by
      nlinarith [hbig', hδ64le]
    linarith
  have hmargin : mixedChartPoleMargin S M (c', 0, (fastCoefficientPoint (fastChartData A) y.2 + v.2).2.2.2)
      (δ / 2) := by
    intro μ l hl hlM
    have h1 : δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c₀‖ := hsep μ l hl hlM
    have hnorm' : ‖(l : ℂ)‖ ≤ (M : ℝ) := by
      have hz : -((M : ℤ)) ≤ l ∧ l ≤ (M : ℤ) := by omega
      rw [Complex.norm_intCast]
      exact abs_le.mpr ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
    have h2 : ‖(l : ℂ) * (c' - c₀)‖ ≤ (M : ℝ) * (δ / (64 * (M : ℝ))) := by
      rw [norm_mul]
      exact mul_le_mul hnorm' hcmove (norm_nonneg _) (by positivity)
    have h3 : (M : ℝ) * (δ / (64 * (M : ℝ))) = δ / 64 := by
      field_simp
    have hsplit : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c' - 0) =
        ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * c₀) + (l : ℂ) * (c' - c₀) := by
      rw [sub_zero]; ring
    rw [hsplit]
    have h4 : ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c₀‖ -
        ‖(l : ℂ) * (c' - c₀)‖ ≤
        ‖((mixedChartImbalance S μ : ℂ) + (l : ℂ) * c₀) + (l : ℂ) * (c' - c₀)‖ := by
      have h := norm_sub_norm_le ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * c₀)
        (-((l : ℂ) * (c' - c₀)))
      rw [sub_neg_eq_add, norm_neg] at h
      exact h
    linarith
  have hpf0 : mixedChartPoleFree S M c' 0 := by
    intro μ l hl hlM
    have h := hmargin μ l hl hlM
    intro h0
    rw [h0, norm_zero] at h
    linarith [hδ]
  let pt := fastCoefficientPoint (fastChartData A) y.2
  let pt' := pt + v.2
  have hpt' : pt' = fastCoefficientPoint (fastChartData A) y.2 + v.2 := rfl
  have hfa : ∀ u : MixedCoefficientPoint S, ‖fastAmplitudes u‖ ≤ ‖u‖ := by
    intro u
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [fastAmplitudes, Fin.append_left]
      exact (norm_le_pi_norm u.1 j).trans (norm_fst_le u)
    · intro j
      simp only [fastAmplitudes, Fin.append_right]
      exact (norm_le_pi_norm u.2.1 j).trans ((norm_fst_le u.2).trans (norm_snd_le u))
  have hfa_add : fastAmplitudes pt' = fastAmplitudes pt + fastAmplitudes v.2 := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> simp [pt', fastAmplitudes, Fin.append_left, Fin.append_right]
  have hamp' : ‖fastAmplitudes pt'‖ ≤ 3 / 2 * κ.amplitude := by
    have hpert : ‖fastAmplitudes v.2‖ ≤ ‖v‖ := (hfa v.2).trans (norm_snd_le v)
    have htri : ‖fastAmplitudes pt'‖ ≤ ‖fastAmplitudes pt‖ + ‖fastAmplitudes v.2‖ := by
      rw [hfa_add]
      exact norm_add_le _ _
    have hsmall : ‖v‖ < κ.amplitude / 8 := hv.trans_le hramp
    linarith [κ.amplitude_pos]
  have hstatePert : ‖v.2.2.2.1‖ ≤ ‖v‖ :=
    (norm_fst_le v.2.2.2).trans ((norm_snd_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v)))
  have hstate' : ‖pt'.2.2.1‖ < 3 / 2 * κ.state := by
    have htri : ‖pt'.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := by
      have heq : pt'.2.2.1 = pt.2.2.1 + v.2.2.2.1 := by simp [pt']
      rw [heq]
      exact norm_add_le _ _
    have hsmall : ‖v‖ < κ.state / 8 := hv.trans_le hrstate
    linarith [κ.state_pos]
  have hparamPert : ‖v.2.2.2.2‖ ≤ ‖v‖ :=
    (norm_snd_le v.2.2.2).trans ((norm_snd_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v)))
  have hparam' : ‖pt'.2.2.2 - complexify S.parameterCenter‖ < 3 / 2 * κ.parameter := by
    have heq : pt'.2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2 := by
      change (pt.2.2.2 + v.2.2.2.2) - complexify S.parameterCenter = _
      abel
    have htri : ‖pt'.2.2.2 - complexify S.parameterCenter‖ ≤
        ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖v.2.2.2.2‖ := by
      rw [heq]
      exact norm_add_le _ _
    have hsmall : ‖v‖ < κ.parameter / 8 := hv.trans_le hrparam
    linarith [κ.parameter_pos]
  have hslot32' : ∀ t, t ≠ (fastPoleRatio g (fastExtension D)).inverseSlot → ‖z' t‖ ≤ 3 / 2 * κ.slot := by
    intro t _
    have hsub : ‖z' t - y.1 t‖ ≤ T * r := (norm_le_pi_norm (z' - y.1) t).trans hΔ
    have hrestore : z' t = (z' t - y.1 t) + y.1 t := by ring
    calc ‖z' t‖ = ‖(z' t - y.1 t) + y.1 t‖ := congrArg norm hrestore
      _ ≤ ‖z' t - y.1 t‖ + ‖y.1 t‖ := norm_add_le _ _
      _ ≤ T * r + 5 / 4 * κ.slot := add_le_add hsub (hslots t)
      _ ≤ κ.slot / 4 + 5 / 4 * κ.slot := add_le_add_left hTr_slot _
      _ = 3 / 2 * κ.slot := by ring
  have hDdiff : ‖fastSlotAt g z' .shift trivial - fastSlotAt g y.1 .shift trivial‖ ≤ T * r :=
    (norm_le_pi_norm (z' - y.1) (fastSlotEquiv g ⟨.shift, trivial⟩)).trans hΔ
  have hDtri : ‖fastSlotAt g z' .shift trivial‖ ≤
      ‖fastSlotAt g y.1 .shift trivial‖ +
        ‖fastSlotAt g z' .shift trivial - fastSlotAt g y.1 .shift trivial‖ := by
    have ht := norm_add_le (fastSlotAt g z' .shift trivial - fastSlotAt g y.1 .shift trivial)
      (fastSlotAt g y.1 .shift trivial)
    rw [sub_add_cancel] at ht
    simpa only [add_comm] using ht
  have hfreepf : ∀ z₀ : ℂ, ‖z₀‖ ≤ ‖fastSlotAt g z' .shift trivial‖ → mixedChartPoleFree S M c' z₀ := by
    intro z₀ hz₀
    have hw : ‖z₀ + (c₀ - c')‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ + δ / (16 * (M : ℝ)) := by
      have h1 : ‖z₀ + (c₀ - c')‖ ≤ ‖z₀‖ + ‖c₀ - c'‖ := norm_add_le _ _
      have h2 : ‖c₀ - c'‖ ≤ δ / (64 * (M : ℝ)) := by rw [norm_sub_rev]; exact hcmove
      have h3 : ‖fastSlotAt g z' .shift trivial‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ + T * r :=
        hDtri.trans (add_le_add_right hDdiff _)
      have h4 : T * r + δ / (64 * (M : ℝ)) ≤ δ / (16 * (M : ℝ)) := by
        have h5 : δ / (16 * (M : ℝ)) = 4 * (δ / (64 * (M : ℝ))) := by ring
        rw [h5]; linarith
      linarith
    intro μ l hl hlM
    have h := hfree (z₀ + (c₀ - c')) hw μ l hl hlM
    have heq : c₀ - (z₀ + (c₀ - c')) = c' - z₀ := by ring
    rwa [heq] at h
  have hunit' : g.ratioUnit (fastExtension D) y.2 *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * z' t) ≠ 0 := by
    have hcorr := (fastPoleRatio_corrections_small g Φ κ (fastExtension D) z'
      (fun t => (hz' t).le) y.2).1
    refine mul_ne_zero ?_ ?_
    · intro h0
      have h1 := hunit
      rw [h0, norm_zero] at h1
      nlinarith [κ.cutoff_pos]
    · intro h0
      have h1 : ‖(1 : ℂ) + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * z' t‖ = 0 := by
        rw [h0]; simp
      have h2 : (3 : ℝ) / 4 ≤
          ‖(1 : ℂ) + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * z' t‖ := by
        have h3 := norm_sub_norm_le (1 : ℂ)
          (-(∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * z' t))
        rw [sub_neg_eq_add, norm_neg, norm_one] at h3
        linarith
      linarith
  have hdom' : (c', (0 : ℂ), pt'.2.2.2) ∈
      mixedFastChartDomain S (fastCutoff κ.cutoff p) M (2 * κ.parameter) :=
    ⟨hchartcut, hsector', by norm_num, by linarith [κ.parameter_pos], hpf0, hpf0⟩
  have hmem : ((fastSlotShift g (fastOmega S : ℝ) ν v.1 z, y.2), pt') ∈
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
    refine ⟨hord, ?_, ?_, ?_, ?_, ?_, ?_, hunit⟩
    · exact lt_of_le_of_lt hamp' (by linarith [κ.amplitude_pos])
    · exact lt_of_lt_of_le hstate' (by linarith [κ.state_pos])
    · exact lt_of_lt_of_le hparam' (by linarith [κ.parameter_pos])
    · exact hz'
    · exact hunit'
    · intro _
      exact ⟨hratio.1, hdom', hfreepf⟩
  exact ⟨hmem, hamp', hstate', hparam', hslot32', hdom', hfreepf, hmargin, hpcut, hcsize⟩

end Hilbert16.MixedLayers
