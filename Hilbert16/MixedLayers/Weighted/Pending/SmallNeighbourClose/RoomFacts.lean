import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.PointFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallOmegaPos
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.Basic
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.PrefactorBound
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.SlotShift
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
/-!
# Shifted points near a separated band point keep the stage-false room of the next bin

Around a band point `y` with slots below `5/4` of the slot radius whose inverse ratio `h` is of bin size, inside the
retained sector and with the ratio `C = 1/h` separated from the pole lattices by `δ`, perturb the extracted slots by
at most `r`, keep the other slots, and shift the clocks and the coefficient point by `v` with `‖v‖ < r`,
`r = c₂ δ 2^{-p}`. The slots move by at most `T r`, the corrections by `T r / (8 κ.slot)`, so `h` moves relatively by
at most `2 T r / κ.slot` and `C` by at most `δ / (2 M)`: the shifted points lie in the joint wide room of stage `false`
at bin `p + 1`, keep half the separation, and their damping argument grows by at most the factor `3/2`.
Source: `08-mixed.tex:525–570,646–675,1130–1135`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A separation margin persists under a move of the point by at most `δ/(2M)`, `M` the lattice count. -/
theorem smallNeighbour_separated_of_close (S : MixedSpec) (ν : ℝ) {z z' : ℂ} {δ : ℝ}
    (hsep : (smallPoleLattices S ν).Separated z δ)
    (hclose : ‖z' - z‖ ≤ δ / (2 * (mixedRetainedLatticeBound S ν : ℝ))) :
    (smallPoleLattices S ν).Separated z' (δ / 2) := by
  intro i q
  have h := hsep i q
  have hM : (0 : ℝ) < (mixedRetainedLatticeBound S ν : ℝ) := by
    have : 1 ≤ mixedRetainedLatticeBound S ν := by unfold mixedRetainedLatticeBound; omega
    exact_mod_cast this
  have hi : ((smallPoleLattices S ν).multiple i : ℝ) ≤ (mixedRetainedLatticeBound S ν : ℝ) := by
    have hlt : i.val < mixedRetainedLatticeBound S ν := i.isLt
    simp only [smallPoleLattices]
    have : (i.val : ℝ) + 1 ≤ (mixedRetainedLatticeBound S ν : ℝ) := by exact_mod_cast hlt
    exact this
  have hi0 : 0 ≤ ((smallPoleLattices S ν).multiple i : ℝ) := ((smallPoleLattices S ν).multiple_positive i).le
  have e : ((smallPoleLattices S ν).multiple i : ℂ) * z' - (((smallPoleLattices S ν).offset i +
      (smallPoleLattices S ν).period i * q : ℝ) : ℂ) =
      (((smallPoleLattices S ν).multiple i : ℂ) * z - (((smallPoleLattices S ν).offset i +
        (smallPoleLattices S ν).period i * q : ℝ) : ℂ)) + ((smallPoleLattices S ν).multiple i : ℂ) * (z' - z) := by
    ring
  rw [e]
  have h2 : ‖((smallPoleLattices S ν).multiple i : ℂ) * (z' - z)‖ ≤ δ / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi0]
    calc ((smallPoleLattices S ν).multiple i : ℝ) * ‖z' - z‖ ≤
          (mixedRetainedLatticeBound S ν : ℝ) * (δ / (2 * (mixedRetainedLatticeBound S ν : ℝ))) :=
          mul_le_mul hi hclose (norm_nonneg _) hM.le
      _ = δ / 2 := by field_simp
  have := norm_sub_norm_le (((smallPoleLattices S ν).multiple i : ℂ) * z - (((smallPoleLattices S ν).offset i +
    (smallPoleLattices S ν).period i * q : ℝ) : ℂ)) (-(((smallPoleLattices S ν).multiple i : ℂ) * (z' - z)))
  rw [sub_neg_eq_add, norm_neg] at this
  linarith

set_option maxHeartbeats 3200000 in
/-- Shifted points within `c₂ δ 2^{-p}` of a separated band point of bin size (early slots perturbed, the others
frozen) lie in the joint wide room of stage `false` at bin `p + 1`, keep half the separation and a comparable inverse
ratio; their damping argument grows by at most `3/2`, their slots stay below `3/2` of the slot radius, and their charge
and clock prefactors are bounded. Source: `08-mixed.tex:525–570,646–675,1130–1135`. -/
theorem smallNeighbour_polydisc_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (ν : ℝ) :
    ∃ (c₂ Kp : ℝ), 0 < c₂ ∧ 0 ≤ Kp ∧ ∀ (p : ℤ) (δ : ℝ), 1 ≤ (2 : ℝ) ^ p → 0 < δ → δ ≤ 1 →
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ (fastChartData A).ordinaryDomain →
      y.2 ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) →
      (∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot) →
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 →
      7 / (36 * ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p) / 2 ≤
        ‖smallInverseRatio g (fastExtension D) y‖ →
      ‖smallInverseRatio g (fastExtension D) y‖ ≤
        2 * (6 / ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p) →
      ‖smallInverseRatio g (fastExtension D) y‖ ≤ 9 / 8 * smallPoleInverseRadius S ν →
      -‖smallInverseRatio g (fastExtension D) y‖ / 3 ≤ (smallInverseRatio g (fastExtension D) y).re →
      (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value y) δ →
      ∀ (early : Fin (Fintype.card (FastSlotIndex g)) → Prop) [DecidablePred early],
      ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot →
      ¬ early (fastSlotEquiv g ⟨.shift, trivial⟩) →
      ∀ x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ c₂ * δ * (2 : ℝ) ^ (-p)) →
      ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < c₂ * δ * (2 : ℝ) ^ (-p) →
      ((smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2),
          fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈
        smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false (p + 1) ∧
      (smallPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
        (smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2)) (δ / 2) ∧
      ‖smallInverseRatio g (fastExtension D) y‖ / 2 ≤
        ‖smallInverseRatio g (fastExtension D)
          (smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t), y.2)‖ ∧
      2 * ‖fastSlotAt g (smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t)) .shift trivial‖ ≤
        3 * ‖fastSlotAt g y.1 .shift trivial‖ ∧
      2 * ‖fastSlotAt g (smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t)) .shift trivial‖ ≤ 1 ∧
      ‖smallChargeFactor g ν (smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t))‖ *
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            ‖smallClockPrefactor g ν l (smallSlotShift g ν v.1 (fun t => if early t then x.1 t else y.1 t))‖ ≤
        Kp := by
  classical
  obtain ⟨Ks, hKs0, hKs⟩ := smallSlotShift_sub_le g ν
  obtain ⟨Kp, hKp0, hKp⟩ := smallClockPrefactor_sum_le g ν
  have hslot := κ.slot_pos
  have hslotle := κ.slot_le
  have hcut := κ.cutoff_pos
  set β := mixedContourBase (mixedRoomData S) with hβdef
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  set rpt : ℝ := min G.amplitude (min G.inputRadius G.parameterRadius) / (64 * β) with hrpt
  have hrpt0 : 0 < rpt := by
    have := G.amplitude_positive; have := G.input_positive; have := G.parameter_positive
    positivity
  set Mr : ℝ := (mixedRetainedLatticeBound S ν : ℝ) with hMr
  have hMr1 : 1 ≤ Mr := by
    have : 1 ≤ mixedRetainedLatticeBound S ν := by unfold mixedRetainedLatticeBound; omega
    rw [hMr]; exact_mod_cast this
  set R := g.leadingCoeff 0 / g.leadingCoeff 1 with hR
  have hRpos : 0 < R := div_pos (g.leading_pos 0) (g.leading_pos 1)
  set cL : ℝ := 7 / (36 * (R * Real.exp (3 * κ.backgroundBound))) with hcL
  have hcL0 : 0 < cL := by positivity
  set ω : ℝ := (smallOmega S : ℝ) with hω
  have hω0 : 0 < ω := smallOmega_pos S
  set T : ℝ := 1 + 2 * Ks * κ.slot with hT
  have hT1 : 1 ≤ T := by have := mul_nonneg hKs0 hslot.le; linarith
  set c₂ : ℝ := min (1 / 2) (min rpt (min (κ.slot / (64 * T)) (min (1 / (4 * (1 + |ω|)))
    (κ.slot * cL / (64 * T * Mr))))) with hc₂
  have hc₂0 : 0 < c₂ := lt_min (by norm_num) (lt_min hrpt0 (lt_min (by positivity) (lt_min (by positivity)
    (by positivity))))
  have hc₂h : c₂ ≤ 1 / 2 := min_le_left _ _
  have hc₂rpt : c₂ ≤ rpt := (min_le_right _ _).trans (min_le_left _ _)
  have hc₂T : c₂ ≤ κ.slot / (64 * T) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₂ω : c₂ ≤ 1 / (4 * (1 + |ω|)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc₂C : c₂ ≤ κ.slot * cL / (64 * T * Mr) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨c₂, Kp, hc₂0, hKp0, ?_⟩
  intro p δ hp1 hδ hδ1 y hord hyb hyslot hyinv hhlo hhhi hhρ hhre hsep early _ hinvE hshE x hx2 hxslot v hv
  set r : ℝ := c₂ * δ * (2 : ℝ) ^ (-p) with hr
  have hT0p := (zpow_pos (by norm_num : (0 : ℝ) < 2) (-p))
  have hTm1 : (2 : ℝ) ^ (-p) ≤ 1 := by
    rw [zpow_neg]; exact inv_le_one_of_one_le₀ hp1
  have hr0 : 0 ≤ r := by positivity
  have hrc : r ≤ c₂ := by
    calc r = c₂ * (δ * (2 : ℝ) ^ (-p)) := by ring
      _ ≤ c₂ * (1 * 1) := by gcongr
      _ = c₂ := by ring
  set zf : Fin (Fintype.card (FastSlotIndex g)) → ℂ := fun t => if early t then x.1 t else y.1 t with hzf
  set z' := smallSlotShift g ν v.1 zf with hz'
  have hv1 : ‖v.1‖ ≤ r := (norm_fst_le v).trans hv.le
  have hv2 : ‖v.2‖ < rpt := ((norm_snd_le v).trans_lt hv).trans_le (hrc.trans hc₂rpt)
  -- the slots
  have hzfy : ∀ t, ‖zf t - y.1 t‖ ≤ r := by
    intro t
    by_cases ht : early t
    · simp only [hzf, ht, if_true]; exact hxslot t
    · simp only [hzf, ht, if_false, sub_self, norm_zero]; exact hr0
  have hzfb : ∀ t, ‖zf t‖ ≤ 2 * κ.slot := by
    intro t
    have h1 := norm_le_norm_add_norm_sub' (zf t) (y.1 t)
    have h2 := hzfy t
    have h3 := hyslot t
    have h4 : r ≤ κ.slot / 64 := hrc.trans (hc₂T.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith))
    linarith
  have hsh := hKs r (2 * κ.slot) hr0 (hrc.trans (hc₂h.trans (by norm_num))) (by positivity) v.1 zf hv1 hzfb
  have hz'y : ∀ t, ‖z' t - y.1 t‖ ≤ T * r := by
    intro t
    have e : z' t - y.1 t = (z' t - zf t) + (zf t - y.1 t) := by ring
    rw [e]
    calc ‖(z' t - zf t) + (zf t - y.1 t)‖ ≤ Ks * r * (2 * κ.slot) + r := (norm_add_le _ _).trans
          (add_le_add (hsh t) (hzfy t))
      _ = T * r := by rw [hT]; ring
  have hTr : T * r ≤ κ.slot / 64 := by
    calc T * r ≤ T * c₂ := by gcongr
      _ ≤ T * (κ.slot / (64 * T)) := by gcongr
      _ = κ.slot / 64 := by field_simp
  have hz'b : ∀ t, ‖z' t‖ ≤ 3 / 2 * κ.slot := by
    intro t
    have h1 := norm_le_norm_add_norm_sub' (z' t) (y.1 t)
    have h2 := hz'y t
    have h3 := hyslot t
    linarith
  -- the inverse ratio
  have hinvz : z' (fastPoleRatio g (fastExtension D)).inverseSlot = y.1 (fastPoleRatio g (fastExtension D)).inverseSlot := by
    rw [hz', smallStage_slotShift_inverse g (fastExtension D) ν v.1 zf]
    simp only [hzf, hinvE, if_false]
  set η : ℝ := T * r / (8 * κ.slot) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 512 := by
    rw [hη, div_le_iff₀ (by positivity)]
    linarith
  have hθd : ∀ c : Fin 2, ‖(1 + smallTheta g c z') - (1 + smallTheta g c y.1)‖ ≤ η := by
    intro c
    rw [add_sub_add_left_eq_sub]
    exact smallStage_theta_sub_le g κ c z' y.1 hz'y
  have hθy : ∀ c : Fin 2, 1 / 2 ≤ ‖1 + smallTheta g c y.1‖ := by
    intro c
    have := (smallNeighbour_theta_bounds g κ c y.1 (by norm_num : (0 : ℝ) ≤ 5 / 4) hyslot).1
    linarith
  have hyb2 : y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := Metric.ball_subset_closedBall hyb
  obtain ⟨hU1, _, hU4096⟩ := smallStage_ratioUnit_ball g κ y.2 hyb2
  have hU0 : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hU4096
    linarith
  have hpert := smallStage_quotient_perturb hη0 (by linarith) (a := y.1 (fastPoleRatio g (fastExtension D)).inverseSlot)
    (a' := y.1 (fastPoleRatio g (fastExtension D)).inverseSlot) (u := g.ratioUnit (fastExtension D) y.2)
    (u' := g.ratioUnit (fastExtension D) y.2) (by simp; positivity) (by simp; positivity) (hθd 1) (hθd 0) (hθy 1)
    (hθy 0) hU0
  have hhz : smallInverseRatio g (fastExtension D) (z', y.2) =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot * (1 + smallTheta g 1 z') /
        (g.ratioUnit (fastExtension D) y.2 * (1 + smallTheta g 0 z')) := by
    rw [smallStage_inverseRatio_eq]
    simp only
    rw [hinvz]
  rw [← hhz, ← smallStage_inverseRatio_eq g (fastExtension D) y] at hpert
  set h₀ := smallInverseRatio g (fastExtension D) y with hh₀
  set h' := smallInverseRatio g (fastExtension D) (z', y.2) with hh'
  have hh0pos : 0 < ‖h₀‖ := lt_of_lt_of_le (by positivity) hhlo
  have hmove : ‖h' - h₀‖ ≤ 16 * η * ‖h₀‖ := hpert
  have hmove' : ‖h' - h₀‖ ≤ ‖h₀‖ / 32 := hmove.trans (by nlinarith)
  have hh'lo : ‖h₀‖ / 2 ≤ ‖h'‖ := by
    have := norm_sub_norm_le h₀ h'
    rw [norm_sub_rev] at this
    linarith
  have hh'hi : ‖h'‖ ≤ 33 / 32 * ‖h₀‖ := by
    have := norm_le_norm_add_norm_sub' h' h₀
    linarith
  have hh'pos : 0 < ‖h'‖ := by linarith
  -- the ratio
  have hC : ‖(fastPoleRatio g (fastExtension D)).value (z', y.2) - (fastPoleRatio g (fastExtension D)).value y‖ ≤
      δ / (2 * Mr) := by
    rw [smallStage_value_eq_inv g (fastExtension D) (z', y.2), smallStage_value_eq_inv g (fastExtension D) y]
    rw [← hh', ← hh₀]
    have h0 : h₀ ≠ 0 := norm_pos_iff.mp hh0pos
    have h1 : h' ≠ 0 := norm_pos_iff.mp hh'pos
    have e1 : h'⁻¹ - h₀⁻¹ = (h₀ - h') / (h' * h₀) := by field_simp
    rw [e1, norm_div, norm_mul, norm_sub_rev]
    have h2p : (2 : ℝ) ^ (-p) = ((2 : ℝ) ^ p)⁻¹ := zpow_neg _ _
    have hp0 : (0 : ℝ) < 2 ^ p := by positivity
    calc ‖h' - h₀‖ / (‖h'‖ * ‖h₀‖) ≤ 16 * η * ‖h₀‖ / (‖h₀‖ / 2 * ‖h₀‖) :=
          div_le_div₀ (by positivity) hmove (by positivity) (mul_le_mul_of_nonneg_right hh'lo (norm_nonneg _))
      _ = 32 * η / ‖h₀‖ := by field_simp; ring
      _ ≤ 32 * η / (cL * (2 : ℝ) ^ (-p) / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hhlo
      _ = 8 * T * c₂ * δ / (κ.slot * cL) := by rw [hη, hr, h2p]; field_simp; ring
      _ ≤ δ / (2 * Mr) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : c₂ * (64 * T * Mr) ≤ κ.slot * cL := by
            have := mul_le_mul_of_nonneg_right hc₂C (by positivity : (0 : ℝ) ≤ 64 * T * Mr)
            rwa [div_mul_cancel₀ _ (by positivity)] at this
          have h2 : 0 ≤ δ * (κ.slot * cL) := by positivity
          calc 8 * T * c₂ * δ * (2 * Mr) = δ * (c₂ * (64 * T * Mr)) / 4 := by ring
            _ ≤ δ * (κ.slot * cL) / 4 := by gcongr
            _ ≤ δ * (κ.slot * cL) := by linarith
  have hsep' := smallNeighbour_separated_of_close S ν hsep hC
  -- the damping argument
  have hD : 2 * ‖fastSlotAt g z' .shift trivial‖ ≤ 3 * ‖fastSlotAt g y.1 .shift trivial‖ := by
    have hsym : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩) = ⟨.shift, trivial⟩ :=
      Equiv.symm_apply_apply _ _
    have hrw : fastSlotAt g z' .shift trivial = fastSlotAt g y.1 .shift trivial *
        Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v.1 (otherMixedClock 0)) := by
      unfold fastSlotAt
      rw [hz']
      simp only [smallSlotShift, fastSlotShift, hsym, hzf, hshE, if_false]
    rw [hrw, norm_mul]
    have hcs : ‖fastClockShift v.1 (otherMixedClock 0)‖ ≤ r := by
      unfold fastClockShift
      split_ifs
      · exact (norm_fst_le v.1).trans hv1
      · exact (norm_snd_le v.1).trans hv1
    have he : ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v.1 (otherMixedClock 0))‖ ≤ 3 / 2 := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(smallOmega S : ℝ)| * ‖fastClockShift v.1 (otherMixedClock 0)‖ ≤ 1 / 4 := by
        calc |(smallOmega S : ℝ)| * ‖fastClockShift v.1 (otherMixedClock 0)‖ ≤ |ω| * c₂ := by
              gcongr; exact hcs.trans hrc
          _ ≤ |ω| * (1 / (4 * (1 + |ω|))) := by gcongr
          _ ≤ 1 / 4 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [abs_nonneg ω]
      calc Real.exp (|(smallOmega S : ℝ)| * ‖fastClockShift v.1 (otherMixedClock 0)‖) ≤ Real.exp (1 / 4) :=
            Real.exp_le_exp.mpr h1
        _ ≤ 3 / 2 := by
            have h1 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have h2 : Real.exp 1 < 3 := Real.exp_one_lt_three
            by_contra hc
            push_neg at hc
            have h3 : (3 / 2 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) hc.le 4
            nlinarith
    nlinarith [norm_nonneg (fastSlotAt g y.1 .shift trivial)]
  have hD1 : 2 * ‖fastSlotAt g z' .shift trivial‖ ≤ 1 := by
    have := hz'b (fastSlotEquiv g ⟨.shift, trivial⟩)
    unfold fastSlotAt
    nlinarith
  have hθz : ∀ c : Fin 2, ‖smallTheta g c z'‖ ≤ 1 / 2 := fun c => by
    have h1 := smallStage_theta_le g κ c z' hz'b
    have e : 3 / 2 * κ.slot / (8 * κ.slot) = 3 / 16 := by field_simp; ring
    rw [e] at h1
    linarith
  have hz'1 : ∀ t, ‖z' t‖ ≤ 1 := fun t => (hz'b t).trans (by linarith)
  have hKpz := hKp z' hz'1 (hθz 0) (hθz 1)
  have hone : ∀ c : Fin 2, 1 + smallTheta g c z' ≠ 0 := by
    intro c h0
    have e : smallTheta g c z' = -1 := by linear_combination h0
    have := hθz c
    rw [e, norm_neg, norm_one] at this
    norm_num at this
  have hcover : fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G := κ.coefficient_cover y.2 hyb
  have hpt := smallStage_coefficientRoom_add G hcover hv2
  -- the retained radius, the sector and the budget
  have hσ : (0 : ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) := Nat.cast_nonneg _
  have hcneg : 0 ≤ mixedNegativeSlopeConstant S := by
    unfold mixedNegativeSlopeConstant; positivity
  have hretpos : 0 < mixedRetainedRadius S := by unfold mixedRetainedRadius; positivity
  have hret4 : mixedRetainedRadius S ≤ 1 / 4 := by
    unfold mixedRetainedRadius
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hρdef : smallPoleInverseRadius S ν * (8 * (1 + (mixedSmallSlopeShift S ν : ℝ))) = mixedRetainedRadius S := by
    unfold smallPoleInverseRadius; field_simp
  have hh'ρ : ‖h'‖ * (8 * (1 + (mixedSmallSlopeShift S ν : ℝ))) ≤ 297 / 256 * mixedRetainedRadius S := by
    rw [← hρdef]
    have h1 : ‖h'‖ ≤ 297 / 256 * smallPoleInverseRadius S ν := by
      calc ‖h'‖ ≤ 33 / 32 * ‖h₀‖ := hh'hi
        _ ≤ 33 / 32 * (9 / 8 * smallPoleInverseRadius S ν) := by gcongr
        _ = 297 / 256 * smallPoleInverseRadius S ν := by ring
    have h8 : 0 ≤ 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) := by positivity
    nlinarith
  have hRret : ‖h'‖ < mixedRetainedRadius S := by
    have h8 : 8 ≤ 8 * (1 + (mixedSmallSlopeShift S ν : ℝ)) := by nlinarith
    nlinarith [norm_nonneg h']
  have hre' : -‖h'‖ / 2 < h'.re := by
    have h1 : h₀.re - ‖h' - h₀‖ ≤ h'.re := by
      have := Complex.abs_re_le_norm (h' - h₀)
      rw [Complex.sub_re] at this
      have := neg_abs_le (h'.re - h₀.re)
      linarith
    have h2 : ‖h₀‖ - ‖h' - h₀‖ ≤ ‖h'‖ := by
      have := norm_sub_norm_le h₀ h'
      rw [norm_sub_rev h₀ h'] at this
      linarith
    nlinarith
  have hden : 0 < mixedRateDenominator S := I.costs.denominator_positive
  have hq1 : (1 : ℝ) ≤ (mixedRateDenominator S : ℝ) := by exact_mod_cast hden
  have hbudget : 4 * ((fastCutoff κ.cutoff (p + 1) : ℝ) + (mixedSmallSlopeShift S ν : ℝ)) * ‖h'‖ <
      (mixedRateDenominator S : ℝ) := by
    have hfc : ((fastCutoff κ.cutoff (p + 1) : ℕ) : ℝ) ≤ κ.cutoff * (2 * (2 : ℝ) ^ p) + 1 := by
      unfold fastCutoff
      push_cast
      have e : (2 : ℝ) ^ (p + 1) = 2 * 2 ^ p := by rw [zpow_add₀ two_ne_zero, zpow_one]; ring
      rw [e]
      have := Nat.floor_le (show 0 ≤ κ.cutoff * (2 * (2 : ℝ) ^ p) by positivity)
      linarith
    have hp0 : (0 : ℝ) < 2 ^ p := by positivity
    have h2p : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by rw [zpow_neg, mul_inv_cancel₀ hp0.ne']
    have hcs := κ.cutoff_small
    have hE := Real.exp_pos (-3 * κ.backgroundBound)
    have h1 : 4 * (κ.cutoff * (2 * (2 : ℝ) ^ p)) * ‖h'‖ ≤ 1 / 4 := by
      have hh : ‖h'‖ ≤ 33 / 32 * (2 * (6 / (R * Real.exp (-3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p)) :=
        hh'hi.trans (by gcongr)
      have e : 4 * (κ.cutoff * (2 * (2 : ℝ) ^ p)) *
          (33 / 32 * (2 * (6 / (R * Real.exp (-3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p))) =
          99 * κ.cutoff / (R * Real.exp (-3 * κ.backgroundBound)) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (-p)) := by
        field_simp; ring
      have hle : 99 * κ.cutoff / (R * Real.exp (-3 * κ.backgroundBound)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc 4 * (κ.cutoff * (2 * (2 : ℝ) ^ p)) * ‖h'‖ ≤ 4 * (κ.cutoff * (2 * (2 : ℝ) ^ p)) *
            (33 / 32 * (2 * (6 / (R * Real.exp (-3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p))) := by gcongr
        _ = 99 * κ.cutoff / (R * Real.exp (-3 * κ.backgroundBound)) := by rw [e, h2p, mul_one]
        _ ≤ 1 / 4 := hle
    have h2 : 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖h'‖ ≤ 1 / 4 := by nlinarith
    have h3 : 4 * ((fastCutoff κ.cutoff (p + 1) : ℝ) + (mixedSmallSlopeShift S ν : ℝ)) * ‖h'‖ ≤
        4 * (κ.cutoff * (2 * (2 : ℝ) ^ p)) * ‖h'‖ + 4 * (1 + (mixedSmallSlopeShift S ν : ℝ)) * ‖h'‖ := by
      nlinarith [norm_nonneg h']
    linarith
  have hadm : (smallPoleLattices S ν).Admissible ((fastPoleRatio g (fastExtension D)).value (z', y.2)) :=
    ⟨δ / 2, by positivity, hsep'⟩
  have hinv' : z' (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 := by rw [hinvz]; exact hyinv
  refine ⟨⟨hord, hpt, fun t => lt_of_le_of_lt (hz'b t) (by linarith), ?_, ?_,
    fun _ => ⟨hinv', hRret, hre', hbudget, hadm⟩, by linarith⟩, hsep', hh'lo, hD, hD1, hKpz⟩
  · rw [smallStage_numerator_eq g (fastExtension D) (z', y.2)]
    exact mul_ne_zero hU0 (hone 0)
  · rw [smallStage_denominator_eq g (fastExtension D) (z', y.2)]
    exact hone 1

end Hilbert16.MixedLayers
