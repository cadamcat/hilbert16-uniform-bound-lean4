import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightScalars
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Admission and exact transfer on the original right fraction

The independent source is fixed before the terminal cut. The original
middle estimates then supply its complete state tube and both full fast
amplitudes, with strict margins at the selected independent arguments.
Source: 10-terminal.tex:973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem right_point_mem_iff {reference δ M : ℝ} {χ : Space S.slow.count}
    {η : Space S.ordinaryDimension} {R : SegmentFieldRoom S reference χ η δ M}
    (Q : SegmentKernel R) (x : Space a) (k : ℕ) (T : ℝ) :
    segmentPoint C x reference (rightStart C x k) (rightActionLength C x k T) ∈ Q.room.domain ↔
      let (q, Q₀, δ₀, _, e, d, _, _) := C.layout x
      Q.room.thr < rightActionLength C x k T ∧
      ‖additiveLeftProfiles S.left S.leftPower q δ₀
        (additiveBActionPoint C x (rightStart C x k)) e‖ < Q.room.amp ∧
      ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀
        (additiveBActionPoint C x (additiveBActionLength C x - T)) d‖ < Q.room.amp ∧
      |additiveBActionState C x (rightStart C x k) - reference| < Q.room.inRad ∧
      ‖rightParameters C x k T - normalCenter S χ η δ M‖ < Q.room.pSlack := by
  have h := segmentPoint_layout C x reference (rightStart C x k) (rightActionLength C x k T)
  change (_, _, _, _, _) = _ at h
  have hq := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.1) h
  have he := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.1) h
  have hd := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.1) h
  have hz := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.2.1) h
  have hp := congrArg (fun v : LayerArguments S.left.count S.right.count (parameterCount S) => v.2.2.2.2) h
  dsimp only at hq he hd hz hp
  change (Q.room.thr < layerRate S.left.count S.right.count (parameterCount S) _ ∧
    ‖Hilbert16.TerminalAnnuli.layerLeft S.left.count S.right.count (parameterCount S) _‖ < Q.room.amp ∧
    ‖Hilbert16.TerminalAnnuli.layerRight S.left.count S.right.count (parameterCount S) _‖ < Q.room.amp ∧
    |layerInput S.left.count S.right.count (parameterCount S) _ - 0| < Q.room.inRad ∧
    ‖layerParam S.left.count S.right.count (parameterCount S) _ - normalCenter S χ η δ M‖ < Q.room.pSlack) ↔ _
  rw [hq, he, hd, hz, hp, right_segment_parameters C]
  have hsum : rightStart C x k + rightActionLength C x k T = additiveBActionLength C x - T := by
    unfold rightActionLength
    ring
  simp only [segmentLayout, hsum, sub_zero]

variable {C}

/-- Original data construct a right source and then a fixed terminal cut
above any prescribed lower bound. All admission and old state-tube
requirements are discharged on one original subsequence. -/
theorem InfiniteRatioCenterData.right_kernel_admission {x : ℕ → Space a}
    (D : InfiniteRatioCenterData C x) (hx : ∀ n, x n ∈ K.domain)
    (hr : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop)
    (k : ℕ) (hk : 2 ≤ k) (Tmin : ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : ℝ,
      ∃ (R : SegmentFieldRoom S D.reference (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)
        (Q : SegmentKernel R) (T : ℝ), Tmin ≤ T ∧ 0 < T ∧
        Tendsto (fun n => rightActionLength C (x (D.subsequence (σ n))) k T) atTop atTop ∧
        Tendsto (fun n => rightParameters C (x (D.subsequence (σ n))) k T) atTop
          (𝓝 (normalCenter S (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M)) ∧
        ∀ᶠ n in atTop,
          let old := x (D.subsequence (σ n))
          T ≤ rightStart C old k ∧ rightStart C old k ≤ additiveBActionLength C old - T ∧
          segmentPoint C old D.reference (rightStart C old k) (rightActionLength C old k T) ∈ Q.room.domain ∧
          (∀ u ∈ Icc T (additiveBActionLength C old - T),
            let (q, Q₀, δ₀, _, e, d, _, _) := C.layout old
            let v := additiveBActionPoint C old u
            |additiveBActionState C old u - D.reference| < Q.room.inRad / 2 ∧
            ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < Q.room.amp / 2 ∧
            ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀ v d‖ < Q.room.amp / 2) ∧
          Q.room.kernel.transfer (segmentPoint C old D.reference
            (rightStart C old k) (rightActionLength C old k T)) =
            additiveBActionState C old (additiveBActionLength C old - T) - D.reference := by
  obtain ⟨σ, hσ, M, _, R, Q, hconv⟩ := D.right_source hx hr k hk
  let ε := min Q.room.amp Q.room.inRad / 2
  have hε : 0 < ε := half_pos (lt_min Q.room.amp_pos Q.room.inRad_pos)
  have hεA : ε ≤ Q.room.amp / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεI : ε ≤ Q.room.inRad / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨Tm, hTm, hm⟩ := D.middle ε hε
  let T := max Tmin Tm
  have hT : 0 < T := hTm.trans_le (le_max_right _ _)
  have hTTm : Tm ≤ T := le_max_right _ _
  have hc := (hconv T hT.le).1
  have hp := (hconv T hT.le).2
  have hpbound : ∀ᶠ n in atTop,
      ‖rightParameters C (x (D.subsequence (σ n))) k T -
        normalCenter S (positiveSlow S.slow D.slowLimit) D.ordinaryLimit 0 M‖ < Q.room.pSlack := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hp Q.room.pSlack Q.room.pSlack_pos
  have hL : Tendsto (fun n => additiveBActionLength C (x (D.subsequence (σ n)))) atTop atTop :=
    (additive_infinite_ratio_clock_margins
      (fun n => (C.layout (x (D.subsequence (σ n)))).1)
      (fun n => (C.layout (x (D.subsequence (σ n)))).2.1) C.threshold C.threshold_large
      (fun n => ((C.admitted _).mp (hx _)).1)
      ((hr.comp D.strictMono.tendsto_atTop).comp hσ.tendsto_atTop)).2.1
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨σ, hσ, M, R, Q, T, le_max_left _ _, hT, hc, hp, ?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually hm, hpbound, hc.eventually_gt_atTop Q.room.thr,
    (hL.atTop_div_const hkp).eventually_ge_atTop T] with n hn hpn hrate hstart
  let old := x (D.subsequence (σ n))
  have hold : old ∈ K.domain := hx _
  change T ≤ rightStart C old k at hstart
  have hh : 0 ≤ rightActionLength C old k T := Q.room.thr_nonneg.trans hrate.le
  have hfit : rightStart C old k ≤ additiveBActionLength C old - T := by
    dsimp only [rightActionLength] at hh
    linarith only [hh]
  have hsum : rightStart C old k + rightActionLength C old k T = additiveBActionLength C old - T := by
    unfold rightActionLength
    ring
  have hfull : ∀ u ∈ Icc T (additiveBActionLength C old - T),
      let (q, Q₀, δ₀, _, e, d, _, _) := C.layout old
      let v := additiveBActionPoint C old u
      |additiveBActionState C old u - D.reference| < Q.room.inRad / 2 ∧
      ‖additiveLeftProfiles S.left S.leftPower q δ₀ v e‖ < Q.room.amp / 2 ∧
      ‖additiveRightProfiles S.right S.rightPower q Q₀ δ₀ v d‖ < Q.room.amp / 2 := by
    intro u hu
    have hum : u ∈ Icc Tm (additiveBActionLength C old - Tm) :=
      ⟨hTTm.trans hu.1, by linarith only [hu.2, hTTm]⟩
    have hb := hn.2 u hum
    exact ⟨hb.1.trans_le hεI, hb.2.1.trans_le hεA, hb.2.2.trans_le hεA⟩
  have hleft := hfull _ ⟨hstart, hfit⟩
  have hright := hfull _ ⟨hstart.trans hfit, le_rfl⟩
  have had : segmentPoint C old D.reference (rightStart C old k) (rightActionLength C old k T) ∈ Q.room.domain := by
    apply (right_point_mem_iff C Q old k T).mpr
    exact ⟨hrate, hleft.2.1.trans (half_lt_self Q.room.amp_pos),
      hright.2.2.trans (half_lt_self Q.room.amp_pos),
      hleft.1.trans (half_lt_self Q.room.inRad_pos), hpn⟩
  refine ⟨hstart, hfit, had, hfull, ?_⟩
  have heq := original_segment_transfer C R hold Q
    (s := rightStart C old k) (h := rightActionLength C old k T) (hT.le.trans hstart) hh
    (by linarith only [hsum, hT]) had ?_
  · change Q.room.solution (segmentPoint C old D.reference (rightStart C old k)
      (rightActionLength C old k T)) 1 = additiveBActionState C old (additiveBActionLength C old - T) - D.reference
    simpa only [hsum] using heq
  · intro t ht
    have hu : rightStart C old k + rightActionLength C old k T * t ∈ Icc T (additiveBActionLength C old - T) :=
      ⟨by linarith only [hstart, mul_nonneg hh ht.1],
        by linarith only [hsum, mul_le_of_le_one_right hh ht.2]⟩
    exact ((hfull _ hu).1.trans (half_lt_self Q.room.inRad_pos)).trans Q.room.inRad_lt_bound

end Hilbert16.RawPackets.AdditiveBActionNormalization
