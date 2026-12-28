import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundChildWeights
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
/-!
# Background child estimates from joint frame bounds

Source: 03-separation.tex:149–172; 04-calculus.tex:141–158,288–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem labelGrowth_castCore {D : PacketCore Tag F n b}
    {X L : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b X ι}
    {E : ∀ i, PacketEvaluation D (T.test i)} {K : ℝ} (h : D = C)
    (hgrowth : PacketLabelGrowth T E L K) :
    PacketLabelGrowth T (fun i => evaluationCastCore h (E i)) L K := by
  subst D
  exact hgrowth

private theorem labelGrowth_abs {X L : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b X ι} {E : ∀ i, PacketEvaluation C (T.test i)}
    {K : ℝ} (hgrowth : PacketLabelGrowth T E L K) : PacketLabelGrowth T E L |K| := by
  obtain ⟨H, hprov, h⟩ := hgrowth
  have hown (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
      K * (((T.test i).geometry.determination sign j).scale j z).re +
          K * (T.test i).path.enteringExceptional j ≤
        |K| * (((T.test i).geometry.determination sign j).scale j z).re +
          |K| * (T.test i).path.enteringExceptional j :=
    add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (packetTestScale_nonneg _ _ _ _ hz))
      (mul_le_mul_of_nonneg_right (le_abs_self _) ((T.test i).path.enteringExceptional_nonnegative j))
  have hside (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
      K * (((T.test i).geometry.determination sign j).scale j z).re ≤
        |K| * (((T.test i).geometry.determination sign j).scale j z).re :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (packetTestScale_nonneg _ _ _ _ hz)
  refine ⟨H, hprov, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α word hw z hz
    exact (h.raw_growth i sign j α word hw z hz).trans (hown i sign j z hz.1.1.1)
  · intro i sign j α word hw z hz use
    exact (h.side_growth i sign j α word hw z hz use).trans (hside i sign j z hz.1.1)
  · intro i sign j α l hα word hw z hz hr use
    exact (h.background_raw_growth i sign j α l hα word hw z hz hr use).trans (hown i sign j z hz.1)
  · intro i sign j α l hα word hw z hz hr use
    exact (h.background_raw_side i sign j α l hα word hw z hz hr use).trans (hside i sign j z hz.1)

variable (R X O : PacketRequest m n k b)
  (hbg : (frameBackgroundSourceRequest C R).Refines X) (hXO : X.Refines O)
  {ι : Type} (T : ControlledPacketTests F b O ι) {u : ℕ} (Z : Fin u → FrameAtom C)
  (seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i))
  (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True))
  (c₀ : Fin u) (hc₀ : (Z c₀).core = C)
  (G₀ : PacketRequest m n k b → ℝ) (hG₀ : B.growthBound c₀ = G₀)

local notation "Tin" => T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl
local notation "Ctx" => frameJointContext B c₀ hc₀
local notation "Bg" => frameBackgroundSourceRequest C R

include hbg hG₀ in
/-- Joint frame estimates supply every required weighted background child with one threshold
and constant on the admitted fringe. Source: 04-calculus.tex:46–77,95–158,288–313. -/
theorem frameJointBackgroundChildren_with_terminal_tail
    (hside : 4 * (|G₀ Bg| + 1) / frameBackgroundMargin C R ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ T.threshold.comparisons, e.1 = v.1) ∧
      (∀ i x, H.Ready (T.test i).path x → B.commonThreshold.Ready (T.test i).path x) ∧
      (m = 1 → PaidByNumericalTail T B.commonThreshold H) ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → t.Matches sign j 0 → ∀ a ∈
          (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
          t.budget < a → ∀ i (word : List (ComplexDerivativeSlot (n + k))),
            word ∈ R.derivatives → ∀ z ∈ ((T.test i).geometry.room sign j).fringe,
              (T.test i).InWindow H z.re →
              ‖((wordSplits word).map fun uv => transitionWeightJet (Ctx i) sign j a uv.1 z *
                ((Ctx i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet uv.2 z).sum‖ ≤
                D * Real.exp (-t.budget *
                  (((T.test i).geometry.determination sign j).scale j z).re) := by
  have hg : PacketLabelGrowth Tin Ctx Bg (G₀ Bg) := by
    have h := B.growth c₀ Bg (frameOverlay_refines_left hbg hXO)
    rw [hG₀] at h
    exact labelGrowth_castCore hc₀ h
  let Bctx := boundsCastCore hc₀ (B.bounds c₀)
  obtain ⟨H₀, D, hD, hprov₀, terminal, hbound⟩ := frameBackgroundChildren_weighted_bound_with_terminal_tail
    R (X.frameOverlay O) (frameOverlay_refines_left hbg hXO) Tin Ctx |G₀ Bg|
      (abs_nonneg _) (labelGrowth_abs hg) Bctx hside
  let H : RateThreshold m := ⟨B.commonThreshold.comparisons ++ H₀.comparisons⟩
  have r_common (i : ι) (x : ℝ) (hr : H.Ready (T.test i).path x) :
      B.commonThreshold.Ready (T.test i).path x := fun e he => hr e (List.mem_append_left _ he)
  refine ⟨H, D, hD, ?_, r_common, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.common_threshold_expressions e he
    · exact hprov₀ e he
  · intro oneBand
    refine ⟨H₀, fun d hd => terminal oneBand d hd, ?_⟩
    intro i v base late
    exact (RateThreshold.ready_append B.commonThreshold H₀).mpr ⟨base, late⟩
  · intro l sign j t ht matchAt a ha habove i word hw z hz time
    have hr := time.2
    have r₀ : H₀.Ready (T.test i).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    have rb : Bctx.threshold.Ready (T.test i).path z.re := by
      rw [boundsCastCore_threshold]
      exact B.bounds_ready c₀ i z.re (r_common i z.re hr)
    refine hbound l sign j t ht matchAt a ha habove i word hw z ?_ ⟨time.1,rb⟩ r₀
    change z ∈ (((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).geometry.room sign j).fringe
    rwa [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]

include hbg hG₀ in
/-- Joint frame bounds for every required weighted background child. -/
theorem frameJointBackgroundChildren
    (hside : 4 * (|G₀ Bg| + 1) / frameBackgroundMargin C R ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ T.threshold.comparisons, e.1 = v.1) ∧
      (∀ i x, H.Ready (T.test i).path x → B.commonThreshold.Ready (T.test i).path x) ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → t.Matches sign j 0 → ∀ a ∈
          (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
          t.budget < a → ∀ i (word : List (ComplexDerivativeSlot (n + k))),
            word ∈ R.derivatives → ∀ z ∈ ((T.test i).geometry.room sign j).fringe,
              (T.test i).InWindow H z.re →
              ‖((wordSplits word).map fun uv => transitionWeightJet (Ctx i) sign j a uv.1 z *
                ((Ctx i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet uv.2 z).sum‖ ≤
                D * Real.exp (-t.budget *
                  (((T.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨H, D, hD, hprov, ready, _, bound⟩ :=
    frameJointBackgroundChildren_with_terminal_tail R X O hbg hXO T Z seed B c₀ hc₀ G₀ hG₀ hside
  exact ⟨H, D, hD, hprov, ready, bound⟩

end Hilbert16.FramePolynomial
