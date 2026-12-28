import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FrameCoverage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawGrowth
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Growth and common safe columns of a frame polynomial

Source: 03-separation.tex:149–172; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem boundsCastCore_safeColumn {D : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation D (T.test i)} (h : D = C)
    (B : DifferentiatedPacketBounds T E) (i : ι) (v : ℝ)
    (hcol : SafeColumn (E i) B.threshold B.constant v) :
    SafeColumn (evaluationCastCore h (E i)) (boundsCastCore h B).threshold
      (boundsCastCore h B).constant v := by
  subst D
  exact hcol

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι) {u : ℕ} (Z : Fin u → FrameAtom C)
  (seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i))
  (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True))
  (c₀ : Fin u) (hc₀ : (Z c₀).core = C)
  (inp : Fin s → Fin u) (hinp : ∀ e, (Z (inp e)).core = A.core e)
  (hseed : ∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j)

local notation "Ctx" => frameJointContext B c₀ hc₀
local notation "Inputs" => frameJointInputs A B inp hinp
local notation "Bins" => frameJointInputBounds A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands
local notation "Tout" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl

/-- Joint frame bounds give all requested raw growth and preserve every simultaneous
safe column, including its entering-collar estimates. The common threshold
covers the operands of each occurrence, with the original contour window.
Source: 03-separation.tex:91–172 and 04-calculus.tex:46–77,95–158,245–313. -/
theorem frameJointPacketGrowth_with_tail :
    ∃ (H : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      PaidByNumericalTail T B.commonThreshold H ∧
      PacketLabelGrowthAt Tout Output (R.frameOverlay O) H K ∧
      ∀ i v, (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) →
        SafeColumn (Output i) H K v := by
  classical
  let Bctx := boundsCastCore hc₀ (B.bounds c₀)
  let C_in : ℝ := ∑ e : Fin s, |(Bins e).constant|
  have hCe : ∀ e, (Bins e).constant ≤ C_in := fun e =>
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun e : Fin s => |(Bins e).constant|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  let Kraw := polyGrowthConst A p (polyGrowthLabels R) R.derivatives C_in 1
  let K := max 1 (max Kraw Bctx.constant)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKraw : Kraw ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKctx : Bctx.constant ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let H : RateThreshold m := ⟨B.commonThreshold.comparisons ++ (polyScaleOneThreshold T).comparisons⟩
  have r_common : ∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v :=
    fun _ _ hr e he => hr e (List.mem_append_left _ he)
  have numeric : PaidByNumericalTail T B.commonThreshold H := by
    refine ⟨polyScaleOneThreshold T, ?_, ?_⟩
    · intro d hd
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
      exact Or.inl ⟨j, rfl⟩
    · intro i v shared scale
      exact (RateThreshold.ready_append B.commonThreshold (polyScaleOneThreshold T)).mpr ⟨shared, scale⟩
  have r_one : ∀ i v, H.Ready (T.test i).path v →
      (polyScaleOneThreshold T).Ready (T.test i).path v :=
    fun _ _ hr e he => hr e (List.mem_append_right _ he)
  have r_ctx : ∀ i v, H.Ready (T.test i).path v → Bctx.threshold.Ready (T.test i).path v := by
    intro i v hr
    change (boundsCastCore hc₀ (B.bounds c₀)).threshold.Ready (T.test i).path v
    rw [boundsCastCore_threshold]
    exact B.bounds_ready c₀ i v (r_common i v hr)
  have r_in : ∀ e i v, H.Ready (T.test i).path v →
      (Bins e).threshold.Ready (T.test i).path v := by
    intro e i v hr
    change (boundsCastCore (hinp e) (B.bounds (inp e))).threshold.Ready (T.test i).path v
    rw [boundsCastCore_threshold]
    exact B.bounds_ready (inp e) i v (r_common i v hr)
  have hRX : R.Refines X := ((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  have hRR := PacketRequest.frameOverlay_mono_left O hRX
  have hwords : ∀ word, word ∈ R.derivatives → ∀ v, v.Sublist word →
      v ∈ (X.frameOverlay O).derivatives :=
    fun word hw v hv => hRX.2.2.1 (R.derivatives_sublist word hw v hv)
  have huse : ∀ sign j α l, RequestedBackgroundLabel (R.frameOverlay O) sign j α l →
      RequestedBackgroundLabel (X.frameOverlay O) sign j α l := by
    rintro sign j α l ⟨use, hu, hs, hb, hl⟩
    exact ⟨use, hRR.2.2.2.1 use hu, hs, hb, hl⟩
  have rooms (i : ι) (sign : Bool) (j : Fin m) :
      ((T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl).test i).geometry.room sign j = (T.test i).geometry.room sign j :=
    (T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hRO) rfl sign j
  have roomsIn (i : ι) (sign : Bool) (j : Fin m) :
      ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i).geometry.room sign j = (T.test i).geometry.room sign j :=
    (T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl sign j
  have hout := framePolyOverlay_raw_growth A p R X O hsrc hXO hRO T Ctx Inputs Bands
  have covered := frameJointOutputCoverage A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
  have mem (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ)
      (time : ((Tout).test i).InWindow H z.re)
      (use : ((Tout).test i).MainDemandAt (R.frameOverlay O) sign ⟨j.castSucc,α⟩ z) :
      z ∈ (Output i).domain sign ⟨j.castSucc,α⟩ :=
    (covered i z ⟨time.1, r_common i z.re time.2⟩).1 _ _ use
  have factor (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ)
      (use : ((Tout).test i).MainDemandAt (R.frameOverlay O) sign ⟨j.castSucc,α⟩ z)
      (β : Space j.val) (hb : β ∈ polyRawSourcePrefixes A sign p j.castSucc α) :
      ((Tout).test i).MainDemandAt (X.frameOverlay O) sign ⟨j.castSucc,β⟩ z := by
    have d : ((Tout).test i).MainDemandAt (polyTransitionClosure A p R) sign ⟨j.castSucc,α⟩ z :=
      frameMainDemand_mono (T := (Tout).test i) (polyTransitionClosure_refines A p R) use
    exact frameMainDemand_mono (frameOverlay_refines_left hsrc hXO) (polyPrefixDemand A p d β hb)
  have bg (i : ι) {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
      (use : ((Tout).test i).BackgroundDemandAt (R.frameOverlay O) l sign α z) :
      ((Tout).test i).BackgroundDemandAt (X.frameOverlay O) l sign α z := by
    obtain ⟨u,hu,rest⟩ := use
    exact ⟨u,hRR.2.2.2.1 u hu,rest⟩
  refine ⟨H, K, hK, ?_, r_common, numeric, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.common_threshold_expressions e he
    · exact polyScaleOneThreshold_expressions T e he
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i sign j α word hw z hz
      obtain ⟨⟨band,time⟩,use⟩ := hz
      have orig := (T.test i).ownerRegion_weaken_subset (PacketRequest.frameOverlay_refines_right hRO)
        sign j .band band
      have hS := (T.test i).geometry.scale_re_positive le_rfl orig.1
      have hent := (T.test i).path.enteringExceptional_nonnegative j
      have h := hout C_in ((T.test i).path.enteringExceptional j) 1 one_pos hent
        i sign j α use.requestedMainLabel word hw z (mem i sign j α z time use)
        (polyScaleOneThreshold_one_le T i orig (r_one i z.re time.2))
        (fun e _ β hβ v hv =>
          ((Bins e).raw_growth i sign j β v (hwords word hw v hv) z
            ⟨⟨band,time.1,r_in e i z.re time.2⟩,factor i sign j α z use β hβ⟩).trans
            (add_le_add (mul_le_mul_of_nonneg_right (hCe e) hS.le)
              (mul_le_mul_of_nonneg_right (hCe e) hent)))
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hKraw hS.le)
        (mul_le_mul_of_nonneg_right hKraw hent))
    · intro i sign j α word hw z hz use
      obtain ⟨fringe,time⟩ := hz
      have orig := (T.test i).ownerRegion_weaken_subset (PacketRequest.frameOverlay_refines_right hRO)
        sign j .fringe fringe
      have hzb := BandRoom.fringe_subset_belowSide _ orig
      have hS := (T.test i).geometry.scale_re_positive le_rfl orig.1
      have h := hout C_in 0 1 one_pos le_rfl i sign j α use.requestedMainLabel word hw z
        (mem i sign j α z time use)
        (polyScaleOneThreshold_one_le T i hzb (r_one i z.re time.2))
        (fun e _ β hβ v hv => by
          rw [mul_zero, add_zero]
          exact ((Bins e).side_growth i sign j β v (hwords word hw v hv) z
            ⟨fringe,time.1,r_in e i z.re time.2⟩ (factor i sign j α z use β hβ)).trans
            (mul_le_mul_of_nonneg_right (hCe e) hS.le))
      rw [mul_zero, add_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right hKraw hS.le)
    · intro i sign j α l hα word hw z hz time use
      rw [rooms] at hz
      change logPlusNorm (((Ctx i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ _
      have hS := (T.test i).geometry.scale_re_positive le_rfl hz.1
      have hent := (T.test i).path.enteringExceptional_nonnegative j
      exact (Bctx.background_raw_growth i sign j α l (huse sign j α l hα) word
        (hRX.2.2.1 hw) z (by rw [roomsIn]; exact hz) ⟨time.1,r_ctx i z.re time.2⟩ (bg i use)).trans (add_le_add
          (mul_le_mul_of_nonneg_right hKctx hS.le)
          (mul_le_mul_of_nonneg_right hKctx hent))
    · intro i sign j α l hα word hw z hz time use
      rw [rooms] at hz
      change logPlusNorm (((Ctx i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ _
      have hS := (T.test i).geometry.scale_re_positive le_rfl hz.1
      exact (Bctx.background_raw_side i sign j α l (huse sign j α l hα) word
        (hRX.2.2.1 hw) z (by rw [roomsIn]; exact hz) ⟨time.1,r_ctx i z.re time.2⟩ (bg i use)).trans
          (mul_le_mul_of_nonneg_right hKctx hS.le)
  · intro i v hsafe
    have hctx : SafeColumn (Ctx i) Bctx.threshold Bctx.constant v :=
      boundsCastCore_safeColumn hc₀ (B.bounds c₀) i v (hsafe c₀)
    have hin : ∀ e, SafeColumn (Inputs e i) (Bins e).threshold (Bins e).constant v :=
      fun e => boundsCastCore_safeColumn (hinp e) (B.bounds (inp e)) i v (hsafe (inp e))
    have outRoom := (T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hRO) rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j α word hw z hz hzv time use
      rw [outRoom] at hz
      have hS := (T.test i).geometry.scale_re_positive le_rfl hz.1
      have h := hout C_in 0 1 one_pos le_rfl i sign j α use.requestedMainLabel word hw z
        (mem i sign j α z time use) (polyScaleOneThreshold_one_le T i hz (r_one i z.re time.2))
        (fun e _ β hβ u hu => by
          rw [mul_zero, add_zero]
          exact ((hin e).growth sign j β u (hwords word hw u hu)
              z (by rw [roomsIn]; exact hz) hzv
            ⟨time.1,r_in e i z.re time.2⟩ (factor i sign j α z use β hβ)).trans (mul_le_mul_of_nonneg_right (hCe e) hS.le))
      rw [mul_zero, add_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right hKraw hS.le)
    · intro sign j hj α hineq word hw z hzc hzd time use hwin
      rw [outRoom] at hzc hzd
      have hzb := poly_entering_collar_belowSide (T.test i).geometry hj hzc hzd
      have hS := (T.test i).geometry.scale_re_positive le_rfl hzd
      have h := hout C_in 0 1 one_pos le_rfl i sign j α use.requestedMainLabel word hw z
        (mem i sign j α z time use) (polyScaleOneThreshold_one_le T i hzb (r_one i z.re time.2))
        (fun e _ β hβ u hu => by
          rw [mul_zero, add_zero]
          exact ((hin e).entering sign j hj β hineq u (hwords word hw u hu)
              z (by rw [roomsIn]; exact hzc) (by rw [roomsIn]; exact hzd) ⟨time.1,r_in e i z.re time.2⟩ (factor i sign j α z use β hβ) hwin).trans
                (mul_le_mul_of_nonneg_right (hCe e) hS.le))
      rw [mul_zero, add_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right hKraw hS.le)
    · intro sign j α l hα word hw z hz hzv time use
      rw [outRoom] at hz
      change logPlusNorm (((Ctx i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ _
      exact (hctx.background_growth sign j α l (huse sign j α l hα) word
        (hRX.2.2.1 hw) z (by rw [roomsIn]; exact hz) hzv ⟨time.1,r_ctx i z.re time.2⟩ (bg i use)).trans
          (mul_le_mul_of_nonneg_right hKctx ((T.test i).geometry.scale_re_positive le_rfl hz.1).le)
    · intro sign j hj α l hα hineq word hw z hzc hzd time use hwin
      rw [outRoom] at hzc hzd
      change logPlusNorm (((Ctx i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ _
      exact (hctx.background_entering sign j hj α l (huse sign j α l hα) hineq word
        (hRX.2.2.1 hw) z (by rw [roomsIn]; exact hzc) (by rw [roomsIn]; exact hzd) ⟨time.1,r_ctx i z.re time.2⟩ (bg i use) hwin).trans
          (mul_le_mul_of_nonneg_right hKctx ((T.test i).geometry.scale_re_positive le_rfl hzd).le)

/-- The selected frame bounds control the output growth and its safe columns.
Source: 03-separation.tex:149–172; 04-calculus.tex:46–77,245–313. -/
theorem frameJointPacketGrowth :
    ∃ (H : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      PacketLabelGrowthAt Tout Output (R.frameOverlay O) H K ∧
      ∀ i v, (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) →
        SafeColumn (Output i) H K v := by
  obtain ⟨H, K, positive, names, ready, _, growth, columns⟩ :=
    frameJointPacketGrowth_with_tail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
  exact ⟨H, K, positive, names, ready, growth, columns⟩

/-- Every ready interval contains a column simultaneously safe for all original members
and their polynomial, with the polynomial's complete raw growth bounds. -/
theorem frameJointCommonSafeColumns_with_tail :
    ∃ (H : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      PaidByNumericalTail T B.commonThreshold H ∧
      PacketLabelGrowthAt Tout Output (R.frameOverlay O) H K ∧
      ∀ i a, (T.test i).geometry.commonStart < a →
        (∀ v ∈ Icc a (a + (R.frameOverlay O).safeIntervalLength), H.Ready (T.test i).path v) →
        ∃ v ∈ Icc a (a + (R.frameOverlay O).safeIntervalLength),
          (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) ∧
            SafeColumn (Output i) H K v := by
  obtain ⟨H, K, hK, hexpr, hready, paid, hgrowth, hcolumn⟩ :=
    frameJointPacketGrowth_with_tail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
  refine ⟨H, K, hK, hexpr, hready, paid, hgrowth, ?_⟩
  intro i a hstart hr
  obtain ⟨v, hv, hsafe⟩ := B.common_safe_columns i a (by
    change ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).geometry.commonStart < a
    rw [(T.test i).weaken_commonStart_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
    exact hstart)
    (fun v hv => hready i v (hr v hv))
  exact ⟨v, hv, hsafe, hcolumn i v hsafe⟩

/-- Read the polynomial growth and simultaneous columns on the selected frame.
Source: 03-separation.tex:149–172; 04-calculus.tex:46–77,245–313. -/
theorem frameJointCommonSafeColumns :
    ∃ (H : RateThreshold m) (K : ℝ), 0 < K ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      PacketLabelGrowthAt Tout Output (R.frameOverlay O) H K ∧
      ∀ i a, (T.test i).geometry.commonStart < a →
        (∀ v ∈ Icc a (a + (R.frameOverlay O).safeIntervalLength), H.Ready (T.test i).path v) →
        ∃ v ∈ Icc a (a + (R.frameOverlay O).safeIntervalLength),
          (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) ∧
            SafeColumn (Output i) H K v := by
  obtain ⟨H, K, positive, names, ready, _, growth, columns⟩ :=
    frameJointCommonSafeColumns_with_tail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
  exact ⟨H, K, positive, names, ready, growth, columns⟩

#print axioms frameJointPacketGrowth_with_tail
#print axioms frameJointCommonSafeColumns_with_tail

end Hilbert16.FramePolynomial
