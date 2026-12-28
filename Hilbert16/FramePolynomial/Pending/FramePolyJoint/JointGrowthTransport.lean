import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FrameCoverage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawGrowth
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Prescribed growth bounds for frame polynomial evaluations

Source: 03-separation.tex:93–103; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem labelGrowth_castCore {D : PacketCore Tag F n b}
    {R L : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation D (T.test i)} {K : ℝ} (h : D = C)
    (hgrowth : PacketLabelGrowth T E L K) :
    PacketLabelGrowth T (fun i => evaluationCastCore h (E i)) L K := by
  subst D
  exact hgrowth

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
  (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
  (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)

local notation "Ctx" => frameJointContext B c₀ hc₀
local notation "Inputs" => frameJointInputs A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands
local notation "Tin" => T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl
local notation "Tout" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl

include hG hG₀

/-- At every smaller request the actual polynomial evaluation grows at the bound computed
from the prescribed input and context growth functions. The family
comparisons include the common domain threshold.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,245–313. -/
theorem frameJointGrowthTransport (L : PacketRequest m n k b) (hL : L.Refines (R.frameOverlay O)) :
    PacketLabelGrowth Tout Output L (framePolyGrowthBound A p G G₀ L) := by
  classical
  let S := frameRawGrowthRequest A p L
  have hS : S.Refines (X.frameOverlay O) := frameRawGrowthRequest_refines A p hsrc hL
  have hRX : R.Refines X := ((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  have hLX := hL.trans (PacketRequest.frameOverlay_mono_left O hRX)
  have hper : ∀ e, PacketLabelGrowth Tin (Inputs e) S (G e S) := by
    intro e
    have h := B.growth (inp e) S hS
    rw [hG e] at h
    exact labelGrowth_castCore (hinp e) h
  choose H_in hH_in hin using hper
  have hb : PacketLabelGrowth Tin Ctx L (G₀ L) := by
    have h := B.growth c₀ L hLX
    rw [hG₀] at h
    exact labelGrowth_castCore hc₀ h
  obtain ⟨H_ctx, hH_ctx, hctx⟩ := hb
  let H₀ : RateThreshold m := ⟨((List.finRange s).flatMap fun e => (H_in e).comparisons) ++
    (H_ctx.comparisons ++ (polyScaleOneThreshold T).comparisons)⟩
  have r_in : ∀ i v e, H₀.Ready (T.test i).path v → (H_in e).Ready (T.test i).path v :=
    fun _ _ e hr c hc => hr c (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hc⟩))
  have r_ctx : ∀ i v, H₀.Ready (T.test i).path v → H_ctx.Ready (T.test i).path v :=
    fun _ _ hr c hc => hr c (List.mem_append_right _ (List.mem_append_left _ hc))
  have r_one : ∀ i v, H₀.Ready (T.test i).path v →
      (polyScaleOneThreshold T).Ready (T.test i).path v :=
    fun _ _ hr c hc => hr c (List.mem_append_right _ (List.mem_append_right _ hc))
  let C_in := framePolyInputGrowth A p G L
  have hCe : ∀ e, G e S ≤ C_in := fun e => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun e : Fin s => |G e S|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ e))
  have hKraw : polyGrowthConst A p (polyGrowthLabels L) L.derivatives C_in 1 ≤
      framePolyGrowthBound A p G G₀ L := by
    have := abs_nonneg (G₀ L)
    dsimp [framePolyGrowthBound, C_in]
    linarith
  have hKctx : G₀ L ≤ framePolyGrowthBound A p G G₀ L := by
    have := polyGrowthConst_nonneg A p (polyGrowthLabels L) L.derivatives C_in one_pos
    have := le_abs_self (G₀ L)
    dsimp [framePolyGrowthBound, C_in] at *
    linarith
  let H : RateThreshold m := ⟨H₀.comparisons ++ B.commonThreshold.comparisons⟩
  have splitReady (i : ι) (z : ℂ) (time : ((Tout).test i).InWindow H z.re) :
      H₀.Ready (T.test i).path z.re ∧ ((Tout).test i).InWindow B.commonThreshold z.re :=
    ⟨fun e he => time.2 e (List.mem_append_left _ he),time.1,
      fun e he => time.2 e
      (List.mem_append_right _ he)⟩
  have covered := frameJointOutputCoverage A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
  have rooms (i : ι) (sign : Bool) (j : Fin m) :
      ((Tout).test i).geometry.room sign j = (T.test i).geometry.room sign j :=
    (T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hRO) rfl sign j
  have roomsIn (i : ι) (sign : Bool) (j : Fin m) :
      ((Tin).test i).geometry.room sign j = (T.test i).geometry.room sign j :=
    (T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl sign j
  have hout := framePolyOverlay_raw_growth_on A p R X O hsrc hXO hRO T Ctx Inputs Bands
    (polyGrowthLabels L) L.derivatives
  refine ⟨H, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | common
    case inr => exact B.common_threshold_expressions c common
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, _, hc⟩ := List.mem_flatMap.mp hc
      exact hH_in e c hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact hH_ctx c hc
      · exact polyScaleOneThreshold_expressions T c hc
  · intro i sign j α word hw z hz
    obtain ⟨⟨band,time⟩,use⟩ := hz
    obtain ⟨hr,common⟩ := splitReady i z time
    have mem := (covered i z common).1 _ _ (frameMainDemand_mono hL use)
    have orig := (T.test i).ownerRegion_weaken_subset (PacketRequest.frameOverlay_refines_right hRO)
      sign j .band band
    have hSpos := (T.test i).geometry.scale_re_positive le_rfl orig.1
    have hent := (T.test i).path.enteringExceptional_nonnegative j
    have h := hout C_in ((T.test i).path.enteringExceptional j) 1 one_pos hent
      i sign j α (mem_polyGrowthLabels use.requestedMainLabel) word hw z mem
      (polyScaleOneThreshold_one_le T i orig (r_one i z.re hr))
      (fun e _ β hβ v hv => ((hin e).raw_growth i sign j β v
        (L.derivatives_sublist word hw v hv) z
        ⟨⟨band,time.1,r_in i z.re e hr⟩,frameRawGrowthRequest_input A p use β hβ⟩).trans
          (add_le_add (mul_le_mul_of_nonneg_right (hCe e) hSpos.le)
            (mul_le_mul_of_nonneg_right (hCe e) hent)))
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hKraw hSpos.le)
      (mul_le_mul_of_nonneg_right hKraw hent))
  · intro i sign j α word hw z hz use
    obtain ⟨fringe,time⟩ := hz
    obtain ⟨hr,common⟩ := splitReady i z time
    have mem := (covered i z common).1 _ _ (frameMainDemand_mono hL use)
    have orig := (T.test i).ownerRegion_weaken_subset (PacketRequest.frameOverlay_refines_right hRO)
      sign j .fringe fringe
    have hzb := BandRoom.fringe_subset_belowSide _ orig
    have hSpos := (T.test i).geometry.scale_re_positive le_rfl orig.1
    have h := hout C_in 0 1 one_pos le_rfl i sign j α
      (mem_polyGrowthLabels use.requestedMainLabel) word hw z mem
      (polyScaleOneThreshold_one_le T i hzb (r_one i z.re hr))
      (fun e _ β hβ v hv => by
        rw [mul_zero,add_zero]
        exact ((hin e).side_growth i sign j β v (L.derivatives_sublist word hw v hv) z
          ⟨fringe,time.1,r_in i z.re e hr⟩ (frameRawGrowthRequest_input A p use β hβ)).trans
            (mul_le_mul_of_nonneg_right (hCe e) hSpos.le))
    rw [mul_zero,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hKraw hSpos.le)
  · intro i sign j α l hα word hw z hz time use
    rw [rooms] at hz
    change logPlusNorm (((Ctx i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ _
    have hSpos := (T.test i).geometry.scale_re_positive le_rfl hz.1
    have hent := (T.test i).path.enteringExceptional_nonnegative j
    exact (hctx.background_raw_growth i sign j α l hα word hw z (by rw [roomsIn]; exact hz)
      ⟨time.1,r_ctx i z.re (splitReady i z time).1⟩ use).trans
      (add_le_add (mul_le_mul_of_nonneg_right hKctx hSpos.le)
        (mul_le_mul_of_nonneg_right hKctx hent))
  · intro i sign j α l hα word hw z hz time use
    rw [rooms] at hz
    change logPlusNorm (((Ctx i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ _
    have hSpos := (T.test i).geometry.scale_re_positive le_rfl hz.1
    exact (hctx.background_raw_side i sign j α l hα word hw z (by rw [roomsIn]; exact hz)
      ⟨time.1,r_ctx i z.re (splitReady i z time).1⟩ use).trans
      (mul_le_mul_of_nonneg_right hKctx hSpos.le)

end Hilbert16.FramePolynomial
