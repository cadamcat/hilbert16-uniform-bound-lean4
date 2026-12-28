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
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.Tools.JointLawPolynomialBlocks
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FrameCoverage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawGrowth
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Column growth of a polynomial over a frame

At a point where the operands of a polynomial have no exceptional growth, the polynomial has none.
Source: `03-separation.tex:149–172`; `04-calculus.tex:95–158,245–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem columnGrowth_cast {D : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (h : D = C) {E : PacketEvaluation D T} {c : ℝ} {z : ℂ} (grows : ColumnGrowth R E c z) :
    ColumnGrowth R (evaluationCastCore h E) c z := by
  subst D
  exact grows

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

/-- The raws of the polynomial have no exceptional growth where its context and its inputs have none.
Source: `03-separation.tex:149–172`; `04-calculus.tex:46–77,95–158,245–313`. -/
theorem framePoly_columnGrowth (c : ℝ) : ∃ c' : ℝ, ∀ i z,
    (T.test i).workingAnchor - O.backstep ≤ z.re → B.commonThreshold.Ready (T.test i).path z.re →
    (polyScaleOneThreshold T).Ready (T.test i).path z.re →
    (∀ e, ColumnGrowth (X.frameOverlay O) (B.evaluation e i) c z) →
      ColumnGrowth (R.frameOverlay O) (Output i) c' z := by
  classical
  let Kraw := polyGrowthConst A p (polyGrowthLabels R) R.derivatives |c| 1
  refine ⟨max Kraw c, fun i z after common one grows => ?_⟩
  have hRX : R.Refines X := ((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  have hRR := PacketRequest.frameOverlay_mono_left O hRX
  have hwords : ∀ word, word ∈ R.derivatives → ∀ v, v.Sublist word →
      v ∈ (X.frameOverlay O).derivatives :=
    fun word hw v hv => hRX.2.2.1 (R.derivatives_sublist word hw v hv)
  have outRoom := (T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hRO) rfl
  have inRoom := (T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl
  have inputs (e : Fin s) : ColumnGrowth (X.frameOverlay O) (Inputs e i) c z :=
    columnGrowth_cast (hinp e) (grows (inp e))
  have context : ColumnGrowth (X.frameOverlay O) (Ctx i) c z := columnGrowth_cast hc₀ (grows c₀)
  have ready (e : Fin s) : (Bins e).threshold.Ready (T.test i).path z.re := by
    change (boundsCastCore (hinp e) (B.bounds (inp e))).threshold.Ready (T.test i).path z.re
    rw [boundsCastCore_threshold]
    exact B.bounds_ready (inp e) i z.re common
  refine ⟨fun sign j α word hw here demand inside => ?_, fun sign j α l asked word hw here demand inside => ?_⟩
  · rw [outRoom] at here
    have scale := (T.test i).geometry.scale_re_positive le_rfl here.1
    have reads (β : Space j.val) (hβ : β ∈ polyRawSourcePrefixes A sign p j.castSucc α) :
        ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i).MainDemandAt (X.frameOverlay O) sign
          ⟨j.castSucc, β⟩ z :=
      frameMainDemand_mono (frameOverlay_refines_left hsrc hXO) (polyPrefixDemand A p
        (frameMainDemand_mono (T := (Tout).test i) (polyTransitionClosure_refines A p R) demand) β hβ)
    have h := framePolyOverlay_raw_growth A p R X O hsrc hXO hRO T Ctx Inputs Bands |c| 0 1 one_pos le_rfl i sign j α
      demand.requestedMainLabel word hw z inside (polyScaleOneThreshold_one_le T i here one) (fun e _ β hβ v hv => by
        rw [mul_zero, add_zero]
        have member : z ∈ (Inputs e i).domain sign ⟨j.castSucc, β⟩ :=
          ((Bins e).coverage i z ⟨after, ready e⟩).1 _ _ (reads β hβ)
        exact ((inputs e).raw sign j β v (hwords word hw v hv) ((congrArg BandRoom.belowSide (inRoom sign j)).symm.subset here) (reads β hβ) member).trans
          (mul_le_mul_of_nonneg_right (le_abs_self c) scale.le))
    rw [mul_zero, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) scale.le)
  · rw [outRoom] at here
    have scale := (T.test i).geometry.scale_re_positive le_rfl here.1
    have wider : RequestedBackgroundLabel (X.frameOverlay O) sign j α l := by
      obtain ⟨use, hu, hs, hb, hl⟩ := asked
      exact ⟨use, hRR.2.2.2.1 use hu, hs, hb, hl⟩
    have reads : ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i).BackgroundDemandAt
        (X.frameOverlay O) l sign ⟨j.castSucc, α⟩ z := by
      obtain ⟨use, hu, rest⟩ := demand
      exact ⟨use, hRR.2.2.2.1 use hu, rest⟩
    change logPlusNorm (((Ctx i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ _
    exact (context.background sign j α l wider word (hRX.2.2.1 hw) ((congrArg BandRoom.belowSide (inRoom sign j)).symm.subset here) reads inside).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) scale.le)

#print axioms framePoly_columnGrowth

end Hilbert16.CleanRoom.JointGrowth
