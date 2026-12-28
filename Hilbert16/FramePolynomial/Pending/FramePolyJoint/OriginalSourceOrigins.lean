import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.InheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Original joint source indices for polynomial output sources

Source: 03-separation.tex:174–205; 04-calculus.tex:407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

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
local notation "Bctx" => boundsCastCore hc₀ (B.bounds c₀)
local notation "Inputs" => frameJointInputs A B inp hinp
local notation "Bins" => frameJointInputBounds A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands
local notation "OutputTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl

/-- Every actual output source comes from an original joint source, with unchanged costs
and join index, retained or unchanged precision, and activity inside the original activity. -/
theorem frameJointSource_original {H : RateThreshold m} {lam c : ℝ}
    (D : FrameSourceContract A p (Tout := OutputTests) Bctx Bins Output H lam c)
    (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (framePolyCore A p))
    (ha : RequestedSourceObject (R.frameOverlay O) sign j a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (R.frameOverlay O).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin (D.sources i sign j a ha word hw direction).count) :
    let term := (D.sources i sign j a ha word hw direction).source q
    ∃ (e : Fin u) (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds),
      src.member = i ∧ src.sign = sign ∧ src.band = j ∧
      term.mechanism.joinIndex = src.term.mechanism.joinIndex ∧
      term.cost = src.term.cost ∧ term.costLower = src.term.costLower ∧
      (term.precision = lam * src.term.precision ∨ term.precision = src.term.precision) ∧
      (∀ z ∈ ((T.test i).geometry.room sign j).domain,
        H.Ready (T.test i).path z.re → term.value z ≠ 0 → z ∈ src.active) := by
  dsimp only
  rcases D.origin i sign j a ha word hw direction q with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [← ht]
    let src := sourceIndexUncastCore (hinp t.inputIdx) (B.bounds (inp t.inputIdx)) t.origin
    have hd := sourceIndexUncastCore_data (hinp t.inputIdx) (B.bounds (inp t.inputIdx)) t.origin
    refine ⟨inp t.inputIdx, src, t.member_eq, t.sign_eq, t.band_eq,
      t.joinIndex_eq.trans hd.2.2.2.2.2.2.symm,
      t.cost_eq.trans hd.2.2.1.symm, t.costLower_eq.trans hd.2.2.2.1.symm,
      Or.inl (t.precision_eq.trans (congrArg (lam * ·) hd.2.2.2.2.1.symm)), ?_⟩
    intro z hz hr hv
    rw [hd.1]
    exact t.active_origin z
      ((T.test i).mem_weaken_domain_of_backstep (PacketRequest.frameOverlay_refines_right hRO) rfl hz)
      hr hv
  · rw [← ht]
    let src := sourceIndexUncastCore hc₀ (B.bounds c₀) t.origin
    have hd := sourceIndexUncastCore_data hc₀ (B.bounds c₀) t.origin
    refine ⟨c₀, src, t.member_eq, t.sign_eq, t.band_eq,
      t.joinIndex_eq.trans hd.2.2.2.2.2.2.symm,
      t.cost_eq.trans hd.2.2.1.symm, t.costLower_eq.trans hd.2.2.2.1.symm,
      Or.inr (t.precision_eq.trans hd.2.2.2.2.1.symm), ?_⟩
    intro z hz hr hv
    rw [hd.1]
    exact t.active_origin z
      ((T.test i).mem_weaken_domain_of_backstep (PacketRequest.frameOverlay_refines_right hRO) rfl hz)
      hr hv

end Hilbert16.FramePolynomial
