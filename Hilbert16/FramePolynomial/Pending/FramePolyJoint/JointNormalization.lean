import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.NormalizationJetAgreement
import Hilbert16.PacketCalculus.BandFormulaEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Normalization jets on the actual polynomial frame

Source: 03-separation.tex:191–204; 04-calculus.tex:416–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Realize a fixed normalization formula on the polynomial frame's band room. -/
def framePolyNormalization (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (framePolyCore A p) T) (sign : Bool) (r : NormalizationRequest m) :
    FormulaEvaluation E (PacketFormula.normalization sign r.band r.exponent)
      (T.geometry.room sign r.band).domain := by
  simpa only [neg_neg] using
    bandMonomialFormulaEvaluation E sign r.band (fun l => -r.exponent l)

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
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands

/-- The polynomial normalizations have exactly the jets of every original member's normalization.
Consequently their current-level join estimate retains the same weight. -/
theorem frameJointNormalization_jet_eq (e : Fin u) (i : ι) (sign : Bool)
    (r : NormalizationRequest m) (hr : r ∈ X.normalizations)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign r.band).domain) :
    (framePolyNormalization A p (Output i) sign r).jet word z =
      ((B.bounds e).normalization i sign r hr).jet word z := by
  have hlog : ∀ l, (framePolyCore A p).logarithm sign r.band l =
      (Z e).core.logarithm sign r.band l := by
    intro l
    change C.logarithm sign r.band l = _
    exact (congrFun (congrFun (congrFun (Z e).logarithm_frame sign) r.band) l).symm
  have hlift : (Output i).lift sign r.band = (B.evaluation e i).lift sign r.band := by
    change (evaluationCastCore hc₀ (B.evaluation c₀ i)).lift sign r.band = _
    rw [evaluationCastCore_lift]
    exact (B.same_lifts c₀ i sign r.band).trans
      ((hseed e i sign r.band).symm.trans (B.same_lifts e i sign r.band).symm)
  exact normalizationJet_eq_of_same_logarithm (B.evaluation e i) (Output i) sign r
    hlog hlift rfl ((B.bounds e).normalization i sign r hr)
    (framePolyNormalization A p (Output i) sign r) word
      ((T.test i).mem_weaken_domain_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl hz)
      ((T.test i).mem_weaken_domain_of_backstep (PacketRequest.frameOverlay_refines_right hRO) rfl hz)

end Hilbert16.FramePolynomial
