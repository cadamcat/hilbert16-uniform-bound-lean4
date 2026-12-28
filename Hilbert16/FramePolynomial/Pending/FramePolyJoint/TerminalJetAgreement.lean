import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.Pending.WordPairExchange
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.Retest.FormalArray
/-!
# Terminal polynomial jets on their ordinary coefficient inputs

Source: 04-calculus.tex:95–109,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

/-- Every terminal raw jet of a frame polynomial is its ordinary coefficient jet. -/
theorem framePoly_leaf_jet_eq {R' : PacketRequest m n k b} {T' : PacketTest F n b R'}
    (E : PacketEvaluation (framePolyCore A p) T') (sign : Bool)
    (α : PacketLabel m) (h : α.1.val = m)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ E.domain sign α) :
    (E.raw sign α).jet word z =
      complexIndependentJet word
        (fun y => (polyTerminalCoefficient A p sign (castLeaf α h)).value (ordinaryProjection y))
        (T'.input z) := by
  obtain ⟨r⟩ := (E.raw sign α).sample_representative hz
  rw [evaluation_jet_at_representative (E.raw sign α) hz r word]
  have hraw : (framePolyCore A p).raw sign α =
      ordinaryLifted Tag k (polyTerminalCoefficient A p sign (castLeaf α h)) :=
    dite_eq_left h
  have hval : ((framePolyCore A p).raw sign α).value r.representative =
      fun y => (polyTerminalCoefficient A p sign (castLeaf α h)).value (ordinaryProjection y) := by
    funext y
    exact raw_value_of_eq hraw r.representative y
  rw [hval]

end Hilbert16.FramePolynomial
