import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.SourceDemand.PolynomialAvailability
import Hilbert16.PacketCalculus.SourceDemand.PolynomialGrowth
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
/-!
# Selected families of the two polynomial availabilities

Both availabilities store the same `PolyHistory` values and read them by
`PolyHistory.state`. A selected family is copied field by field, so its
histories, tests, evaluations and certificate are the original ones.
Source: 03-separation.tex:91–112,1211–1287.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint Hilbert16.PacketCalculus.PolyForwardFamilies

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}
  (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (D : PacketData C)
  (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)

/-- The captured certificate is the base transport certificate along `baseHistory`. -/
def capturedCertified (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily (polyCapturedAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R) : Prop :=
  D.uniform_forward_anchors.TransportCertificate
    (V' := polyCapturedAvailability A evalMap p D reads) PolyHistory.baseHistory
    D.uniform_forward_anchors.rateConstant (polyCapturedGrowthBound A evalMap p D) R S

/-- Copy a selected family onto the captured availability. -/
def toCaptured {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R) :
    SelectedHistoryFamily (polyCapturedAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R where
  family := S.family
  evaluation := S.evaluation
  bounds := S.bounds
  history := S.history
  request := S.request
  tests := S.tests
  lifts := S.lifts
  forward := S.forward
  clock_split := S.clock_split
  controls := S.controls
  anchors_far := S.anchors_far
  rate := S.rate

/-- Copy a selected family onto the ordinary availability. -/
def toOrdinary {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily (polyCapturedAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R) :
    SelectedHistoryFamily (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R where
  family := S.family
  evaluation := S.evaluation
  bounds := S.bounds
  history := S.history
  request := S.request
  tests := S.tests
  lifts := S.lifts
  forward := S.forward
  clock_split := S.clock_split
  controls := S.controls
  anchors_far := S.anchors_far
  rate := S.rate

theorem capturedCertified_toCaptured {R : PacketRequest m n k b}
    {S : SelectedHistoryFamily (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R}
    (h : certified (A := A) (evalMap := evalMap) (p := p) (D := D) reads R S) :
    capturedCertified A evalMap p D reads R (toCaptured A evalMap p D reads S) := by
  rcases h with ⟨⟨Y, S₀, himage, hc⟩, hg⟩
  refine ⟨⟨Y, S₀, ?_, hc⟩, ?_⟩
  · rcases himage with ⟨hhist, hto, hfrom⟩
    exact ⟨hhist, hto, hfrom⟩
  · intro L hL
    exact hg L hL

theorem certified_toOrdinary {R : PacketRequest m n k b}
    {S : SelectedHistoryFamily (polyCapturedAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R}
    (h : capturedCertified A evalMap p D reads R S) :
    certified (A := A) (evalMap := evalMap) (p := p) (D := D) reads R
      (toOrdinary A evalMap p D reads S) := by
  rcases h with ⟨⟨Y, S₀, himage, hc⟩, hg⟩
  refine ⟨⟨Y, S₀, ?_, hc⟩, ?_⟩
  · rcases himage with ⟨hhist, hto, hfrom⟩
    exact ⟨hhist, hto, hfrom⟩
  · intro L hL
    exact hg L hL

end Hilbert16.PacketCalculus.SourceDemand
