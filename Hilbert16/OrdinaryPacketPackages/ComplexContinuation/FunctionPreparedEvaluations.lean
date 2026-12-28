import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.ComplexContinuation.FunctionEvaluations
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Ordinary function evaluations on actual prepared source inputs -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.ComplexContinuation

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The fixed compact preparation supplies whole ordinary-domain admission
on every stronger source request. Main raw domains also retain original
admitted samples outside the angular rooms.
Source: 04-calculus.tex:95–158,210–241,623–652. -/
def functionPreparedInputEvaluation (I : FunctionSource.Input n b)
    (P : RealPacketField Tag F n b) {R O : PacketRequest m n k b}
    (h : (I.prepare R).Refines O) (T : PacketTest F n b O)
    (E : PacketEvaluation P.core T) : FunctionFiniteEvaluation I P T E :=
  functionEvaluationInRoom I P T E (by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, larger, _⟩ := h
    intro x hx
    exact I.closedBall_subset (Metric.ball_subset_closedBall (larger hx).2))

/-- Retype only the finite demand after constructing the full evaluation
on the actual stronger source test. Functions, geometry, all admitted raw
samples and the original flag evaluations are retained.
Source: 04-calculus.tex:95–158,210–241,623–652. -/
def functionPreparedEvaluation (I : FunctionSource.Input n b)
    (P : RealPacketField Tag F n b) {R O : PacketRequest m n k b}
    (h : (I.prepare R).Refines O) (T : PacketTest F n b O)
    (E : PacketEvaluation P.core T) :
    PacketEvaluation (I.core P) (T.weaken ((I.refines R).trans h)) :=
  (functionPreparedInputEvaluation I P h T E).evaluation.weaken ((I.refines R).trans h)

/-- The actual evaluator for the fixed preparation, before attaching its
numerical source transports. All retained domains are those constructed on
the original inputs, rather than just the union of the angular rooms.
Source: 04-calculus.tex:95–158,210–241,623–652. -/
def functionPreparedEvaluate (I : FunctionSource.Input n b)
    (P : RealPacketField Tag F n b) (R : PacketRequest m n k b)
    (T : PacketTest F n b (I.prepare R)) (E : PacketEvaluation P.core T) :
    PacketEvaluation (I.core P) (T.weaken (I.refines R)) :=
  functionPreparedEvaluation I P (PacketRequest.refines_refl _) T E

/-- The function preparation places the ordinary coordinate of every
demand in the chosen closed ball. Intersecting with the holomorphic
domain therefore keeps each sample covered at that point.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313,623–652. -/
theorem functionPreparedEvaluate_coverage (I : FunctionSource.Input n b)
    (P : RealPacketField Tag F n b) :
    PreparedCoverageTransport (C := P.core) (Q := I.core P) I.prepare I.refines
      (fun R _ hPO T E =>
        (functionPreparedInputEvaluation I P hPO T E).evaluation.weaken
          (PacketRequest.overlay_refines_right ((I.refines R).trans hPO))) := by
  intro R O hPO T E z covered
  let Y := functionPreparedInputEvaluation I P hPO T E
  have full : T.CoverAt Y.evaluation.domain Y.evaluation.backgroundRawDomain z := by
    refine ⟨?_, ?_⟩
    · intro sign α used
      obtain ⟨s, j, hz⟩ : ∃ s j, z ∈ (T.geometry.room s j).domain := by
        rcases used with ⟨j, _, _, _, hz⟩ | ⟨v, _, _, _, _, _, hz⟩
        · exact ⟨sign, j, hz.1⟩
        · exact ⟨v.sign, v.owner, T.ownerRegion_subset_domain v.sign v.owner v.region hz⟩
      exact Y.sample sign α z (covered.1 sign α used) (T.room_ordinary_range hz).1
        (I.closedBall_subset (I.input_mem_closedBall hPO T s j z hz))
    · rw [Y.backgroundRawDomains]
      exact covered.2
  exact full.weaken (PacketRequest.overlay_refines_right ((I.refines R).trans hPO))

end Hilbert16.OrdinaryPacketPackages.ComplexContinuation
