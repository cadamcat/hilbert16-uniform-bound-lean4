import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalPrefixReindex
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingClock
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.RootTargets.RootReindex
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The source precision of a cofinal working prefix

Source: 03-separation.tex:91–112,1236–1287,1335–1427;
04-calculus.tex:46–77,504–537. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Reindex the selected prefixes and keep both thresholds and the source precision. -/
theorem TerminalWorkingPrefix.exists_on_cofinal_withJoinRate (P : TerminalWorkingPrefix D p ell)
    (exact : P.source.Exact) (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop)
    (certified : D.uniform_forward_anchors.certified P.request (P.source.reindexCofinal index cofinal)) :
    ∃ Q : TerminalWorkingPrefix D p ell, Q.request = P.request ∧
      HEq Q.source (P.source.reindexCofinal index cofinal) ∧
      Q.coupling.control.far.threshold = P.coupling.control.far.threshold ∧
      Q.coupling.coupled.bounds.threshold = P.coupling.coupled.bounds.threshold ∧
      Q.coupling.coupled.sourcePrecision = P.coupling.coupled.sourcePrecision ∧
      ∀ i sign, (Q.coupling.coupled.packet i sign).joinPrecision =
        (P.coupling.coupled.packet (index i) sign).joinPrecision := by
  let S := P.source.reindexCofinal index cofinal
  let coupled := Hilbert16.RootTargets.reindexCoupled P.coupling.coupled index
  let control := reindexCoupledControl P.coupling.control index
  have below : ∀ j ∈ P.request.retainedJoins, j < p := by
    intro j hj
    have state : (D.pathSupply.state (P.member 0).history).request = P.request := by
      rw [P.coupling.history 0, P.source.request 0]
    rw [← state] at hj
    exact (P.member 0).no_later_joins j hj
  obtain ⟨onTail, sameCoupled, sameControl⟩ :=
    exists_uniform_coupling_on_control S (P.source.reindexCofinal_exact index cofinal exact)
      coupled control below
  refine ⟨⟨P.request, S, onTail, P.window, certified⟩, rfl, HEq.rfl, ?_, ?_, ?_, ?_⟩
  · have threshold {G₁ G₂ : CoupledFamily S.family S.evaluation p ell}
        (Q₁ : CoupledQuantitativeControl G₁) (Q₂ : CoupledQuantitativeControl G₂)
        (eq : G₁ = G₂) (same : HEq Q₁ Q₂) : Q₁.far.threshold = Q₂.far.threshold := by
      cases eq
      rw [eq_of_heq same]
    exact threshold onTail.control control sameCoupled sameControl
  · exact congrArg (fun G => G.bounds.threshold) sameCoupled
  · exact congrArg (fun G => G.sourcePrecision) sameCoupled
  · intro i sign
    exact congrArg (fun G => (G.packet i sign).joinPrecision) sameCoupled

#print axioms TerminalWorkingPrefix.exists_on_cofinal_withJoinRate

end Hilbert16.CleanRoom
