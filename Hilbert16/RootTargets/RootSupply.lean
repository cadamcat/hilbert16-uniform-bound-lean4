import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootSelection
/-
Selected first-band couplings along anchor histories.

An empty-join root request has working histories through its anchors. Those
histories use that working request, and each unit test is the corresponding
member of the anchor family. The selected coupling is the transport of those
history evaluations. Uniform bounds on the transported jets stay a hypothesis.
Each history can also be selected after its stored threshold is raised past
every room start; the raised side margin is the frozen good-collar margin. The leading buffer
is the empty-join side-weight bound.
Source: 03-separation.tex:1211–1224,1335–1354.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Anchor tests and histories for the empty-join root request. -/
structure RootAnchorSupply (D : PacketData C)
    (targets : PacketTargets C
      (D.plan (rootRequest D)).working) where
  tests : IndependentAnchorTests targets
    (D.plan (rootRequest D)).comparisons
  history : ℕ → D.pathSupply.History
  request : ∀ q, (D.pathSupply.state (history q)).request =
    (D.plan (rootRequest D)).working
  test_heq : ∀ q, HEq ((D.pathSupply.state (history q)).family.test ())
    (tests.family.test q)
  lift_eq : ∀ q, ((D.pathSupply.state (history q)).evaluation ()).lift =
    (tests.evaluation q).lift

/-- The packet data supplies one such anchor history. -/
def rootAnchorSupply (D : PacketData C)
    (targets : PacketTargets C
      (D.plan (rootRequest D)).working) :
    RootAnchorSupply D targets :=
  Classical.choice <| by
    obtain ⟨tests, history, h⟩ :=
      D.availability.through_anchors (rootRequest D) targets
    exact ⟨{
      tests := tests
      history := history
      request := fun q => (h q).1
      test_heq := fun q => (h q).2.1
      lift_eq := fun q => (h q).2.2 }⟩

/-- The selected first-band family of those anchor histories. -/
def rootAnchorSelection (D : PacketData C)
    (targets : PacketTargets C
      (D.plan (rootRequest D)).working)
    (S : RootAnchorSupply D targets)
    (B : DifferentiatedPacketBounds S.tests.family
      (rootHistoryEvaluation S.history S.request S.test_heq))
    (U0 : ∀ q, FirstBandUniformData
      ((D.pathSupply.state (S.history q)).family)
      ((D.pathSupply.state (S.history q)).evaluation)
      ((D.pathSupply.state (S.history q)).bounds)) :
    SelectedCoupledFamily D.pathSupply
      (rootHistoryFamily S.history S.request S.test_heq
        (emptyJoinRoot_working_label D) B) :=
  rootHistorySelection S.history S.request S.test_heq
    (emptyJoinRoot_working_label D) (emptyJoinRoot_working_joins D) B U0

/-- The same selection after each history threshold has been raised past
every room start. The raised side margin is the frozen good-collar margin.
The leading buffer is the empty-join side-weight bound. -/
def rootAnchorSelectionRaised (D : PacketData C)
    (targets : PacketTargets C
      (D.plan (rootRequest D)).working)
    (S : RootAnchorSupply D targets)
    (B : DifferentiatedPacketBounds S.tests.family
      (rootHistoryEvaluation S.history S.request S.test_heq)) :
    SelectedCoupledFamily D.pathSupply
      (rootHistoryFamily S.history S.request S.test_heq
        (emptyJoinRoot_working_label D) B) :=
  rootHistorySelectionRaised S.history S.request S.test_heq
    (emptyJoinRoot_working_label D) (emptyJoinRoot_working_joins D) rfl B

#print axioms rootAnchorSupply
#print axioms rootAnchorSelection
#print axioms rootAnchorSelectionRaised

end Hilbert16.RootTargets
