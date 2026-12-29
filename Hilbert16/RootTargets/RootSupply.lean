import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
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

end Hilbert16.RootTargets
