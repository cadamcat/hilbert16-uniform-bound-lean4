import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeSelectedStep
import Hilbert16.Retest.PrefixSupport
/-!
# Quantitative states along the finite selected chain

Each state retains the actual selected history family, coupling, controls
and anchor offset. Adjacent states retain the isolation record linking their
selected prefixes and its common scalar constants.
Source: 03-separation.tex:1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def leafChainControls (D : PacketData C) (ν : Hilbert16.Retest.FlagExponent m)
    {R : PacketRequest m n k b} {p : Fin m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν))
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G) (offset : ℝ) : Prop :=
  S.Exact ∧ S.StartFloor ∧ D.uniform_forward_anchors.certified R S ∧
  UniformHorizontalPhase S.family ∧
  (∀ q, (P.selected q).history = S.history q) ∧
  (∀ q, (P.selected q).control.far.threshold = Q.far.threshold) ∧
  (∀ j ∈ R.retainedJoins, j < p) ∧
  SelectedLeafItems C (exponentCoordinates m ν) R ∧
  (∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor) ∧
  (∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) ∧
  2 ≤ R.collarWindowConstant

/-- A dependent tuple of actual data, with the common finite controls. -/
def LeafSelectedChainState (D : PacketData C) (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) :=
  Σ R : PacketRequest m n k b,
  Σ S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R,
  Σ G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν),
  Σ Q : CoupledQuantitativeControl G,
  Σ P : SelectedCoupledFamily D.pathSupply G,
    {offset : ℝ // leafChainControls D ν S G Q P offset}

variable {D : PacketData C} {ν : Hilbert16.Retest.FlagExponent m} {p : Fin m}

abbrev leafChainRequest (X : LeafSelectedChainState D ν p) := X.1
abbrev leafChainFamily (X : LeafSelectedChainState D ν p) := X.2.1
abbrev leafChainCoupling (X : LeafSelectedChainState D ν p) := X.2.2.1
abbrev leafChainControl (X : LeafSelectedChainState D ν p) := X.2.2.2.1
abbrev leafChainSelected (X : LeafSelectedChainState D ν p) := X.2.2.2.2.1
abbrev leafChainOffset (X : LeafSelectedChainState D ν p) := X.2.2.2.2.2.1
abbrev leafChainNode (X : LeafSelectedChainState D ν p) (q : ℕ) := (leafChainSelected X).selected q

/-- All controls belong to the tuple's actual selected family. -/
theorem leaf_chain_controls (X : LeafSelectedChainState D ν p) :
    leafChainControls D ν (leafChainFamily X) (leafChainCoupling X)
      (leafChainControl X) (leafChainSelected X) (leafChainOffset X) := X.2.2.2.2.2.2

/-- A link retains the actual construction and its matching next prefix. -/
def LeafSelectedChainLink (p : Fin m) (hp : p.val + 1 < m)
    (X : LeafSelectedChainState D ν p)
    (Y : LeafSelectedChainState D ν ⟨p.val + 1, hp⟩) : Prop :=
  ∃ (ε : ℝ) (hε : 0 < ε) (shift : ℝ),
    0 ≤ shift ∧
    (leafChildRequest C (exponentCoordinates m ν) (leafChainRequest X) p
      (exponentCoordinates m ν p) ε hε).Refines (leafChainRequest Y) ∧
    LaterRequestExtension (leafChainRequest X) (leafChainRequest Y) ∧
    (leafChainRequest Y).retainedJoins = insert p (leafChainRequest X).retainedJoins ∧
    (leafChainFamily X).Successor shift (leafChainFamily Y) ∧
    ExpressionsKept (leafChainFamily X).family (leafChainFamily Y).family ∧
    UniformHorizontalPhase (leafChainFamily Y).family ∧
    (leafChainFamily Y).GrowthAt
      (leafChildRequest C (exponentCoordinates m ν) (leafChainRequest X) p
        (exponentCoordinates m ν p) ε hε) D.uniform_forward_anchors.growthBound ∧
    leafChainOffset Y = leafChainOffset X + shift ∧
    (leafChainCoupling Y).bounds.constant = (leafChainFamily Y).bounds.constant ∧
    (leafChainControl Y).far.threshold = (leafChainCoupling Y).bounds.threshold ∧
    (∀ q, ((leafChainSelected Y).selected q).coupled.bounds.threshold =
      (leafChainCoupling Y).bounds.threshold) ∧
    (leafChainControl Y).cutoffLoss.value = (fun u => Real.exp (-u)) ∧
    ∃ (earlier : ∀ q, EarlierChildrenUpgraded ((leafChainSelected X).selected q)
        (exponentCoordinates m ν p))
      (I : ∀ q, ChildIsolation ((leafChainSelected X).selected q)
        (exponentCoordinates m ν p) (earlier q) hp) (K c : ℝ),
      0 < K ∧ 0 < c ∧
      ∀ q, HEq (I q).next ((leafChainSelected Y).selected q) ∧
        (I q).constant = K ∧ (I q).precision = c

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
