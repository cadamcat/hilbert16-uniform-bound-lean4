import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeFirstSelectedIsolation
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeSelectedChildIsolation
import Hilbert16.Retest.PrefixSupport
/-!
# Common families at the selected coordinates

A dependent tuple retains the common family, its selected actual prefixes,
and the controls needed by the next finite transition.
Source: 03-separation.tex:1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The common data retained before advancing one selected coordinate. -/
def ProbeCoordinateValid (ν : Retest.FlagExponent m) (p : Fin m)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (offset : ℝ) : Prop :=
  D.uniform_forward_anchors.certified R S ∧ S.Exact ∧ S.StartFloor ∧
  UniformHorizontalPhase S.family ∧
  (∀ j ∈ R.retainedJoins, j < p) ∧ 2 ≤ R.collarWindowConstant ∧
  (∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν), closure R.ordinary.larger ⊆ U) ∧
  probeAnnouncedLabels C (exponentCoordinates m ν) ⊆ R.labels ∧
  (∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor) ∧
  (∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) ∧
  ∀ q, (P.selected q).history = S.history q ∧
    (P.selected q).control.far.threshold = Q.far.threshold ∧
    (P.selected q).coupled.bounds.threshold = G.bounds.threshold

/-- A common family is chosen before any of its members is read. -/
abbrev ProbeCoordinateFamily (D : PacketData C) (ν : Retest.FlagExponent m) (p : Fin m) :=
  Σ (R : PacketRequest m n k b),
  Σ (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R),
  Σ (G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)),
  Σ (Q : CoupledQuantitativeControl G),
  Σ (P : SelectedCoupledFamily D.pathSupply G),
    {offset : ℝ // ProbeCoordinateValid ν p S Q P offset}

namespace ProbeCoordinateFamily
variable {ν : Retest.FlagExponent m} {p : Fin m}

abbrev request (X : ProbeCoordinateFamily D ν p) := X.1
abbrev family (X : ProbeCoordinateFamily D ν p) := X.2.1
abbrev coupled (X : ProbeCoordinateFamily D ν p) := X.2.2.1
abbrev control (X : ProbeCoordinateFamily D ν p) := X.2.2.2.1
abbrev selected (X : ProbeCoordinateFamily D ν p) := X.2.2.2.2.1
abbrev offset (X : ProbeCoordinateFamily D ν p) := X.2.2.2.2.2.val
theorem valid (X : ProbeCoordinateFamily D ν p) :
    ProbeCoordinateValid ν p X.family X.control X.selected X.offset := X.2.2.2.2.2.property

end ProbeCoordinateFamily

/-- A transition retains its actual earlier children and isolation on the
same selected successor. Its isolation constants are common to the family;
each member retains its own far threshold in the full isolation record. -/
def ProbeCoordinateTransition {ν : Retest.FlagExponent m} {p : Fin m}
    (hp : p.val + 1 < m) (X : ProbeCoordinateFamily D ν p)
    (Y : ProbeCoordinateFamily D ν ⟨p.val + 1, hp⟩) : Prop :=
  ∃ (ε : ℝ) (hε : 0 < ε) (shift : ℝ),
    0 ≤ shift ∧
    (probeChildRequest C (exponentCoordinates m ν) X.request p
      (exponentCoordinates m ν p) ε hε).Refines Y.request ∧
    LaterRequestExtension X.request Y.request ∧
    Y.request.retainedJoins = insert p X.request.retainedJoins ∧
    X.family.Successor shift Y.family ∧ ExpressionsKept X.family.family Y.family.family ∧
    Y.family.GrowthAt (probeChildRequest C (exponentCoordinates m ν) X.request p
      (exponentCoordinates m ν p) ε hε) D.uniform_forward_anchors.growthBound ∧
    Y.offset = X.offset + shift ∧ Y.coupled.bounds.constant = Y.family.bounds.constant ∧
    Y.control.far.threshold = Y.coupled.bounds.threshold ∧
    Y.control.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
    (p = C.firstBand → ∀ q sign r,
      (Y.coupled.packet q sign).sourceBand r = ⟨p.val + 1, hp⟩) ∧
    ∃ (earlier : ∀ q, EarlierChildrenUpgraded (X.selected.selected q)
        (exponentCoordinates m ν p)) (Ki ci : ℝ),
      0 < Ki ∧ 0 < ci ∧ ∀ q,
        ∃ I : ChildIsolation (X.selected.selected q) (exponentCoordinates m ν p) (earlier q) hp,
          HEq I.next (Y.selected.selected q) ∧ I.constant = Ki ∧ I.precision = ci

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
