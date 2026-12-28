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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeChildFromEarlier
import Hilbert16.Retest.PrefixSupport
/-!
# Starting the finite earlier-child construction

The actual least finite child has no preceding child on either side.
It therefore supplies the empty input collection to the general finite
construction, retaining its actual next family and all successor metadata.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original parent supplies every input of the general finite
positive-level construction at its actual least child. -/
theorem leaf_native_child_control_from_empty_earlier (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Hilbert16.Retest.FlagExponent m) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (p : Fin m) (hp : p.val + 1 < m) (positive : 0 < p.val)
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) :
    let a := leafFirstChild C ν p
    ∃ (ε : ℝ) (hε : 0 < ε) (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (G : CoupledFamily S'.family S'.evaluation ⟨p.val + 1, hp⟩
        (Function.update (exponentCoordinates m ν) p a))
      (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G),
      0 ≤ shift ∧ (leafChildRequest C (exponentCoordinates m ν) R p a ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert p R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R p a ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R' ∧
      G.bounds.constant = S'.bounds.constant ∧ Q.far.threshold = G.bounds.threshold ∧
      (∀ q, (P.selected q).history = S'.history q ∧
        (P.selected q).control.far.threshold = Q.far.threshold ∧
        (P.selected q).coupled.bounds.threshold = G.bounds.threshold) ∧
      Q.cutoffLoss.value = (fun u => Real.exp (-u)) := by
  classical
  dsimp only
  let a := leafFirstChild C ν p
  have empty (t : {t : ℝ // t ∈ (∅ : Finset ℝ)}) : False :=
    Finset.notMem_empty t.val t.property
  obtain ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins, hexact,
      hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems,
      gap, hconstant, hfar, hP, hloss⟩ :=
    leaf_native_child_control_from_earlier ν p hp positive a S certified Q P
      (leafFirstChild_mem C ν p) joins items clock offset anchor
      ∅ (fun t ht => by simp at ht) (by
        intro t ht
        change t ∈ earlierChildSet C p (exponentCoordinates m ν)
          (leafFirstChild C ν p) at ht
        rw [leafFirstChild_no_earlier C ν p] at ht
        exact ht.elim)
      (fun t => (empty t).elim) (fun t => (empty t).elim)
      (fun t => (empty t).elim) (fun t => (empty t).elim)
      (fun t => (empty t).elim) (fun t => (empty t).elim)
      (fun t => (empty t).elim) (fun t => (empty t).elim)
  exact ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins, hexact,
    hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems,
    hconstant, hfar, hP, hloss⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
