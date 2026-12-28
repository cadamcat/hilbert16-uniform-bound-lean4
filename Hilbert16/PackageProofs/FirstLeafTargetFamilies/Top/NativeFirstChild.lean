import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildIdentity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativePartialIsolation
import Hilbert16.Retest.PrefixSupport
/-!
# Uniform isolation of the first finite child

There are no original earlier children below the least finite demand.
The original certified successor therefore supplies a full isolation
estimate on both collars, with one constant and positive join precision
for the whole family and with every old path and lift retained.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The first finite child needs no earlier-subtree upgrade input. -/
theorem first_leaf_native_first_child_isolation (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Hilbert16.Retest.FlagExponent m)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (p : Fin m) (hp : p.val + 1 < m)
    (joins : ∀ j ∈ R.retainedJoins, j < p) (hzero : [] ∈ R.derivatives)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (M : ℝ) (offset : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (ε : ℝ) (hε : 0 < ε) :
    let a := leafFirstChild C ν p
    ∃ (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (K c : ℝ) (H : RateThreshold m),
      0 ≤ shift ∧ (leafChildRequest C (exponentCoordinates m ν) R p a ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert p R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧
      ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R p a ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (M + shift)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R' ∧
      0 < K ∧ 0 < c ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
        (S'.family.test q).workingAnchor ≤ z.re → H.Ready (S'.family.test q).path z.re →
        ‖Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign p).scale p z) *
            ((S'.evaluation q).raw sign ⟨p.castSucc, prefixCoefficients (exponentCoordinates m ν) p⟩).jet [] z -
          ((S'.evaluation q).raw sign (PacketLabel.child p
            (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re) := by
  dsimp only
  let a := leafFirstChild C ν p
  obtain ⟨R', shift, S', ht, K, c, H, hshift, href, hext, hjoins, hexact, hfloor,
      hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, hK, hc, hH, hisolation⟩ :=
    first_leaf_native_child_partial_isolation C D ν S certified p hp a
      (leafFirstChild_mem C ν p) joins hzero items M offset ε hε
  refine ⟨R', shift, S', K, c, H, hshift, href, hext, hjoins, hexact, hfloor,
    hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, hK, hc, hH, ?_⟩
  intro q sign z hz hanchor hready
  have h := hisolation q sign z hz hanchor hready
  have hempty := leaf_first_child_earlier_filter_empty C ν sign p
    (S'.bounds.transition (leafChildTransition (exponentCoordinates m ν) sign p a) (ht sign)).truncation
  have hzeroSum : leafChildTransitionSum (S'.evaluation q) ν sign p a
      ((S'.bounds.transition (leafChildTransition (exponentCoordinates m ν) sign p a) (ht sign)).truncation.terms.filter
        (· < a)) z = 0 := by
    unfold leafChildTransitionSum
    rw [hempty]
    exact Finset.sum_empty
  rw [hzeroSum, sub_zero] at h
  exact h

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
