import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildIdentity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeChildFamily
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PartialIsolation
import Hilbert16.Retest.PrefixSupport
/-!
# Partial isolation on the original certified child families

The original successor construction supplies one actual family with its
own transition, common collar parameters and finite window labels. Its
isolation defect, with precisely the earlier finite sum retained, has a
common positive join precision. All paths, lifts and old joins persist.
Source: 03-separation.tex:1065–1116,1211–1224,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The native certified child producer supplies the scaled-tail and
later-term estimates together on the same exact successor family. -/
theorem first_leaf_native_child_partial_isolation (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Hilbert16.Retest.FlagExponent m)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (ha : a = exponentCoordinates m ν p ∨
      a ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (joins : ∀ j ∈ R.retainedJoins, j < p) (hzero : [] ∈ R.derivatives)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (M : ℝ) (offset : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (ht : ∀ sign, leafChildTransition (exponentCoordinates m ν) sign p a ∈ R'.transitions)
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
            (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z -
          leafChildTransitionSum (S'.evaluation q) ν sign p a
            ((S'.bounds.transition (leafChildTransition (exponentCoordinates m ν) sign p a) (ht sign)).truncation.terms.filter
              (· < a)) z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re) := by
  obtain ⟨R', shift, hshift, _, href, hext, _, hjoins, _, hitems, families⟩ :=
    first_leaf_native_child_successors C D (exponentCoordinates m ν) S certified p a ha joins items M offset ε hε
  obtain ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, _, _⟩ :=
    families shift le_rfl
  have ht : ∀ sign, leafChildTransition (exponentCoordinates m ν) sign p a ∈ R'.transitions := fun sign =>
    href.2.2.2.2.2.2.1 _ (leafChildRequest_contains C (exponentCoordinates m ν) R p a ε hε sign).2.2
  have hzero' : [] ∈ R'.derivatives := hext.1.2.2.1 hzero
  have hlow : ∀ q, S'.controls.epsilon p ≤ (S'.family.test q).geometry.epsilon p := by
    intro q
    rw [S'.controls.epsilon_fixed q p]
  obtain ⟨K, c, hK, hc, H, hH, hisolation⟩ := leaf_child_collar_partial_isolation
    S'.bounds.toUniformPacketBounds ν p hp a ht
    (fun sign => href.1 (leafChildRequest_contains C (exponentCoordinates m ν) R p a ε hε sign).1)
    (fun sign x hx => href.1 (leafChildRequest_window_labels C (exponentCoordinates m ν) R p a ε hε sign hx))
    hzero' (S'.controls.epsilon p) (S'.controls.epsilon_positive p) hlow
  exact ⟨R', shift, S', ht, K, c, H, hshift, href, hext, hjoins, hexact, hfloor, hrel, hexpr,
    hclock, hphase, hcert, hgrowth, hoffset, hitems, hK, hc, hH, hisolation⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
