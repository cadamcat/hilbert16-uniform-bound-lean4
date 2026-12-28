import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeSelectedChildWithIsolations
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeSelectedFirstWithIsolations
import Hilbert16.Retest.PrefixSupport
/-!
# A matching selected isolation at every nonterminal level

The earlier collection is constructed by finite induction before choosing
one successor at the selected exponent. Its full scalar join supplies the
actual next coupling and all original successor metadata.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The original controlled parent constructs the selected next coupling,
including all its earlier upgrades, without an earlier-collection premise. -/
theorem leaf_native_selected_step_with_isolations {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν) (p : Fin m) (hp : p.val + 1 < m)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ q, (P.selected q).history = S.history q)
    (control₀ : ∀ q, (P.selected q).control.far.threshold = Q.far.threshold)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (hwindow : 2 ≤ R.collarWindowConstant) :
    ∃ (ε : ℝ) (hε : 0 < ε) (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (G : CoupledFamily S'.family S'.evaluation ⟨p.val + 1, hp⟩
        (exponentCoordinates m ν))
      (Q : CoupledQuantitativeControl G) (Pnew : SelectedCoupledFamily D.pathSupply G),
      0 ≤ shift ∧ (leafChildRequest C (exponentCoordinates m ν) R p (exponentCoordinates m ν p) ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert p R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R p (exponentCoordinates m ν p) ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R' ∧
      G.bounds.constant = S'.bounds.constant ∧ Q.far.threshold = G.bounds.threshold ∧
      (∀ q, (Pnew.selected q).history = S'.history q ∧
        (Pnew.selected q).control.far.threshold = Q.far.threshold ∧
        (Pnew.selected q).coupled.bounds.threshold = G.bounds.threshold) ∧
      Q.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∃ (earlier : ∀ q, EarlierChildrenUpgraded (P.selected q) (exponentCoordinates m ν p))
        (I : ∀ q, ChildIsolation (P.selected q) (exponentCoordinates m ν p) (earlier q) hp)
        (Kiso ciso : ℝ), 0 < Kiso ∧ 0 < ciso ∧
        ∀ q, HEq (I q).next (Pnew.selected q) ∧ (I q).constant = Kiso ∧ (I q).precision = ciso := by
  by_cases positive : 0 < p.val
  · exact leaf_native_selected_child_with_isolations ν first p hp positive S certified Q P
      exact₀ history₀ control₀ joins items clock offset anchor
  · have heq : p = C.firstBand := by
      apply Fin.ext
      have := C.firstBand_zero
      omega
    subst p
    obtain ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins,
        hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
        hitems, hconstant, hfar, hP, hloss, hsource, isolations⟩ :=
      leaf_native_selected_first_with_isolations ν first hp S certified Q P
        exact₀ history₀ control₀ joins items clock offset anchor hwindow
    exact ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins,
      hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hitems, hconstant, hfar, hP, hloss, isolations⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
