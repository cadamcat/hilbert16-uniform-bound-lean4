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
# Successive matching selected isolations

The first selected transition retains its actual isolation and source bands.
The same resulting coupling then supplies the matching selected transition
at the next coordinate, with both earlier collections constructed internally.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The original controlled parent constructs the selected next coupling,
including all its earlier upgrades, without an earlier-collection premise. -/
theorem leaf_native_matched_first_continuation {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν) (hp : C.firstBand.val + 1 < m)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation C.firstBand (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ q, (P.selected q).history = S.history q)
    (control₀ : ∀ q, (P.selected q).control.far.threshold = Q.far.threshold)
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (hwindow : 2 ≤ R.collarWindowConstant) :
    ∃ (ε : ℝ) (hε : 0 < ε) (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (G : CoupledFamily S'.family S'.evaluation ⟨C.firstBand.val + 1, hp⟩
        (exponentCoordinates m ν))
      (Q : CoupledQuantitativeControl G) (Pnew : SelectedCoupledFamily D.pathSupply G),
      0 ≤ shift ∧ (leafChildRequest C (exponentCoordinates m ν) R C.firstBand (exponentCoordinates m ν C.firstBand) ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert C.firstBand R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R C.firstBand (exponentCoordinates m ν C.firstBand) ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R' ∧
      G.bounds.constant = S'.bounds.constant ∧ Q.far.threshold = G.bounds.threshold ∧
      (∀ q, (Pnew.selected q).history = S'.history q ∧
        (Pnew.selected q).control.far.threshold = Q.far.threshold ∧
        (Pnew.selected q).coupled.bounds.threshold = G.bounds.threshold) ∧
      Q.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      (∀ q sign r, (G.packet q sign).sourceBand r = ⟨C.firstBand.val + 1, hp⟩) ∧
      ∃ (earlier : ∀ q, EarlierChildrenUpgraded (P.selected q) (exponentCoordinates m ν C.firstBand))
        (I : ∀ q, ChildIsolation (P.selected q) (exponentCoordinates m ν C.firstBand) (earlier q) hp)
        (Kiso ciso : ℝ), 0 < Kiso ∧ 0 < ciso ∧
        (∀ q, HEq (I q).next (Pnew.selected q) ∧ (I q).constant = Kiso ∧ (I q).precision = ciso) ∧
      let p₁ : Fin m := ⟨C.firstBand.val + 1, hp⟩
      ∀ hp₂ : p₁.val + 1 < m,
    ∃ (ε₂ : ℝ) (hε₂ : 0 < ε₂) (R₂ : PacketRequest m n k b) (shift₂ : ℝ)
      (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
      (G₂ : CoupledFamily S₂.family S₂.evaluation ⟨p₁.val + 1, hp₂⟩
        (exponentCoordinates m ν))
      (Q₂ : CoupledQuantitativeControl G₂) (P₂ : SelectedCoupledFamily D.pathSupply G₂),
      0 ≤ shift₂ ∧ (leafChildRequest C (exponentCoordinates m ν) R' p₁ (exponentCoordinates m ν p₁) ε₂ hε₂).Refines R₂ ∧
      LaterRequestExtension R' R₂ ∧ R₂.retainedJoins = insert p₁ R'.retainedJoins ∧
      S₂.Exact ∧ S₂.StartFloor ∧ S'.Successor shift₂ S₂ ∧ ExpressionsKept S'.family S₂.family ∧
      (∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S₂.family ∧ D.uniform_forward_anchors.certified R₂ S₂ ∧
      S₂.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R' p₁ (exponentCoordinates m ν p₁) ε₂ hε₂)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + ((offset + shift) + shift₂)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₂ ∧
      G₂.bounds.constant = S₂.bounds.constant ∧ Q₂.far.threshold = G₂.bounds.threshold ∧
      (∀ q, (P₂.selected q).history = S₂.history q ∧
        (P₂.selected q).control.far.threshold = Q₂.far.threshold ∧
        (P₂.selected q).coupled.bounds.threshold = G₂.bounds.threshold) ∧
      Q₂.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∃ (earlier : ∀ q, EarlierChildrenUpgraded (Pnew.selected q) (exponentCoordinates m ν p₁))
        (I : ∀ q, ChildIsolation (Pnew.selected q) (exponentCoordinates m ν p₁) (earlier q) hp₂)
        (Kiso ciso : ℝ), 0 < Kiso ∧ 0 < ciso ∧
        ∀ q, HEq (I q).next (P₂.selected q) ∧ (I q).constant = Kiso ∧ (I q).precision = ciso := by
  obtain ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins,
      hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hitems, hconstant, hfar, hP, hloss, hsource, earlier, I, Kiso, ciso, hKiso, hciso, hI⟩ :=
    leaf_native_selected_first_with_isolations ν first hp S certified Q P
      exact₀ history₀ control₀ joins items clock offset anchor hwindow
  refine ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins,
    hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
    hitems, hconstant, hfar, hP, hloss, hsource, earlier, I, Kiso, ciso, hKiso, hciso, hI, ?_⟩
  dsimp only
  intro hp₂
  let p₁ : Fin m := ⟨C.firstBand.val + 1, hp⟩
  have nextJoins : ∀ j ∈ R'.retainedJoins, j < p₁ := by
    intro j hj
    rw [hjoins] at hj
    have hnext : C.firstBand < p₁ := by change C.firstBand.val < C.firstBand.val + 1; omega
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hnext
    · exact (joins j hj).trans hnext
  exact leaf_native_selected_child_with_isolations ν first p₁ hp₂ (Nat.succ_pos _)
    S' hcert Q' P' hexact (fun q => (hP q).1) (fun q => (hP q).2.1)
    nextJoins hitems hclock (offset + shift) hoffset

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
