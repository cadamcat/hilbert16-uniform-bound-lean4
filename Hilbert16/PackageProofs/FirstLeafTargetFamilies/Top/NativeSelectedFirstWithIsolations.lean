import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CouplingExponentSources
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeEarlierFold
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeFirstWithIsolations
import Hilbert16.Retest.PrefixSupport
/-!
# Matching the selected first-coordinate isolation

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
theorem leaf_native_selected_first_with_isolations {R : PacketRequest m n k b}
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
        ∀ q, HEq (I q).next (Pnew.selected q) ∧ (I q).constant = Kiso ∧ (I q).precision = ciso := by
  classical
  have supplied := leaf_native_first_earlier_upgrades ν first hp S certified Q P
    exact₀ history₀ control₀ joins items clock offset anchor hwindow
  have finite := earlierChildSet_finite C C.firstBand (exponentCoordinates m ν)
    (exponentCoordinates m ν C.firstBand)
  let paid := finite.toFinset
  have each := fun t : {t : ℝ // t ∈ paid} => supplied t.val (finite.mem_toFinset.mp t.property)
  choose R₁ S₁ H₁ Z K c data geometry using each
  have full := leaf_native_first_with_isolations_from_earlier ν hp (exponentCoordinates m ν C.firstBand)
    S certified Q P (Or.inl rfl) joins items clock offset anchor hwindow
    paid (fun t ht => (finite.mem_toFinset.mp ht).2)
    (fun t ht => finite.mem_toFinset.mpr ht) R₁ S₁ H₁ Z K c data
    (fun t q => (geometry t q).2.2)
  obtain ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins, hexact,
      hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems,
      gap, hconstant, hfar, hP, hloss, hsource, isolations⟩ := full
  obtain ⟨Gnew, Qnew, Pnew, hconstantNew, hthresholdNew, hfarNew, hlossNew, hsourceNew, hPnew⟩ :=
    leaf_coupling_exponent_transport_sources (Function.update_eq_self C.firstBand (exponentCoordinates m ν)) G' Q' P' ⟨C.firstBand.val + 1, hp⟩ hsource
  obtain ⟨earlier, I, Kiso, ciso, hKiso, hciso, hI⟩ := isolations
  refine ⟨ε, hε, R', shift, S', Gnew, Qnew, Pnew, hshift, href, hext, hjoins, hexact,
    hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems,
    hconstantNew.trans hconstant, hfarNew.trans (hfar.trans hthresholdNew.symm), ?_,
    (hlossNew.trans hloss), hsourceNew, earlier, I, Kiso, ciso, hKiso, hciso, ?_⟩
  · intro q
    exact ⟨(hPnew q).2.1.trans (hP q).1,
      (hPnew q).2.2.1.trans ((hP q).2.1.trans hfarNew.symm),
      (hPnew q).2.2.2.trans ((hP q).2.2.trans hthresholdNew.symm)⟩
  · intro q
    exact ⟨(hI q).1.trans (hPnew q).1, (hI q).2⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
