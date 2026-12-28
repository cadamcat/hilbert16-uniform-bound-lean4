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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeChildIsolationParts
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeFullChildIsolation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SuccessorControlFromIsolation
import Hilbert16.Retest.PrefixSupport
/-!
# Matching isolation on the full finite-level coupling

The supplied earlier upgrades are passed on one actual successor. Its
full scalar isolation is the join estimate for the actual finite pieces;
those same pieces supply gluing, quantitative control and selected prefixes.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- A complete finite collection of earlier upgrades constructs the actual
next finite-level family for an arbitrary selected or earlier child. -/
theorem leaf_native_child_with_isolations_from_earlier {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m) (positive : 0 < p.val) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (ha : a = (exponentCoordinates m ν) p ∨ a ∈ earlierChildSet C p (exponentCoordinates m ν) ((exponentCoordinates m ν) p))
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (paid : Finset ℝ) (below : ∀ t ∈ paid, t < a)
    (covers : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) a, t ∈ paid)
    (R₁ : {t : ℝ // t ∈ paid} → PacketRequest m n k b)
    (S₁ : ∀ t, SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant (R₁ t))
    (H₁ : ∀ t : {t : ℝ // t ∈ paid}, CoupledFarThreshold G)
    (Z : ∀ (t : {t : ℝ // t ∈ paid}) q, EarlierChildUpgrade (P.selected q) t.val)
    (K c : {t : ℝ // t ∈ paid} → ℝ)
    (data : ∀ t q, (Z t q).constant = K t ∧ (Z t q).precision = c t ∧
      (Z t q).contourHistory = (S₁ t).history q ∧ (Z t q).far.threshold = (H₁ t).threshold)
    (rooms : ∀ t q sign j u, j ≤ p → ((Z t q).selected.geometry.room sign j).start < u →
      (((S₁ t).family.test q).geometry.room sign j).start < u →
      ((Z t q).selected.geometry.room sign j).good u = (((S₁ t).family.test q).geometry.room sign j).good u ∧
      ((Z t q).selected.geometry.room sign j).collarWidth u = (((S₁ t).family.test q).geometry.room sign j).collarWidth u ∧
      ((Z t q).selected.geometry.room sign j).side u = (((S₁ t).family.test q).geometry.room sign j).side u) :
    ∃ (ε : ℝ) (hε : 0 < ε) (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (G : CoupledFamily S'.family S'.evaluation ⟨p.val + 1, hp⟩
        (Function.update (exponentCoordinates m ν) p a))
      (Q : CoupledQuantitativeControl G) (Pnew : SelectedCoupledFamily D.pathSupply G),
      0 ≤ shift ∧ (leafChildRequest C (exponentCoordinates m ν) R p a ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert p R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R p a ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R' ∧
      (∀ t q, 2 * (S'.family.test q).geometry.epsilon p ≤ (S₁ t).controls.epsilon p) ∧
      G.bounds.constant = S'.bounds.constant ∧ Q.far.threshold = G.bounds.threshold ∧
      (∀ q, (Pnew.selected q).history = S'.history q ∧
        (Pnew.selected q).control.far.threshold = Q.far.threshold ∧
        (Pnew.selected q).coupled.bounds.threshold = G.bounds.threshold) ∧
      Q.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∃ (earlier : ∀ q, EarlierChildrenUpgraded (P.selected q) a)
        (I : ∀ q, ChildIsolation (P.selected q) a (earlier q) hp) (Kiso ciso : ℝ),
        0 < Kiso ∧ 0 < ciso ∧
        ∀ q, HEq (I q).next (Pnew.selected q) ∧ (I q).constant = Kiso ∧ (I q).precision = ciso := by
  obtain ⟨ε, hε, R', shift, S', K₂, c₂, H, hshift, href, hext, hjoins,
      hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hitems, gap, hK, hc, hH, hisolation⟩ :=
    leaf_native_full_child_isolation ν p hp a S certified P ha joins
      items clock offset anchor Q.zeroth paid below covers R₁ S₁ H₁ Z K c data rooms
  obtain ⟨G', Q', P', hconstant, hfar, hP, hloss⟩ :=
    leaf_successor_control_from_isolation ν p hp positive S S' G Q hexact hfloor a ε hε
      href hext joins hjoins shift hrel hexpr clock offset anchor hphase hclock
      K₂ c₂ hK hc H hH hisolation
  obtain ⟨I, hI⟩ := leaf_native_child_isolations_on_successor (exponentCoordinates m ν)
    p hp a S S' P Q' P' hexact (fun q => (hP q).1) hext (Q'.taylor_order (Nat.succ_pos _))
    shift hshift hrel hexpr clock offset anchor paid covers R₁ S₁ H₁ Z
    (fun t q => (data t q).2.2.1) (fun t q => (data t q).2.2.2) gap rooms
    K₂ c₂ hK hc H hH hisolation
  refine ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins, hexact,
    hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, gap,
    hconstant, hfar, hP, hloss,
    (fun q t ht => Z ⟨t, covers t ht⟩ q), I, K₂, c₂, hK, hc, ?_⟩
  intro q
  exact ⟨heq_of_eq (hI q).1, (hI q).2⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
