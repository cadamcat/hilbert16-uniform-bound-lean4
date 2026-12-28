import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.EarlierCollarPlacement
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeFullChildIsolation
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedChildRecord
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SuccessorControlFromIsolation
import Hilbert16.Retest.PrefixSupport
/-!
# Full isolation on the actual quantitative child family

The finite earlier support, scalar estimate and complete coupling use one
successor. Its actual selected prefixes retain the full isolation records.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- A complete finite collection of earlier upgrades constructs the actual
next finite-level family for an arbitrary selected or earlier child. -/
theorem probe_native_child_isolation_from_earlier {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m) (positive : 0 < p.val) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (ha : a = (exponentCoordinates m ν) p ∨ a ∈ earlierChildSet C p (exponentCoordinates m ν) ((exponentCoordinates m ν) p))
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : ∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν), closure R.ordinary.larger ⊆ U)
    (announced : probeAnnouncedLabels C (exponentCoordinates m ν) ⊆ R.labels)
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
      (Gnew : CoupledFamily S'.family S'.evaluation ⟨p.val + 1, hp⟩
        (Function.update (exponentCoordinates m ν) p a))
      (Qnew : CoupledQuantitativeControl Gnew) (Pnew : SelectedCoupledFamily D.pathSupply Gnew),
      0 ≤ shift ∧ (probeChildRequest C (exponentCoordinates m ν) R p a ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert p R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (probeChildRequest C (exponentCoordinates m ν) R p a ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift)) ∧
      (∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν), closure R'.ordinary.larger ⊆ U) ∧
      (∀ t q, 2 * (S'.family.test q).geometry.epsilon p ≤ (S₁ t).controls.epsilon p) ∧
      Gnew.bounds.constant = S'.bounds.constant ∧ Qnew.far.threshold = Gnew.bounds.threshold ∧
      (∀ q, (Pnew.selected q).history = S'.history q ∧
        (Pnew.selected q).control.far.threshold = Qnew.far.threshold ∧
        (Pnew.selected q).coupled.bounds.threshold = Gnew.bounds.threshold) ∧
      Qnew.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∃ Ki ci : ℝ, 0 < Ki ∧ 0 < ci ∧ ∀ q,
        ∃ I : ChildIsolation (P.selected q) a
          (fun t ht => Z ⟨t, covers t ht⟩ q) hp,
          HEq I.next (Pnew.selected q) ∧ I.constant = Ki ∧ I.precision = ci := by
  obtain ⟨ε, hε, R', shift, S', K₂, c₂, H, hshift, href, hext, hjoins,
      hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hitems, gap, hK, hc, hH, hisolation⟩ :=
    probe_native_full_child_isolation ν p hp a S certified P ha joins
      items announced clock offset anchor Q.zeroth paid below covers R₁ S₁ H₁ Z K c data rooms
  obtain ⟨G', Q', P', hconstant, hfar, hP, hloss⟩ :=
    probe_successor_control_from_isolation ν p hp positive S S' G Q hexact hfloor a ε hε
      href hext joins hjoins shift hrel hexpr clock offset anchor hphase hclock
      K₂ c₂ hK hc H hH hisolation
  let earlier := fun q t (ht : t ∈ earlierChildSet C p (exponentCoordinates m ν) a) =>
    Z ⟨t, covers t ht⟩ q
  have collars (q : ℕ) (t : ℝ) (ht : t ∈ earlierChildSet C p (exponentCoordinates m ν) a) :
      ∀ᶠ u in Filter.atTop, ∀ sign (z : ℂ), z.re = u →
        z ∈ ((S'.family.test q).geometry.room sign p).collar →
        z ∈ ((earlier q t ht).selected.geometry.room sign p).fringe ∧
          ((earlier q t ht).selected.geometry.room sign p).good z.re +
            ((earlier q t ht).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z := by
    let t' : {t : ℝ // t ∈ paid} := ⟨t, covers t ht⟩
    obtain ⟨Hplace, hHplace, place⟩ := probe_earlier_collar_placement S (S₁ t') S' P (H₁ t') (Z t')
      (fun q => (data t' q).2.2.1) (fun q => (data t' q).2.2.2)
      hrel hexpr clock offset anchor
      ((le_max_right _ _).trans href.2.2.2.2.2.2.2.2.2.1)
      (fun q => by rw [(S₁ t').controls.epsilon_fixed]; exact gap t' q) (rooms t')
    have ready : ∀ᶠ u in Filter.atTop, Hplace.Ready (S'.family.test q).path u :=
      Hplace.eventually_ready (by
        intro e he
        obtain ⟨s, hs, hes⟩ := hHplace e he
        rw [hes]
        exact S'.family.comparisons_diverge q s hs)
    filter_upwards [ready] with u hu sign z hzu hz
    exact place q sign z hz (by rwa [hzu])
  have prefixLabel sign : (sign, ⟨p.castSucc, prefixCoefficients (exponentCoordinates m ν) p⟩) ∈ R'.labels :=
    hext.1.1 (Q.raw_labels sign p le_rfl)
  have childLabel sign : (sign, PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a) ∈ R'.labels :=
    href.1 (probeChildRequest_contains C (exponentCoordinates m ν) R p a ε hε sign).1
  have records := probe_selected_child_records hp a S S' P P' earlier shift hshift hrel hext
    prefixLabel childLabel K₂ c₂ hK hc H hH hisolation collars
  refine ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins, hexact,
    hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, gap,
    hconstant, hfar, hP, hloss, K₂, c₂, hK, hc, ?_⟩
  intro q
  obtain ⟨I, hnext, hconstant, hprecision⟩ := records q
  exact ⟨I, heq_of_eq hnext, hconstant, hprecision⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
