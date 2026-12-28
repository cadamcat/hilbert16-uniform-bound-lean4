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
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildPieceValues
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.EarlierCollarPlacement
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstFamilyFromJoin
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstRequestControls
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeFullChildIsolation
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PieceEvaluation
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedChildRecord
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.WorkingBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# Full isolation on the first controlled successor

The finite earlier support, scalar estimate and first coupled family use
one successor. Its selected prefixes retain the complete isolation records.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- A complete finite collection of earlier upgrades constructs the actual
next first-band family for an arbitrary selected or earlier child. -/
theorem probe_native_first_isolation_from_earlier {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (hp : C.firstBand.val + 1 < m) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation C.firstBand (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (ha : a = (exponentCoordinates m ν) C.firstBand ∨ a ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν) ((exponentCoordinates m ν) C.firstBand))
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand)
    (items : ∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν), closure R.ordinary.larger ⊆ U)
    (announced : probeAnnouncedLabels C (exponentCoordinates m ν) ⊆ R.labels)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (hwindow : 2 ≤ R.collarWindowConstant)
    (paid : Finset ℝ) (below : ∀ t ∈ paid, t < a)
    (covers : ∀ t ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν) a, t ∈ paid)
    (R₁ : {t : ℝ // t ∈ paid} → PacketRequest m n k b)
    (S₁ : ∀ t, SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant (R₁ t))
    (H₁ : ∀ t : {t : ℝ // t ∈ paid}, CoupledFarThreshold G)
    (Z : ∀ (t : {t : ℝ // t ∈ paid}) q, EarlierChildUpgrade (P.selected q) t.val)
    (K c : {t : ℝ // t ∈ paid} → ℝ)
    (data : ∀ t q, (Z t q).constant = K t ∧ (Z t q).precision = c t ∧
      (Z t q).contourHistory = (S₁ t).history q ∧ (Z t q).far.threshold = (H₁ t).threshold)
    (rooms : ∀ t q sign j u, j ≤ C.firstBand → ((Z t q).selected.geometry.room sign j).start < u →
      (((S₁ t).family.test q).geometry.room sign j).start < u →
      ((Z t q).selected.geometry.room sign j).good u = (((S₁ t).family.test q).geometry.room sign j).good u ∧
      ((Z t q).selected.geometry.room sign j).collarWidth u = (((S₁ t).family.test q).geometry.room sign j).collarWidth u ∧
      ((Z t q).selected.geometry.room sign j).side u = (((S₁ t).family.test q).geometry.room sign j).side u) :
    ∃ (ε : ℝ) (hε : 0 < ε) (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (Gnew : CoupledFamily S'.family S'.evaluation ⟨C.firstBand.val + 1, hp⟩
        (Function.update (exponentCoordinates m ν) C.firstBand a))
      (Qnew : CoupledQuantitativeControl Gnew) (Pnew : SelectedCoupledFamily D.pathSupply Gnew),
      0 ≤ shift ∧ (probeChildRequest C (exponentCoordinates m ν) R C.firstBand a ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert C.firstBand R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (probeChildRequest C (exponentCoordinates m ν) R C.firstBand a ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift)) ∧
      (∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν), closure R'.ordinary.larger ⊆ U) ∧
      (∀ t q, 2 * (S'.family.test q).geometry.epsilon C.firstBand ≤ (S₁ t).controls.epsilon C.firstBand) ∧
      Gnew.bounds.constant = S'.bounds.constant ∧ Qnew.far.threshold = Gnew.bounds.threshold ∧
      (∀ q, (Pnew.selected q).history = S'.history q ∧
        (Pnew.selected q).control.far.threshold = Qnew.far.threshold ∧
        (Pnew.selected q).coupled.bounds.threshold = Gnew.bounds.threshold) ∧
      Qnew.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      (∀ q sign r, (Gnew.packet q sign).sourceBand r = ⟨C.firstBand.val + 1, hp⟩) ∧
      ∃ Ki ci : ℝ, 0 < Ki ∧ 0 < ci ∧ ∀ q,
        ∃ I : ChildIsolation (P.selected q) a
          (fun t ht => Z ⟨t, covers t ht⟩ q) hp,
          HEq I.next (Pnew.selected q) ∧ I.constant = Ki ∧ I.precision = ci := by
  classical
  let p : Fin m := ⟨C.firstBand.val + 1, hp⟩
  let ell := Function.update (exponentCoordinates m ν) C.firstBand a
  have hroot : C.firstBand ≤ p := by change C.firstBand.val ≤ C.firstBand.val + 1; omega
  obtain ⟨ε, hε, R', shift, S', K₂, c₂, H, hshift, href, hext, hjoins,
      hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hitems, gap, hK, hc, hH, hisolation⟩ :=
    probe_native_full_child_isolation ν C.firstBand hp a S certified P ha joins
      items announced clock offset anchor Q.zeroth paid below covers R₁ S₁ H₁ Z K c data rooms
  obtain ⟨hraw, hretained, hnorm, hzero', hfirst', hside, htaylor, hwindow'⟩ :=
    probe_first_request_controls C ν R R' hp a ε hε href hext Q.raw_labels Q.zeroth Q.first hwindow
  let piece := fun q sign j (hj : j ≤ p) =>
    probeCoupledPieceEvaluation (S'.evaluation q) sign j p ell (hraw sign j hj)
  have hnewjoins : ∀ j ∈ R'.retainedJoins, j < p := by
    intro j hj
    rw [hjoins] at hj
    have hlt : C.firstBand < p := by change C.firstBand.val < C.firstBand.val + 1; omega
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hlt
    · exact (joins j hj).trans hlt
  obtain ⟨B, _, hreadyB⟩ := probe_bounds_above_working_anchor S'.bounds H hH
    (offset + shift) hoffset hclock
  let Hall := B.threshold
  have hHall := B.threshold_expressions
  have hjoin : ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign C.firstBand).collar →
      Hall.Ready (S'.family.test q).path z.re →
      ‖(piece q sign C.firstBand hroot).jet [] z - (piece q sign p le_rfl).jet [] z‖ ≤
        K₂ * Real.exp (-c₂ * (S'.family.test q).path.joinCost C.firstBand z.re) := by
    intro q sign z hz hr
    have h := hreadyB q z.re hr
    have hm := probe_join_membership B.toUniformPacketBounds ell q sign C.firstBand p rfl
      (hraw sign C.firstBand hroot) (hraw sign p le_rfl) hz
      ⟨(sub_le_self _ R'.backstep_nonnegative).trans h.2.2, hr⟩
    rw [probe_child_piece_join_identity (S'.evaluation q) sign C.firstBand hp
      (exponentCoordinates m ν) a (piece q sign C.firstBand hroot) (piece q sign p le_rfl) z hz hm]
    exact hisolation q sign z hz h.2.2 h.2.1
  have hweight : 2 + ∑ j, |ell j| ≤ R'.minimumSideWeight :=
    (le_max_right _ _).trans ((le_max_right _ _).trans href.2.2.2.2.1)
  obtain ⟨G', Q', P', hconstant, hfar, hP, hpieces, hcount, hprecision, hbound, hloss, hready, hsource⟩ :=
    probe_first_family_from_join S' hexact hfloor hp ell piece hraw hretained hnewjoins hnorm
      hzero' hfirst' hside hweight htaylor hwindow' hphase hclock (offset + shift) hoffset K₂ c₂ hK hc Hall hHall hjoin
  let earlier := fun q t (ht : t ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν) a) =>
    Z ⟨t, covers t ht⟩ q
  have collars (q : ℕ) (t : ℝ) (ht : t ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν) a) :
      ∀ᶠ u in Filter.atTop, ∀ sign (z : ℂ), z.re = u →
        z ∈ ((S'.family.test q).geometry.room sign C.firstBand).collar →
        z ∈ ((earlier q t ht).selected.geometry.room sign C.firstBand).fringe ∧
          ((earlier q t ht).selected.geometry.room sign C.firstBand).good z.re +
            ((earlier q t ht).selected.geometry.room sign C.firstBand).collarWidth z.re < signedHeight sign z := by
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
  have prefixLabel sign : (sign, ⟨C.firstBand.castSucc, prefixCoefficients (exponentCoordinates m ν) C.firstBand⟩) ∈ R'.labels :=
    hext.1.1 (Q.raw_labels sign C.firstBand le_rfl)
  have childLabel sign : (sign, PacketLabel.child C.firstBand (prefixCoefficients (exponentCoordinates m ν) C.firstBand) a) ∈ R'.labels :=
    href.1 (probeChildRequest_contains C (exponentCoordinates m ν) R C.firstBand a ε hε sign).1
  have records := probe_selected_child_records hp a S S' P P' earlier shift hshift hrel hext
    prefixLabel childLabel K₂ c₂ hK hc H hH hisolation collars
  refine ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins, hexact,
    hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, gap,
    hconstant, hfar, hP, hloss, hsource, K₂, c₂, hK, hc, ?_⟩
  intro q
  obtain ⟨I, hnext, hconstant, hprecision⟩ := records q
  exact ⟨I, heq_of_eq hnext, hconstant, hprecision⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
