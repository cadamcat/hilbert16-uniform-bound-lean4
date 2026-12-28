import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FamilyForwardReady
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedTestFields
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalExactMember
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalRecordAssembly
import Hilbert16.PackageProofs.TerminalIsolation.BoundaryContour
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.PreparedData
import Hilbert16.Retest.FormalArray
/-!
# Common terminal records with their exact narrowings

Canonical member restrictions preserve the common packet and normalized
sources. All finite thresholds are paid at one offset from the original
starts, giving the final records common constants and a common left formula.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R R' : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- The full terminal records keep one common constant and precision, one
start offset and one absolute floor, together with exact source and narrowing identities. -/
theorem probe_native_terminal_records_with_geometry
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    (G' : CoupledFamily S'.family S'.evaluation p ell) (Q' : CoupledQuantitativeControl G')
    (exact : S'.Exact) (startFloor : S'.StartFloor)
    (shift : ℝ) (hshift : 0 ≤ shift) (successor : S.Successor shift S')
    (extension : LaterRequestExtension R R') (joins : ∀ j ∈ R'.retainedJoins, j < p)
    (a : ℝ) (last : p.val + 1 = m) (earlier : ∀ q, EarlierTerminalZero (P.selected q) a)
    (lf : Fin k) (hlf : F.freeNode lf = p)
    (room : ∀ sign, R'.ordinary.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain)
    (zero : ∀ t ∈ earlierChildSet C p ell a, ∀ sign z, z ∈ R'.ordinary.larger →
      (C.coefficient sign (Function.update ell p t)).value z = 0)
    (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1)
    (K₀ c₀ : ℝ) (hK₀ : 0 < K₀) (hc₀ : 0 < c₀)
    (evaluation : ∀ q sign, FormulaEvaluation (S'.evaluation q) (childIsolationFormula C sign p ell a)
      ((S'.family.test q).admittedRegion G'.bounds.threshold sign p .collar))
    (isolation : ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
      (S'.family.test q).InWindow H z.re → ∀ word ∈ R'.derivatives,
      ‖(evaluation q sign).jet word z‖ ≤ K₀ * Real.exp (-c₀ * (S'.family.test q).path.joinCost p z.re))
    (far : CoupledFarThreshold G') (sourceOffset : ℝ)
    (farReady : ∀ q u, (S'.family.test q).geometry.commonStart + sourceOffset ≤ u →
      far.threshold.Ready (S'.family.test q).path u)
    (source : ∀ q sign j, PacketSource (S'.evaluation q) sign ((G'.packet q sign).sourceBand j) far.threshold)
    (source_value : ∀ q sign j z, (source q sign j).value z =
      ((G'.packet q sign).source j).value z * terminalNormalizer (S'.family.test q).path lf a z)
    (source_mechanism : ∀ q sign j, (source q sign j).mechanism = ((G'.packet q sign).source j).mechanism)
    (source_cost : ∀ q sign j, (source q sign j).cost = ((G'.packet q sign).source j).cost)
    (source_bounds : ∀ q sign j, G'.sourcePrecision / 2 ≤ (source q sign j).precision ∧
      (source q sign j).prefactor ≤ G'.commonBound)
    (defect : ∀ q sign z, z ∈ coupledDomain (S'.family.test q).geometry sign p →
      (S'.family.test q).workingAnchor - R'.backstep ≤ z.re →
      far.threshold.Ready (S'.family.test q).path z.re →
      fderiv ℝ (fun w => (G'.packet q sign).value w * terminalNormalizer (S'.family.test q).path lf a w)
        z Complex.I - Complex.I *
          fderiv ℝ (fun w => (G'.packet q sign).value w * terminalNormalizer (S'.family.test q).path lf a w) z 1 =
            ∑ j, (source q sign j).value z)
    (B domainOffset domainFloor : ℝ) (hdomainOffset : 0 ≤ domainOffset)
    (bounded : ∀ q sign z,
      z ∈ terminalCoupledDomain (terminalNarrowing (S'.family.test q).geometry p last).geometry sign p →
      max ((S'.family.test q).geometry.commonStart + domainOffset) domainFloor < z.re →
      ‖(G'.packet q sign).value z * terminalNormalizer (S'.family.test q).path lf a z‖ ≤ B) :
    ∃ (P' : SelectedCoupledFamily D.pathSupply G')
      (I : ∀ q, TerminalIsolation (P.selected q) a last (earlier q)) (K c offset floor : ℝ),
      0 < K ∧ 0 < c ∧ 0 ≤ offset ∧ ∀ q,
      ((I q).next = P'.selected q ∧ (I q).constant = K ∧ (I q).precision = c ∧
      (I q).left = max ((S'.family.test q).geometry.commonStart + offset) floor ∧
      (P'.selected q).history = S'.history q ∧ HEq (P'.selected q).coupled (probeCoupledMember G' q) ∧
      HEq (I q).source (source q) ∧ (I q).lastFree = lf ∧ (I q).far.threshold = far.threshold) ∧
      HEq (I q).narrowing (terminalCut (I q).next.test.geometry p last (I q).left) ∧
      ∀ sign z, z ∈ terminalCoupledDomain (I q).narrowing.geometry sign p →
        (I q).next.test.InWindow (I q).next.coupled.bounds.threshold z.re := by
  classical
  obtain ⟨isoOffset, hisoOffset, isoReady⟩ := probe_selected_forward_ready S' startFloor H hH
  let K := max K₀ (max B G'.commonBound)
  let c := min c₀ (G'.sourcePrecision / 2)
  obtain ⟨oldOffset, ho, oldValue⟩ := exists_old_real_offset S P
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp startFloor
  let headFloor := ∑ q ∈ Finset.range N, |(S'.family.test q).workingAnchor + oldOffset|
  let extra := R'.backstep + 2 + oldOffset
  have hextra : 0 ≤ extra := by dsimp [extra]; linarith [R'.backstep_nonnegative]
  let offset := max domainOffset (max sourceOffset isoOffset) + 1 + extra
  let floor := max domainFloor headFloor + 1
  let left := fun q => max ((S'.family.test q).geometry.commonStart + offset) floor
  have hK : 0 < K := hK₀.trans_le (le_max_left _ _)
  have hc : 0 < c := lt_min hc₀ (by positivity [G'.sourcePrecision_positive])
  have hoffset : 0 < offset := by
    dsimp [offset]
    linarith [le_max_left domainOffset (max sourceOffset isoOffset)]
  have hsourceOffset : sourceOffset < offset := by
    dsimp [offset]
    linarith [(le_max_left sourceOffset isoOffset).trans (le_max_right domainOffset _)]
  have hiso : isoOffset < offset := by
    dsimp [offset]
    linarith [(le_max_right sourceOffset isoOffset).trans (le_max_right domainOffset _)]
  have holdAnchor (q : ℕ) : (S'.family.test q).workingAnchor + oldOffset ≤ left q := by
    by_cases hq : N ≤ q
    · have h : (S'.family.test q).geometry.commonStart + offset ≤ left q := le_max_left _ _
      have h' : extra ≤ offset := by
        dsimp [offset]
        linarith [le_max_left domainOffset (max sourceOffset isoOffset)]
      dsimp [extra] at h'
      linarith [hN q hq]
    · have h : |(S'.family.test q).workingAnchor + oldOffset| ≤ headFloor :=
        Finset.single_le_sum (f := fun i => |(S'.family.test i).workingAnchor + oldOffset|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (not_le.mp hq))
      have hf : floor ≤ left q := le_max_right _ _
      dsimp [floor] at hf
      linarith [le_abs_self ((S'.family.test q).workingAnchor + oldOffset), le_max_right domainFloor headFloor]
  have hanchor (q : ℕ) : (S'.family.test q).workingAnchor - R'.backstep ≤ left q := by
    linarith [holdAnchor q, R'.backstep_nonnegative]
  have hcommon (q : ℕ) : (S'.family.test q).geometry.commonStart < left q := by
    dsimp [left]
    linarith [le_max_left ((S'.family.test q).geometry.commonStart + offset) floor]
  have hsourceReady : ∀ q u, left q ≤ u → far.threshold.Ready (S'.family.test q).path u := by
    intro q u hu
    apply farReady q u
    have hleft : (S'.family.test q).geometry.commonStart + offset ≤ left q := le_max_left _ _
    linarith
  have hisolation : ∀ q sign word, word ∈ R'.derivatives → ∀ z,
      z ∈ ((S'.family.test q).geometry.room sign p).collar → left q < z.re →
      ‖(evaluation q sign).jet word z‖ ≤ K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re) := by
    intro q sign word hw z hz hu
    have hready := isoReady q z.re (show (S'.family.test q).geometry.commonStart + isoOffset ≤ z.re by
      linarith [show (S'.family.test q).geometry.commonStart + offset ≤ left q from le_max_left _ _])
    have hjoin : 0 ≤ (S'.family.test q).path.joinCost p z.re :=
      div_nonneg (Real.exp_pos _).le ((S'.family.test q).geometry.rates_positive sign p z.re hz.1.1).le
    exact (isolation q sign z hz ⟨(hanchor q).trans hu.le, hready⟩ word hw).trans
      (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hjoin)) (Real.exp_pos _).le hK.le)
  have hbounded : ∀ q sign z,
      z ∈ terminalCoupledDomain (terminalNarrowing (S'.family.test q).geometry p last).geometry sign p →
      left q < z.re → ‖(G'.packet q sign).value z * terminalNormalizer (S'.family.test q).path lf a z‖ ≤ K := by
    intro q sign z hz hu
    have hold : max ((S'.family.test q).geometry.commonStart + domainOffset) domainFloor < left q := by
      apply max_lt
      · have hd : domainOffset < offset := by
          dsimp [offset]
          linarith [le_max_left domainOffset (max sourceOffset isoOffset)]
        linarith [show (S'.family.test q).geometry.commonStart + offset ≤ left q from le_max_left _ _]
      · have hf : floor ≤ left q := le_max_right _ _
        dsimp [floor] at hf
        linarith [le_max_left domainFloor headFloor]
    exact (bounded q sign z hz (hold.trans hu)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have members := probe_terminal_exact_member S' exact G' Q' joins a last lf far K c left hcommon hanchor hsourceReady
    evaluation hisolation hbounded source source_value source_mechanism source_cost
    (fun q sign j => (min_le_right _ _).trans (source_bounds q sign j).1)
    (fun q sign j => (source_bounds q sign j).2.trans ((le_max_right _ _).trans (le_max_right _ _)))
    (fun q sign z hz hu => defect q sign z hz ((hanchor q).trans hu.le) (hsourceReady q z.re hu.le))
  choose M f ev src hh hr ht hl hcp hsrc hf hcom hready hv hb hi hsv hsm hsc hsp hsf hd using members
  let P' : SelectedCoupledFamily D.pathSupply G' := {
    selected := M
    request := hr
    tests := ht
    values := hv
    lifts := hl }
  have records (q : ℕ) : ∃ I : TerminalIsolation (P.selected q) a last (earlier q),
      I.next = P'.selected q ∧ I.constant = K ∧ I.precision = c ∧ I.left = left q ∧
      I.lastFree = lf ∧ I.far.threshold = (f q).threshold ∧ HEq I.source (src q) ∧
      HEq I.narrowing (terminalCut (M q).test.geometry p last I.left) := by
    have old := probe_selected_test_fields _ _ (P.request q) (P.tests q)
    have new := probe_selected_test_fields _ _ (hr q) (ht q)
    have same : SamePacketPath (P.selected q).test (M q).test :=
      probe_same_path_trans (probe_same_path_of_heq (P.request q) (P.tests q))
        (probe_same_path_trans (successor q).1
          (probe_same_path_symm (probe_same_path_of_heq (hr q) (ht q))))
    have hroom : ∀ sign, (M q).request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain := by simpa only [hr q] using room
    have hstart : (M q).test.workingAnchor - (M q).request.backstep ≤ left q := by
      rw [new.2.1, hr q]
      exact hanchor q
    have previous (sign : Bool) (u : ℝ) (hu : left q < u) :=
      oldValue q (M q)
        (probe_same_path_trans (successor q).1
          (probe_same_path_symm (probe_same_path_of_heq (hr q) (ht q))))
        ((hl q).trans (successor q).2.2.1) sign u
        (by linarith [holdAnchor q, (successor q).2.1])
    apply probe_terminal_isolation_on_prefix (P.selected q) (M q) a last (earlier q)
      (by simpa only [P.request q, hr q] using extension) same
      (by rw [old.2.1, new.2.1, (successor q).2.1]; linarith)
      ((hl q).trans ((successor q).2.2.1.trans (P.lifts q).symm)) _ lf hlf (f q) K c (left q)
      hK hc (hcom q) (hready q) hstart previous hroom (by simpa only [hr q] using zero)
      (ev q) (hi q) _ (hb q) (src q) (hsv q) (hsm q) (hsc q) (hsp q) (hsf q) (hd q)
    · intro sign j hj
      have retained : j ∈ R.retainedJoins := by
        rw [← P.request q]
        exact (P.selected q).control.retained_joins j hj
      have h := (successor q).2.2.2 sign j retained
      rw [new.2.2.2, old.2.2.2]
      refine ⟨h.1, ?_⟩
      intro u hn ho
      rw [new.2.2.1 sign j] at hn
      rw [old.2.2.1 sign j] at ho
      rw [new.2.2.1 sign j, old.2.2.1 sign j]
      exact h.2.1 u hn ho
    · intro sign u hu
      dsimp only
      have hw : (M q).test.InWindow (M q).coupled.bounds.threshold u :=
        ⟨hstart.trans hu.le, (f q).packet_ready () u (hready q u hu.le)⟩
      have hstart : ((terminalNarrowing (M q).test.geometry p last).geometry.room sign p).start < u := by
        change (terminalNarrowRoom (M q).test.geometry p sign p).start < u
        rw [terminalNarrowRoom_start, (M q).test.geometry.common_start]
        exact (hcom q).trans hu
      have hcol := goodContour_mem_collar (terminalNarrowing (M q).test.geometry p last).geometry sign p hstart
      rw [terminalGoodContour_difference_eq_jet (M q) sign a last lf hlf (ev q sign)
        (hroom sign) ((hcom q).trans hu) hw ⟨hcol, by simpa [atHeight] using hu⟩]
      have h := hi q sign [] (M q).control.zeroth
        (atHeight sign u (((terminalNarrowing (M q).test.geometry p last).geometry.room sign p).good u))
        hcol (by simpa [atHeight] using hu)
      simpa [atHeight] using h
  choose I hn hK' hc' hleft hlf' hfar hsource hnarrow using records
  refine ⟨P', I, K, c, offset, floor, hK, hc, hoffset.le, ?_⟩
  intro q
  refine ⟨⟨hn q, hK' q, hc' q, hleft q, hh q, hcp q,
    (hsource q).trans (hsrc q), hlf' q, (hfar q).trans (hf q)⟩, ?_⟩
  have transport (X Y : SelectedCoupledPrefix D.pathSupply p ell) (h : X = Y) :
      HEq (terminalCut X.test.geometry p last (I q).left) (terminalCut Y.test.geometry p last (I q).left) := by
    subst Y
    exact HEq.rfl
  have cut := (hnarrow q).trans (transport (M q) (I q).next (hn q).symm)
  refine ⟨cut, ?_⟩
  intro sign z hz
  rw [eq_of_heq cut] at hz
  have hzTail := (terminalTail_domain (terminalNarrowing (I q).next.test.geometry p last)
    (max (I q).next.test.geometry.commonStart (I q).left) (le_max_left _ _) sign).subset hz
  have hleft' : (I q).left ≤ z.re := (le_max_right _ _).trans hzTail.2.le
  have hstart : (I q).next.test.workingAnchor - (I q).next.request.backstep ≤ (I q).left := by
    rw [hn q, hleft q]
    change (M q).test.workingAnchor - (M q).request.backstep ≤ left q
    rw [(probe_selected_test_fields _ _ (hr q) (ht q)).2.1, hr q]
    exact hanchor q
  exact ⟨hstart.trans hleft', (I q).far.packet_ready () z.re ((I q).ready_forward _ hleft')⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
