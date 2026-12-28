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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactPrefixFar
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeTestTransport
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalRecordAssembly
import Hilbert16.PackageProofs.TerminalIsolation.BoundaryContour
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Retest.FormalArray
/-!
# Common terminal records on prescribed normalized members

All constants and offsets are chosen before the members. The original
selected parents and the prescribed normalized successors are retained.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R R' : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Complete the terminal records without reselecting a coupling or source.
The left edges use one working-anchor offset and one absolute floor. -/
theorem leaf_terminal_records_on_members
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    {G' : CoupledFamily S'.family S'.evaluation p ell} (N : SelectedCoupledFamily D.pathSupply G')
    (shift : ℝ) (hshift : 0 ≤ shift) (successor : S.Successor shift S')
    (extension : LaterRequestExtension R R')
    (a : ℝ) (last : p.val + 1 = m) (earlier : ∀ q, EarlierTerminalZero (P.selected q) a)
    (lf : Fin k) (hlf : F.freeNode lf = p)
    (room : ∀ sign, R'.ordinary.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain)
    (zero : ∀ t ∈ earlierChildSet C p ell a, ∀ sign z, z ∈ R'.ordinary.larger →
      (C.coefficient sign (Function.update ell p t)).value z = 0)
    (K₀ c₀ isoOffset : ℝ) (hK₀ : 0 < K₀) (hc₀ : 0 < c₀)
    (evaluation : ∀ q sign, FormulaEvaluation ((N.selected q).evaluation ())
      (childIsolationFormula C sign p ell a)
      ((N.selected q).test.admittedRegion (N.selected q).coupled.bounds.threshold sign p .collar))
    (isolation : ∀ q sign z, z ∈ ((N.selected q).test.geometry.room sign p).collar →
      (S'.family.test q).workingAnchor + isoOffset ≤ z.re → ∀ word ∈ (N.selected q).request.derivatives,
      ‖(evaluation q sign).jet word z‖ ≤
        K₀ * Real.exp (-c₀ * (N.selected q).test.path.joinCost p z.re))
    (far : ∀ q, CoupledFarThreshold (N.selected q).coupled) (sourceOffset : ℝ)
    (farReady : ∀ q u, (S'.family.test q).workingAnchor + sourceOffset ≤ u →
      (far q).threshold.Ready (N.selected q).test.path u)
    (source : ∀ q sign j, PacketSource ((N.selected q).evaluation ()) sign
      (((N.selected q).coupled.packet () sign).sourceBand j) (far q).threshold)
    (source_value : ∀ q sign j z, (source q sign j).value z =
      (((N.selected q).coupled.packet () sign).source j).value z *
        terminalNormalizer (N.selected q).test.path lf a z)
    (source_mechanism : ∀ q sign j, (source q sign j).mechanism =
      (((N.selected q).coupled.packet () sign).source j).mechanism)
    (source_cost : ∀ q sign j, (source q sign j).cost =
      (((N.selected q).coupled.packet () sign).source j).cost)
    (sourcePrecision sourceBound : ℝ) (hsourcePrecision : 0 < sourcePrecision)
    (source_bounds : ∀ q sign j, sourcePrecision ≤ (source q sign j).precision ∧
      (source q sign j).prefactor ≤ sourceBound)
    (defect : ∀ q sign z, z ∈ coupledDomain (N.selected q).test.geometry sign p →
      (N.selected q).test.workingAnchor - (N.selected q).request.backstep ≤ z.re →
      (far q).threshold.Ready (N.selected q).test.path z.re →
      fderiv ℝ (fun w => ((N.selected q).coupled.packet () sign).value w *
        terminalNormalizer (N.selected q).test.path lf a w) z Complex.I - Complex.I *
      fderiv ℝ (fun w => ((N.selected q).coupled.packet () sign).value w *
        terminalNormalizer (N.selected q).test.path lf a w) z 1 = ∑ j, (source q sign j).value z)
    (B domainOffset domainFloor : ℝ) (hdomainOffset : 0 ≤ domainOffset)
    (bounded : ∀ q sign z,
      z ∈ terminalCoupledDomain (terminalNarrowing (N.selected q).test.geometry p last).geometry sign p →
      max ((N.selected q).test.geometry.commonStart + domainOffset) domainFloor < z.re →
      ‖((N.selected q).coupled.packet () sign).value z *
        terminalNormalizer (N.selected q).test.path lf a z‖ ≤ B) :
    ∃ (I : ∀ q, TerminalIsolation (P.selected q) a last (earlier q)) (K c offset floor : ℝ),
      0 < K ∧ 0 < c ∧ 0 ≤ offset ∧ ∀ q,
      (I q).next = N.selected q ∧ (I q).constant = K ∧ (I q).precision = c ∧
      (I q).left = max ((S'.family.test q).workingAnchor + offset) floor ∧
      (I q).lastFree = lf ∧ (I q).far.threshold = (far q).threshold ∧
      HEq (I q).source (source q) ∧
      HEq (I q).narrowing (terminalCut (N.selected q).test.geometry p last (I q).left) := by
  classical
  let K := max K₀ (max B sourceBound)
  let c := min c₀ sourcePrecision
  obtain ⟨oldOffset, _, oldValue⟩ := exists_old_real_offset S P
  let offset := max domainOffset (max sourceOffset (max isoOffset oldOffset)) + 1
  let floor := domainFloor + 1
  let left := fun q => max ((S'.family.test q).workingAnchor + offset) floor
  have hK : 0 < K := hK₀.trans_le (le_max_left _ _)
  have hc : 0 < c := lt_min hc₀ hsourcePrecision
  have hd : domainOffset < offset := by
    dsimp [offset]
    linarith [le_max_left domainOffset (max sourceOffset (max isoOffset oldOffset))]
  have hoffset : 0 < offset := hdomainOffset.trans_lt hd
  have hs : sourceOffset < offset := by
    dsimp [offset]
    linarith [(le_max_left sourceOffset (max isoOffset oldOffset)).trans (le_max_right domainOffset _)]
  have hi : isoOffset < offset := by
    dsimp [offset]
    linarith [((le_max_left isoOffset oldOffset).trans (le_max_right sourceOffset _)).trans
      (le_max_right domainOffset _)]
  have ho : oldOffset < offset := by
    dsimp [offset]
    linarith [((le_max_right isoOffset oldOffset).trans (le_max_right sourceOffset _)).trans
      (le_max_right domainOffset _)]
  have hstart (q : ℕ) : (N.selected q).test.geometry.commonStart <
      (S'.family.test q).workingAnchor := by
    have h := (N.selected q).test.geometry_backstep
    rw [leaf_test_anchor_of_heq (N.request q) (N.tests q)] at h
    linarith [(N.selected q).request.backstep_positive]
  have hcommon (q : ℕ) : (N.selected q).test.geometry.commonStart < left q := by
    dsimp [left]
    linarith [hstart q, le_max_left ((S'.family.test q).workingAnchor + offset) floor]
  have hready : ∀ q u, left q ≤ u → (far q).threshold.Ready (N.selected q).test.path u := by
    intro q u hu
    apply farReady q u
    linarith [show (S'.family.test q).workingAnchor + offset ≤ left q from le_max_left _ _]
  have hanchor (q : ℕ) :
      (N.selected q).test.workingAnchor - (N.selected q).request.backstep ≤ left q := by
    rw [leaf_test_anchor_of_heq (N.request q) (N.tests q)]
    exact (sub_le_self _ (N.selected q).request.backstep_nonnegative).trans
      ((le_add_of_nonneg_right hoffset.le).trans (le_max_left _ _))
  have hwin (q : ℕ) (u : ℝ) (hu : left q ≤ u) :
      (N.selected q).test.InWindow (N.selected q).coupled.bounds.threshold u :=
    ⟨(hanchor q).trans hu, (far q).packet_ready () u (hready q u hu)⟩
  let ev : ∀ q sign, FormulaEvaluation ((N.selected q).evaluation ())
      (childIsolationFormula C sign p ell a)
      {z ∈ ((terminalNarrowing (N.selected q).test.geometry p last).geometry.room sign p).collar |
        left q < z.re} :=
    fun q sign => (evaluation q sign).restrict fun z hz =>
      ⟨terminalNarrowRoom_collar_subset (N.selected q).test.geometry p sign p hz.1,
        hwin q z.re hz.2.le⟩
  have hisolation : ∀ q sign word, word ∈ (N.selected q).request.derivatives → ∀ z,
      z ∈ ((terminalNarrowing (N.selected q).test.geometry p last).geometry.room sign p).collar →
      left q < z.re → ‖(ev q sign).jet word z‖ ≤
        K * Real.exp (-c * (N.selected q).test.path.joinCost p z.re) := by
    intro q sign word hw z hz hu
    have hzold := terminalNarrowRoom_collar_subset (N.selected q).test.geometry p sign p hz
    have hleft : (S'.family.test q).workingAnchor + isoOffset ≤ z.re := by
      linarith [show (S'.family.test q).workingAnchor + offset ≤ left q from le_max_left _ _]
    have hjoin : 0 ≤ (N.selected q).test.path.joinCost p z.re :=
      div_nonneg (Real.exp_pos _).le ((N.selected q).test.geometry.rates_positive sign p z.re hzold.1.1).le
    exact (isolation q sign z hzold hleft word hw).trans
      (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hjoin)) (Real.exp_pos _).le hK.le)
  have records (q : ℕ) : ∃ I : TerminalIsolation (P.selected q) a last (earlier q),
      I.next = N.selected q ∧ I.constant = K ∧ I.precision = c ∧ I.left = left q ∧
      I.lastFree = lf ∧ I.far.threshold = (far q).threshold ∧ HEq I.source (source q) ∧
      HEq I.narrowing (terminalCut (N.selected q).test.geometry p last I.left) := by
    have same : SamePacketPath (P.selected q).test (N.selected q).test :=
      leaf_same_path_trans (leaf_same_path_of_heq (P.request q) (P.tests q))
        (leaf_same_path_trans (successor q).1
          (leaf_same_path_symm (leaf_same_path_of_heq (N.request q) (N.tests q))))
    have hroom : ∀ sign, (N.selected q).request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain := by simpa only [N.request q] using room
    have previous (sign : Bool) (u : ℝ) (hu : left q < u) :=
      oldValue q (N.selected q)
        (leaf_same_path_trans (successor q).1
          (leaf_same_path_symm (leaf_same_path_of_heq (N.request q) (N.tests q))))
        ((N.lifts q).trans (successor q).2.2.1) sign u
        (by
          have h : (S'.family.test q).workingAnchor + offset ≤ left q := le_max_left _ _
          linarith [(successor q).2.1])
    apply leaf_terminal_isolation_on_prefix (P.selected q) (N.selected q) a last (earlier q)
      (by simpa only [P.request q, N.request q] using extension) same
      (by rw [leaf_test_anchor_of_heq (P.request q) (P.tests q),
        leaf_test_anchor_of_heq (N.request q) (N.tests q), (successor q).2.1]; linarith)
      ((N.lifts q).trans ((successor q).2.2.1.trans (P.lifts q).symm)) _ lf hlf (far q) K c (left q)
      hK hc (hcommon q) (hready q) (hanchor q) previous hroom (by simpa only [N.request q] using zero)
      (ev q) (hisolation q) _ _ (source q) (source_value q) (source_mechanism q) (source_cost q)
      (fun sign j => (min_le_right _ _).trans (source_bounds q sign j).1)
      (fun sign j => (source_bounds q sign j).2.trans ((le_max_right _ _).trans (le_max_right _ _)))
      (fun sign z hz hu => defect q sign z hz (hwin q z.re hu.le).1 (hready q z.re hu.le))
    · intro sign j hj
      have retained : j ∈ R.retainedJoins := by
        rw [← P.request q]
        exact (P.selected q).control.retained_joins j hj
      have h := (successor q).2.2.2 sign j retained
      rw [leaf_test_epsilon_of_heq (N.request q) (N.tests q),
        leaf_test_epsilon_of_heq (P.request q) (P.tests q)]
      refine ⟨h.1, ?_⟩
      intro u hn ho
      rw [leaf_test_room_of_heq (N.request q) (N.tests q) sign j] at hn ⊢
      rw [leaf_test_room_of_heq (P.request q) (P.tests q) sign j] at ho ⊢
      exact h.2.1 u hn ho
    · intro sign u hu
      dsimp only
      have hstart' : ((terminalNarrowing (N.selected q).test.geometry p last).geometry.room sign p).start < u := by
        change (terminalNarrowRoom (N.selected q).test.geometry p sign p).start < u
        rw [terminalNarrowRoom_start, (N.selected q).test.geometry.common_start]
        exact (hcommon q).trans hu
      have hcol := goodContour_mem_collar (terminalNarrowing (N.selected q).test.geometry p last).geometry sign p hstart'
      rw [terminalGoodContour_difference_eq_jet (N.selected q) sign a last lf hlf (ev q sign)
        (hroom sign) ((hcommon q).trans hu) (hwin q u hu.le)
        ⟨hcol, by simpa [atHeight] using hu⟩]
      simpa [atHeight] using hisolation q sign [] (N.selected q).control.zeroth _ hcol (by simpa [atHeight] using hu)
    · intro sign z hz hu
      have hold : max ((N.selected q).test.geometry.commonStart + domainOffset) domainFloor < left q := by
        apply max_lt
        · linarith [hstart q, show (S'.family.test q).workingAnchor + offset ≤ left q from le_max_left _ _]
        · have hf : floor ≤ left q := le_max_right _ _
          dsimp [floor] at hf
          linarith
      exact (bounded q sign z hz (hold.trans hu)).trans ((le_max_left _ _).trans (le_max_right _ _))
  choose I hn hK' hc' hleft hlf' hfar hsource hnarrow using records
  exact ⟨I, K, c, offset, floor, hK, hc, hoffset.le,
    fun q => ⟨hn q, hK' q, hc' q, hleft q, hlf' q, hfar q, hsource q, hnarrow q⟩⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
