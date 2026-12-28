import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FamilyForwardReady
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalFreeLogBarrier
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalInnerBound
import Hilbert16.PackageProofs.TerminalIsolation.BoundaryContour
import Hilbert16.PackageProofs.TerminalIsolation.CollarInterior
import Hilbert16.PackageProofs.TerminalIsolation.DomainBound
import Hilbert16.PackageProofs.TerminalIsolation.GoodCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.GoodPhase
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
/-!
# A uniform bound for the actual normalized terminal domain

The original family pays all finite thresholds at common offsets from its
starts. The common collar bound and Cauchy corrections then give one bound
on every good interior and on the whole narrowed terminal domain.
Source: 03-separation.tex:450–481,1065–1147,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- One offset and one absolute floor control every member of the same
normalized family on its full terminal domain. -/
theorem probe_terminal_normalized_bound
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (startFloor : S.StartFloor) (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (raw : CoupledGrowth G)
    (last : p.val + 1 = m) (lf : Fin k) (hlf : F.freeNode lf = p) (a : ℝ)
    (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1)
    (C₀ sourceOffset correctionFloor : ℝ) (hC₀ : 0 < C₀) (hsourceOffset : 0 ≤ sourceOffset)
    (collar : ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign p).collar →
      (S.family.test q).InWindow H z.re →
      ‖(G.packet q sign).value z * terminalNormalizer (S.family.test q).path lf a z‖ ≤ C₀)
    (correction : ∀ q cut, (S.family.test q).geometry.commonStart + sourceOffset < cut →
      correctionFloor ≤ cut → (S.family.test q).workingAnchor - R.backstep ≤ cut →
      DiffContOnCl ℂ (fun z => terminalNormalizedFullValue G q lf a z -
        terminalGoodCorrection G q lf a cut z) (terminalGoodSlab (S.family.test q).geometry p cut) ∧
      ∀ z, ‖terminalGoodCorrection G q lf a cut z‖ ≤ 1) :
    ∃ B offset floor : ℝ, 0 < B ∧ 0 ≤ offset ∧ ∀ q,
      let left := max ((S.family.test q).geometry.commonStart + offset) floor
      (S.family.test q).geometry.commonStart < left ∧
      (∀ z ∈ terminalGoodDomain (S.family.test q).geometry p, left < z.re →
        ‖terminalNormalizedFullValue G q lf a z‖ ≤ B) ∧
      (∀ sign z,
        z ∈ coupledDomain (terminalNarrowing (S.family.test q).geometry p last).geometry sign p ∩
          {w | signedHeight sign w <
            ((terminalNarrowing (S.family.test q).geometry p last).geometry.room sign p).good w.re +
            ((terminalNarrowing (S.family.test q).geometry p last).geometry.room sign p).collarWidth w.re} →
        left < z.re →
        ‖(G.packet q sign).value z * terminalNormalizer (S.family.test q).path lf a z‖ ≤ B) := by
  obtain ⟨tilt, angleFloor, angleH, htilt, hangleGate, angle⟩ :=
    probe_terminal_freeLog_barrier S.family S.controls p lf hlf
  obtain ⟨angleOffset, hangleOffset, angleReady⟩ :=
    probe_selected_forward_ready S startFloor angleH hangleGate
  obtain ⟨rawOffset, hrawOffset, rawReady⟩ :=
    probe_selected_forward_ready S startFloor raw.threshold raw.threshold_expressions
  obtain ⟨collarOffset, hcollarOffset, collarReady⟩ :=
    probe_selected_forward_ready S startFloor H hH
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp startFloor
  let windowFloor := Finset.sum (Finset.range N) (fun q =>
    |(S.family.test q).workingAnchor - R.backstep + raw.backstep|)
  let offset₀ := max sourceOffset
    (max (raw.backstep + 2) (max rawOffset (max collarOffset angleOffset)))
  let floor₀ := max (max correctionFloor angleFloor) windowFloor
  let left₀ := fun q => max ((S.family.test q).geometry.commonStart + offset₀) floor₀ + 1
  have hoffset₀ : 0 ≤ offset₀ := hsourceOffset.trans (le_max_left _ _)
  have hsource : sourceOffset ≤ offset₀ := le_max_left _ _
  have hback : raw.backstep + 2 ≤ offset₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hraw : rawOffset ≤ offset₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcollar : collarOffset ≤ offset₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hangle : angleOffset ≤ offset₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hleft (q : ℕ) : (S.family.test q).geometry.commonStart + offset₀ < left₀ q := by
    dsimp [left₀]
    linarith [le_max_left ((S.family.test q).geometry.commonStart + offset₀) floor₀]
  have hfloor (q : ℕ) : floor₀ < left₀ q := by
    dsimp [left₀]
    linarith [le_max_right ((S.family.test q).geometry.commonStart + offset₀) floor₀]
  have hcommon (q : ℕ) : (S.family.test q).geometry.commonStart < left₀ q := by
    linarith [hleft q]
  have hwin (q : ℕ) :
      (S.family.test q).workingAnchor - R.backstep + raw.backstep ≤ left₀ q := by
    by_cases hq : N ≤ q
    · have h := hN q hq
      linarith [hleft q]
    · have hmem : q ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hq)
      have h1 : |(S.family.test q).workingAnchor - R.backstep + raw.backstep| ≤ windowFloor :=
        Finset.single_le_sum
          (f := fun q => |(S.family.test q).workingAnchor - R.backstep + raw.backstep|)
          (fun _ _ => abs_nonneg _) hmem
      have h2 := le_abs_self ((S.family.test q).workingAnchor - R.backstep + raw.backstep)
      have h3 : windowFloor ≤ floor₀ := le_max_right _ _
      linarith [hfloor q]
  have hready : ∀ q u, left₀ q ≤ u → raw.threshold.Ready (S.family.test q).path u := by
    intro q u hu
    exact rawReady q u (by linarith [hleft q])
  have hangles : ∀ q (z : ℂ), left₀ q ≤ z.re →
      (∀ sign, signedHeight sign z ≤ ((S.family.test q).geometry.room sign p).good z.re) →
      |((S.family.test q).path.freeLog z lf).im| < Real.pi / 2 ∧
      |((S.family.test q).path.freeLog z lf).re - (S.family.test q).path.referenceLog p z.re| ≤ 1 ∧
      Real.exp (tilt * z.re) / 2 * (Complex.exp ((S.family.test q).path.freeLog z lf)).re ≤
        (Complex.exp ((S.family.test q).path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re ∧
      2 ≤ (Complex.exp ((S.family.test q).path.freeLog z lf)).re := by
    intro q z hz hg
    exact angle q z ((hcommon q).trans_le hz)
      (by linarith [hfloor q, le_max_right correctionFloor angleFloor,
        le_max_left (max correctionFloor angleFloor) windowFloor])
      (angleReady q z.re (by linarith [hleft q])) hg
  have hcontour : ∀ q sign z, left₀ q < z.re →
      signedHeight sign z = ((S.family.test q).geometry.room sign p).good z.re →
      ‖terminalNormalizedFullValue G q lf a z‖ ≤ C₀ := by
    intro q sign z hz hs
    have hstart : ((S.family.test q).geometry.room sign p).start < z.re := by
      rw [(S.family.test q).geometry.common_start]
      exact (hcommon q).trans hz
    have hcol := goodContour_mem_collar (S.family.test q).geometry sign p hstart
    have hid : atHeight sign z.re (((S.family.test q).geometry.room sign p).good z.re) = z := by
      rw [← hs]
      exact atHeight_signedHeight sign z
    rw [hid] at hcol
    rw [terminalNormalizedFull_eqOn G Q q sign lf a
      (terminalCollar_mem_interior (S.family.test q).geometry sign p hcol).2]
    exact collar q sign z hcol
      ⟨by linarith [hwin q, raw.backstep_nonnegative], collarReady q z.re (by linarith [hleft q])⟩
  obtain ⟨innerB, back, hinnerB, hback₀, inner⟩ :=
    probe_terminal_good_inner_bound G Q raw lf hlf a C₀ tilt left₀ hC₀.le htilt hcommon
      hwin hready hangles hcontour
      (fun q cut hcut => correction q cut (by linarith [hleft q])
        (by linarith [hfloor q, le_max_left correctionFloor angleFloor,
        le_max_left (max correctionFloor angleFloor) windowFloor])
        (by linarith [hwin q, raw.backstep_nonnegative]))
  let B := max C₀ innerB
  let offset := offset₀ + 1 + back
  let floor := floor₀ + 1 + back
  have hleft_eq (q : ℕ) :
      max ((S.family.test q).geometry.commonStart + offset) floor = left₀ q + back := by
    change max ((S.family.test q).geometry.commonStart + (offset₀ + 1 + back))
      (floor₀ + 1 + back) = (max ((S.family.test q).geometry.commonStart + offset₀) floor₀ + 1) + back
    rw [show (S.family.test q).geometry.commonStart + (offset₀ + 1 + back) =
      ((S.family.test q).geometry.commonStart + offset₀) + (1 + back) by ring,
      show floor₀ + 1 + back = floor₀ + (1 + back) by ring]
    rw [max_add_add_right]
    ring
  refine ⟨B, offset, floor, hC₀.trans_le (le_max_left _ _), by dsimp [offset]; linarith, ?_⟩
  intro q
  dsimp only
  rw [hleft_eq]
  have hinner : ∀ z ∈ terminalGoodDomain (S.family.test q).geometry p, left₀ q + back < z.re →
      ‖terminalNormalizedFullValue G q lf a z‖ ≤ B :=
    fun z hz hu => (inner q z hz hu).trans (le_max_right _ _)
  refine ⟨by linarith [hcommon q], hinner, ?_⟩
  apply terminal_normalized_domain_bound G Q q lf a last B (left₀ q + back) _ hinner
  intro sign z hz hu
  exact (collar q sign z
    (terminalNarrowRoom_collar_subset (S.family.test q).geometry p sign p hz)
    ⟨by linarith [hwin q, raw.backstep_nonnegative],
      collarReady q z.re (by linarith [hleft q])⟩).trans (le_max_left _ _)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
