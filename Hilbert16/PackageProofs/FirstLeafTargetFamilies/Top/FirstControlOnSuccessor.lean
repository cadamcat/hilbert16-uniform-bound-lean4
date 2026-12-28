import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildPieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstFamilyFromJoin
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstRequestControls
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceEvaluation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# First coupling on a prescribed scalar-isolation successor

The actual scalar join supplies the first coupling on the already chosen
successor, retaining its common quantitative controls and source bands.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Assemble the first coupling without replacing the supplied successor. -/
theorem leaf_first_control_on_successor
    (ν : Hilbert16.Retest.FlagExponent m) (hp : C.firstBand.val + 1 < m) (a : ℝ)
    {R R' : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    {G₀ : CoupledFamily S.family S.evaluation C.firstBand (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G₀) (hexact : S'.Exact) (hfloor : S'.StartFloor)
    (ε : ℝ) (hε : 0 < ε)
    (href : (leafChildRequest C (exponentCoordinates m ν) R C.firstBand a ε hε).Refines R')
    (hext : LaterRequestExtension R R')
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand)
    (hjoins : R'.retainedJoins = insert C.firstBand R.retainedJoins)
    (hwindow : 2 ≤ R.collarWindowConstant)
    (hphase : UniformHorizontalPhase S'.family)
    (hclock : ∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (hoffset : ∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + offset)
    (K₂ c₂ : ℝ) (hK : 0 < K₂) (hc : 0 < c₂) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1)
    (hisolation : ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign C.firstBand).collar →
      (S'.family.test q).workingAnchor ≤ z.re → H.Ready (S'.family.test q).path z.re →
      ‖Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign C.firstBand).scale C.firstBand z) *
          ((S'.evaluation q).raw sign ⟨C.firstBand.castSucc, prefixCoefficients (exponentCoordinates m ν) C.firstBand⟩).jet [] z -
        ((S'.evaluation q).raw sign (PacketLabel.child C.firstBand
          (prefixCoefficients (exponentCoordinates m ν) C.firstBand) a)).jet [] z‖ ≤
        K₂ * Real.exp (-c₂ * (S'.family.test q).path.joinCost C.firstBand z.re)) :
    ∃ (G : CoupledFamily S'.family S'.evaluation ⟨C.firstBand.val + 1, hp⟩
        (Function.update (exponentCoordinates m ν) C.firstBand a))
      (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G),
      G.bounds.constant = S'.bounds.constant ∧ Q.far.threshold = G.bounds.threshold ∧
      (∀ q, (P.selected q).history = S'.history q ∧
        (P.selected q).control.far.threshold = Q.far.threshold ∧
        (P.selected q).coupled.bounds.threshold = G.bounds.threshold) ∧
      Q.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∀ q sign r, (G.packet q sign).sourceBand r = ⟨C.firstBand.val + 1, hp⟩ := by
  classical
  let p : Fin m := ⟨C.firstBand.val + 1, hp⟩
  let ell := Function.update (exponentCoordinates m ν) C.firstBand a
  have hroot : C.firstBand ≤ p := by change C.firstBand.val ≤ C.firstBand.val + 1; omega
  obtain ⟨hraw, hretained, hnorm, hzero', hfirst', hside, htaylor, hwindow'⟩ :=
    leaf_first_request_controls C ν R R' hp a ε hε href hext Q.raw_labels Q.zeroth Q.first hwindow
  let piece := fun q sign j (hj : j ≤ p) =>
    leafCoupledPieceEvaluation (S'.evaluation q) sign j p ell (hraw sign j hj)
  have hnewjoins : ∀ j ∈ R'.retainedJoins, j < p := by
    intro j hj
    rw [hjoins] at hj
    have hlt : C.firstBand < p := by change C.firstBand.val < C.firstBand.val + 1; omega
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hlt
    · exact (joins j hj).trans hlt
  obtain ⟨B, _, hreadyB⟩ := leaf_bounds_above_working_anchor S'.bounds H hH offset hoffset hclock
  let Hall := B.threshold
  have hHall := B.threshold_expressions
  have hjoin : ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign C.firstBand).collar →
      Hall.Ready (S'.family.test q).path z.re →
      ‖(piece q sign C.firstBand hroot).jet [] z - (piece q sign p le_rfl).jet [] z‖ ≤
        K₂ * Real.exp (-c₂ * (S'.family.test q).path.joinCost C.firstBand z.re) := by
    intro q sign z hz hr
    have h := hreadyB q z.re hr
    have hm := Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_join_membership B.toUniformPacketBounds ell q sign C.firstBand p rfl
      (hraw sign C.firstBand hroot) (hraw sign p le_rfl) hz
      ⟨(sub_le_self _ R'.backstep_nonnegative).trans h.2.2, hr⟩
    rw [leaf_child_piece_join_identity (S'.evaluation q) sign C.firstBand hp
      (exponentCoordinates m ν) a (piece q sign C.firstBand hroot) (piece q sign p le_rfl) z hz hm]
    exact hisolation q sign z hz h.2.2 h.2.1
  have hweight : 2 + ∑ j, |ell j| ≤ R'.minimumSideWeight :=
    (le_max_right _ _).trans ((le_max_right _ _).trans href.2.2.2.2.1)
  obtain ⟨G, Q, P, hconstant, hfar, hP, hpieces, hcount, hprecision, hbound, hloss, hready, hsource⟩ :=
    leaf_first_family_from_join S' hexact hfloor hp ell piece hraw hretained hnewjoins hnorm
      hzero' hfirst' hside hweight htaylor hwindow' hphase hclock offset hoffset K₂ c₂ hK hc Hall hHall hjoin
  exact ⟨G, Q, P, hconstant, hfar, hP, hloss, hsource⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
