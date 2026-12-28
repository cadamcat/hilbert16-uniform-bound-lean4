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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildPieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstFamilyFromJoin
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstRequestControls
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FullChildIsolation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeChildFamily
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeFirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceEvaluation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# Native use of the general first-band coupling constructor

The original certified least-child isolation supplies the join estimate
on its own selected successor. The general constructor assembles its
coupled family, quantitative control and selected prefixes there.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The native least-child supplier discharges every input of the general
join-to-coupling constructor without choosing another successor family. -/
theorem first_leaf_native_first_control_from_isolation (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Hilbert16.Retest.FlagExponent m)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (hp : C.firstBand.val + 1 < m)
    (raw : ∀ sign j, j ≤ C.firstBand →
      (sign, ⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩) ∈ R.labels)
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand) (hzero : [] ∈ R.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (hwindow : 2 ≤ R.collarWindowConstant)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (M : ℝ) (offset : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (ε : ℝ) (hε : 0 < ε) :
    let a := leafFirstChild C ν C.firstBand
    ∃ (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (G : CoupledFamily S'.family S'.evaluation ⟨C.firstBand.val + 1, hp⟩
        (Function.update (exponentCoordinates m ν) C.firstBand a))
      (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G),
      0 ≤ shift ∧ (leafChildRequest C (exponentCoordinates m ν) R C.firstBand a ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert C.firstBand R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R C.firstBand a ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (M + shift)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R' ∧
      G.bounds.constant = S'.bounds.constant ∧ Q.far.threshold = G.bounds.threshold ∧
      (∀ q, (P.selected q).history = S'.history q ∧
        (P.selected q).control.far.threshold = Q.far.threshold ∧
        (P.selected q).coupled.bounds.threshold = G.bounds.threshold) ∧
      Q.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∀ q sign r, (G.packet q sign).sourceBand r = ⟨C.firstBand.val + 1, hp⟩ := by
  classical
  dsimp only
  let a := leafFirstChild C ν C.firstBand
  let p : Fin m := ⟨C.firstBand.val + 1, hp⟩
  let ell := Function.update (exponentCoordinates m ν) C.firstBand a
  have hroot : C.firstBand ≤ p := by change C.firstBand.val ≤ C.firstBand.val + 1; omega
  obtain ⟨R', shift, hshift, _, href, hext, _, hjoins, _, hitems, families⟩ :=
    first_leaf_native_child_successors C D (exponentCoordinates m ν) S certified C.firstBand a
      (leafFirstChild_mem C ν C.firstBand) joins items M offset ε hε
  obtain ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, _, _⟩ :=
    families shift le_rfl
  have ht : ∀ sign, leafChildTransition (exponentCoordinates m ν) sign C.firstBand a ∈ R'.transitions :=
    fun sign => href.2.2.2.2.2.2.1 _
      (leafChildRequest_contains C (exponentCoordinates m ν) R C.firstBand a ε hε sign).2.2
  have noEarlier (t : ℝ)
      (ht : t ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν) a) : False := by
    change t ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν)
      (leafFirstChild C ν C.firstBand) at ht
    rw [leafFirstChild_no_earlier C ν C.firstBand] at ht
    exact ht
  obtain ⟨K, c, hK, hc, H, hH, hisolation⟩ :=
    leaf_child_collar_full_isolation S'.bounds.toUniformPacketBounds ν C.firstBand hp a ht
      (fun sign => href.1 (leafChildRequest_contains C (exponentCoordinates m ν) R C.firstBand a ε hε sign).1)
      (fun sign x hx => href.1
        (leafChildRequest_window_labels C (exponentCoordinates m ν) R C.firstBand a ε hε sign hx))
      (href.2.2.1 hzero) (S'.controls.epsilon C.firstBand)
      (S'.controls.epsilon_positive C.firstBand)
      (fun q => by rw [S'.controls.epsilon_fixed])
      (fun _ => 1) (fun _ => 1) (fun _ => ⟨[]⟩)
      (fun _ _ => zero_lt_one) (fun _ _ => zero_lt_one)
      (fun _ _ _ he => by simp at he) (fun t ht => (noEarlier t ht).elim)
  obtain ⟨hraw, hretained, hnorm, hzero', hfirst', hside, htaylor, hwindow'⟩ :=
    leaf_first_request_controls C ν R R' hp a ε hε href hext raw hzero hfirst hwindow
  let piece := fun q sign j (hj : j ≤ p) =>
    leafCoupledPieceEvaluation (S'.evaluation q) sign j p ell (hraw sign j hj)
  have hnewjoins : ∀ j ∈ R'.retainedJoins, j < p := by
    intro j hj
    rw [hjoins] at hj
    have hlt : C.firstBand < p := by change C.firstBand.val < C.firstBand.val + 1; omega
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hlt
    · exact (joins j hj).trans hlt
  obtain ⟨B, _, hreadyB⟩ := leaf_bounds_above_working_anchor S'.bounds H hH
    (M + shift) hoffset hclock
  let Hall := B.threshold
  have hHall := B.threshold_expressions
  have hjoin : ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign C.firstBand).collar →
      Hall.Ready (S'.family.test q).path z.re →
      ‖(piece q sign C.firstBand hroot).jet [] z - (piece q sign p le_rfl).jet [] z‖ ≤
        K * Real.exp (-c * (S'.family.test q).path.joinCost C.firstBand z.re) := by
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
      hzero' hfirst' hside hweight htaylor hwindow' hphase hclock (M + shift) hoffset K c hK hc Hall hHall hjoin
  exact ⟨R', shift, S', G, Q, P, hshift, href, hext, hjoins, hexact, hfloor, hrel, hexpr,
    hclock, hphase, hcert, hgrowth, hoffset, hitems, hconstant, hfar, hP, hloss, hsource⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
