import Hilbert16.Blueprint.CoupledPackets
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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AlignedPieces
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyUniformControls
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.GeneralFamilyControl
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.GeneralFamilyGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.GeneralFamilyPackets
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.PackageProofs.TerminalIsolation.GluedPieceValues
import Hilbert16.PackageProofs.TerminalIsolation.SeamGlue
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootRequest
/-!
# Complete coupling from all finite adjacent joins

The actual pieces and joins supply one family of packets, quantitative
control and exact selected prefixes at any finite level.
Source: 03-separation.tex:270–294,321–433,1065–1116,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.PackageProofs.TerminalIsolation
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- Build the actual finite coupling and all its controls on the same
selected family, retaining its pieces and common quantitative data. -/
theorem leaf_general_family_from_joins
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (floor : S.StartFloor)
    (p : Fin m) (ell : Space m)
    (input : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S.evaluation q)
      (coupledFormula sign j p ell) (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (raw : ∀ sign j, j ≤ p → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (retained : ∀ j, j < p → j ∈ R.retainedJoins)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (normalizations : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0)
    (hzero : [] ∈ R.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (hside : Hilbert16.RootTargets.leadingSideWeight F ≤ R.minimumSideWeight)
    (htaylor : 2 ≤ R.taylorOrder) (hwindow : 2 ≤ R.collarWindowConstant)
    (phase : UniformHorizontalPhase S.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (dominance : ∀ q, 2 + ∑ j, |ell j| ≤ (S.family.test q).geometry.sideWeight)
    (K β : ℝ) (hK : 0 < K) (hβ : 0 < β) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1)
    (hjoin : ∀ q sign j (hj : j < p) z, z ∈ ((S.family.test q).geometry.room sign j).collar →
      H.Ready (S.family.test q).path z.re →
      ‖(input q sign j hj.le).jet [] z -
        (input q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
          (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
        K * Real.exp (-β * (S.family.test q).path.joinCost j z.re)) :
    ∃ (G : CoupledFamily S.family S.evaluation p ell)
      (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G),
      G.bounds.constant = S.bounds.constant ∧ Q.far.threshold = G.bounds.threshold ∧
      (∀ q, (P.selected q).history = S.history q ∧
        (P.selected q).control.far.threshold = Q.far.threshold ∧
        (P.selected q).coupled.bounds.threshold = G.bounds.threshold) ∧
      Q.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∀ q sign, (G.packet q sign).piece = rootAlignedPieces (S.evaluation q) ell (input q) sign := by
  let piece := fun q => rootAlignedPieces (S.evaluation q) ell (input q)
  obtain ⟨B₀, _, ready₀⟩ := leaf_bounds_above_working_anchor S.bounds H hH offset anchor clock
  have join :  ∀ q sign j (hj : j < p) z, z ∈ ((S.family.test q).geometry.room sign j).collar →
      B₀.threshold.Ready (S.family.test q).path z.re →
      ‖(piece q sign j hj.le).jet [] z -
        (piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
          (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
        K * Real.exp (-β * (S.family.test q).path.joinCost j z.re) := by
    intro q sign j hj z hz hr
    have hr₀ := ready₀ q z.re hr
    have hw : (S.family.test q).InWindow S.bounds.threshold z.re :=
      ⟨(sub_le_self _ R.backstep_nonnegative).trans hr₀.2.2, hr₀.1⟩
    unfold piece
    rw [Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_aligned_join S.bounds.toUniformPacketBounds ell q (input q) raw sign j
      ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ hj.le
      (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj) rfl hz hw]
    exact hjoin q sign j hj z hz hr₀.2.1
  obtain ⟨G, loss, rule, hconstant, hloss, hready, packet, left, right, smooth, small, owned⟩ :=
    leaf_general_family_packets S p ell piece raw hzero phase clock offset anchor
      dominance K β hK hβ B₀.threshold B₀.threshold_expressions join
  obtain ⟨far, hfar, hopen, hvalue, hrate, hcentral⟩ :=
    leaf_general_family_geometry S p ell G input rule left right
      (fun q u hr => (hready q u hr).2.2)
      (fun q sign => (packet q sign).2.1) (fun q sign => (packet q sign).2.2.1)
  have hroot : C.firstBand ≤ p := by change C.firstBand.val ≤ p.val; rw [C.firstBand_zero]; omega
  have hrootLabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels := by
    intro sign
    have h := raw sign C.firstBand hroot
    rwa [Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero] at h
  obtain ⟨U⟩ := leaf_family_uniform_controls S G far hfar hrootLabel hzero hfirst hside htaylor
  obtain ⟨Q, hQfar, hQloss⟩ := leaf_general_family_control S floor G far hfar U raw retained
    normalizations htaylor hwindow (by
      intro q sign j u hu
      rw [← U.epsilon_fixed q j]
      exact (S.family.test q).geometry.collar_width_quarter sign j u hu)
    hopen hvalue hrate hcentral (fun q sign r z hi _ hn => owned q sign r z hn hi)
    loss (by
      intro q sign j hj z hz
      rw [(packet q sign).2.2.2]
      exact smooth q sign j hj z hz) (by
      intro q sign j hj z hz hr
      rw [(packet q sign).2.2.2]
      exact small q sign j hj z hz (far.packet_ready q z.re hr))
  obtain ⟨P, hP⟩ := selected_coupled_family S exact G Q joins
  refine ⟨G, Q, P, hconstant, ?_, (fun q => ⟨(hP q).1, (hP q).2.1, (hP q).2.2.1⟩), ?_, ?_⟩
  · rw [hQfar, hfar]
  · rw [hQloss]
    exact hloss
  · exact fun q sign => (packet q sign).1

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
