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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstControl
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstFamilyGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstGlue
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstOverlapGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstPacket
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstPieceGlue
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstSeamPins
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstSourcesFromJoin
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceRegularity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootRequest
/-!
# Complete first-band coupling from an arbitrary join estimate

The actual finite pieces and their join estimate are used on the same
selected family, with one strengthened threshold throughout.
Source: 03-separation.tex:174–205,270–294,1065–1116,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- A full actual first join estimate constructs the coupled family,
its quantitative control and exact selected prefixes on that SAME family. -/
theorem leaf_first_family_from_join
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (floor : S.StartFloor)
    (hp : C.firstBand.val + 1 < m) (ell : Space m)
    (input : ∀ q sign (j : Fin m), j ≤ (⟨C.firstBand.val + 1, hp⟩ : Fin m) →
      FormulaEvaluation (S.evaluation q) (coupledFormula sign j ⟨C.firstBand.val + 1, hp⟩ ell)
        (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (raw : ∀ sign j, j ≤ (⟨C.firstBand.val + 1, hp⟩ : Fin m) →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (retained : ∀ j, j < (⟨C.firstBand.val + 1, hp⟩ : Fin m) → j ∈ R.retainedJoins)
    (joins : ∀ j ∈ R.retainedJoins, j < (⟨C.firstBand.val + 1, hp⟩ : Fin m))
    (normalizations : ∀ j : Fin m, j ≤ (⟨C.firstBand.val + 1, hp⟩ : Fin m) →
      ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < (⟨C.firstBand.val + 1, hp⟩ : Fin m) then ell l else 0)
    (hzero : [] ∈ R.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (hside : Hilbert16.RootTargets.leadingSideWeight F ≤ R.minimumSideWeight)
    (hweight : 2 + ∑ j, |ell j| ≤ R.minimumSideWeight)
    (htaylor : 2 ≤ R.taylorOrder) (hwindow : 2 ≤ R.collarWindowConstant)
    (phase : UniformHorizontalPhase S.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (M : ℝ) (offset : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1)
    (hjoin : ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign C.firstBand).collar →
      H.Ready (S.family.test q).path z.re →
      ‖(input q sign C.firstBand (by change C.firstBand.val ≤ C.firstBand.val + 1; omega)).jet [] z -
        (input q sign ⟨C.firstBand.val + 1, hp⟩ le_rfl).jet [] z‖ ≤
        K * Real.exp (-c * (S.family.test q).path.joinCost C.firstBand z.re)) :
    ∃ (G : CoupledFamily S.family S.evaluation ⟨C.firstBand.val + 1, hp⟩ ell)
      (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G),
      G.bounds.constant = S.bounds.constant ∧ Q.far.threshold = G.bounds.threshold ∧
      (∀ q, (P.selected q).history = S.history q ∧
        (P.selected q).control.far.threshold = Q.far.threshold ∧
        (P.selected q).coupled.bounds.threshold = G.bounds.threshold) ∧
      (∀ q sign, (G.packet q sign).piece = rootAlignedPieces (S.evaluation q) ell (input q) sign) ∧
      G.sourceCount = G.bounds.sourceCount + 1 ∧
      G.sourcePrecision = min G.bounds.sourcePrecision (min (c / 2) 1) ∧
      G.commonBound = max G.bounds.constant (2 * K) ∧
      Q.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      (∀ q u, G.bounds.threshold.Ready (S.family.test q).path u →
        S.bounds.threshold.Ready (S.family.test q).path u ∧ H.Ready (S.family.test q).path u ∧
        (S.family.test q).workingAnchor ≤ u) ∧
      ∀ q sign r, (G.packet q sign).sourceBand r = ⟨C.firstBand.val + 1, hp⟩ := by
  classical
  let p : Fin m := ⟨C.firstBand.val + 1, hp⟩
  have hp1 : p.val = 1 := by dsimp [p]; rw [C.firstBand_zero]
  have hroot : C.firstBand ≤ p := (by change C.firstBand.val ≤ C.firstBand.val + 1; omega)
  let piece := fun q => rootAlignedPieces (S.evaluation q) ell (input q)
  obtain ⟨B₀, _, ready₀⟩ := leaf_bounds_above_working_anchor S.bounds H hH M offset clock
  have join :  ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign C.firstBand).collar →
      B₀.threshold.Ready (S.family.test q).path z.re →
      ‖(piece q sign C.firstBand (by change C.firstBand.val ≤ C.firstBand.val + 1; omega)).jet [] z -
        (piece q sign ⟨C.firstBand.val + 1, hp⟩ le_rfl).jet [] z‖ ≤
        K * Real.exp (-c * (S.family.test q).path.joinCost C.firstBand z.re) := by
    intro q sign z hz hr
    have hr₀ := ready₀ q z.re hr
    have hw : (S.family.test q).InWindow S.bounds.threshold z.re :=
      ⟨(sub_le_self _ R.backstep_nonnegative).trans hr₀.2.2, hr₀.1⟩
    unfold piece
    rw [Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_aligned_join S.bounds.toUniformPacketBounds ell q (input q) raw sign C.firstBand p
      hroot le_rfl rfl hz hw]
    exact hjoin q sign z hz hr₀.2.1
  obtain ⟨B, loss, w, rule, count, source, hconstant, hloss, hready, hw, hwidth,
      hliteral, hsmooth, hleft, hright, hsmall, hcount, hsupport, hdefect, hbounds⟩ :=
    leaf_first_sources_from_join S hp ell piece raw hzero phase clock M offset K c hK hc B₀.threshold B₀.threshold_expressions join
  have hregular := fun q sign j hj => leaf_coupled_piece_contDiffOn (S.evaluation q)
    sign j p ell (piece q sign j hj)
  have hdomain : ∀ q sign j, j ≤ p → ∀ z ∈ (S.family.test q).admittedRegion B.threshold sign j .band,
      z ∈ (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
    fun q sign j hj z hz => (B.coverage q z hz.2).1 sign _ (Or.inl ⟨j, _, rfl, raw sign j hj, hz.1⟩)
  have glue := fun q sign => leaf_first_piece_gluing (S.evaluation q) sign p hp1 hroot ell B.threshold
    (piece q sign) (hdomain q sign) (hregular q sign) (w q C.firstBand) (hw q C.firstBand)
    (fun u hu => hwidth q sign C.firstBand u hu)
  choose value rate hv hr hs ha hl hrs hrl using glue
  have hv' q sign : value q sign = fun z => (1 - (rule q sign C.firstBand).value z) *
      (piece q sign C.firstBand hroot).jet [] z +
      (rule q sign C.firstBand).value z * (piece q sign p le_rfl).jet [] z := by
    rw [hv q sign, hliteral]
    rfl
  have hr' q sign l : rate q sign l = fun z => (1 - (rule q sign C.firstBand).value z) *
      ((S.family.test q).geometry.determination sign C.firstBand).scale l z +
      (rule q sign C.firstBand).value z * ((S.family.test q).geometry.determination sign p).scale l z := by
    rw [hr q sign l, hliteral]
    rfl
  let packet := fun q sign => leafFirstPacket (S.evaluation q) sign p hp1 hroot ell B.threshold
    (hweight.trans (S.family.test q).side_weight_guard) (piece q sign) (hdomain q sign) (rule q sign)
    (hleft q sign) (hright q sign) (value q sign) (rate q sign)
    (hv' q sign) (hr' q sign) (hs q sign) (ha q sign) (fun j hj z hz _ _ => hl q sign j hj z hz) (hrs q sign) (hrl q sign)
    K c hK hc (fun z hz hr => join q sign z hz (hready q z.re hr.2).2.1)
    (count q sign) (source q sign) (hsupport q sign) (by
      intro z hz hr
      rw [hv q sign]
      exact hdefect q sign z hz hr.2)
  let G : CoupledFamily S.family S.evaluation p ell := {
    bounds := B
    packet := packet
    sourceCount := B.sourceCount + 1
    sourcePrecision := min B.sourcePrecision (min (c / 2) 1)
    sourcePrecision_positive := lt_min B.sourcePrecision_positive (lt_min (half_pos hc) zero_lt_one)
    commonBound := max B.constant (2 * K)
    commonBound_positive := lt_max_of_lt_left B.constant_positive
    source_count := hcount
    source_precision := fun q sign r => (hbounds q sign r).1
    source_prefactor := fun q sign r => (hbounds q sign r).2.1
    source_cost := fun q sign r => (hbounds q sign r).2.2
    join_precision := by
      intro q sign
      change min B.sourcePrecision (min (c / 2) 1) ≤ c
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    join_constant := by
      intro q sign
      change K ≤ max B.constant (2 * K)
      exact (show K ≤ 2 * K by linarith).trans (le_max_right _ _) }
  obtain ⟨far, hfar, hopen, hvalue, hrate, hcentral⟩ := leaf_first_family_geometry S p hp1 hroot ell G
    (by
      intro q z hz
      have hh := leaf_first_overlap_central (S.family.test q).geometry C.firstBand p C.firstBand_zero hp1 hz
      exact Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_aligned_root (S.evaluation q) ell (input q) hroot (hh true).1 (hh false).1)
    (fun q u hr => (hready q u hr).2.2) (fun q _ => w q C.firstBand)
    (fun q sign u hu => (hwidth q sign C.firstBand u hu).1) hv hr
  have hrootLabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels := by
    intro sign
    have h := raw sign C.firstBand hroot
    rwa [Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero] at h
  obtain ⟨U⟩ := leaf_family_uniform_controls S G far hfar hrootLabel hzero hfirst hside htaylor
  obtain ⟨Q, hQfar, hQloss, _, _⟩ := leaf_first_family_control S floor hp1 G far hfar U raw retained
    normalizations htaylor hwindow (by
      intro q sign j u hu
      rw [← U.epsilon_fixed q j]
      exact (S.family.test q).geometry.collar_width_quarter sign j u hu)
    hopen hvalue hrate hcentral (by
      intro q sign r z hinner _ _
      exact (lt_irrefl p hinner).elim)
    loss (by
      intro q sign j hj z hz
      exact (hsmooth q sign j z hz).of_le (by simp)) (by
      intro q sign j hj z hz hr
      exact hsmall q sign j z hz (far.packet_ready q z.re hr))
  obtain ⟨P, hP⟩ := selected_coupled_family S exact G Q joins
  refine ⟨G, Q, P, hconstant, ?_, ?_, (fun _ _ => rfl), rfl, rfl, rfl, ?_, (fun q u hr =>
    ⟨(hready q u hr).1, (ready₀ q u (hready q u hr).2.1).2.1, (hready q u hr).2.2⟩), fun _ _ _ => rfl⟩
  · rw [hQfar, hfar]
  · intro q
    exact ⟨(hP q).1, (hP q).2.1, (hP q).2.2.1⟩
  · rw [hQloss]
    exact hloss

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
