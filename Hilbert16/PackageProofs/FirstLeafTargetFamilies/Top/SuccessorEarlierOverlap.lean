import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.EarlierRawBound
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.EarlierRawComparison
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeCollarBudget
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathReadiness
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
/-!
# An earlier raw contribution on the actual successor overlap

A common earlier threshold and the later multiplier threshold are combined
before all members. Actual inputs and lifts identify the literal raw child.
The old selected-fringe and above-collar conditions remain explicit.
Source: 03-separation.tex:1080–1092,1211–1218,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The same earlier records and a paid successor give one permitted
threshold for the literal weighted raw child on the common region. -/
theorem leaf_successor_earlier_overlap (C : PacketCore Tag F n b) (D : PacketData C)
    (ell : Space m) (p : Fin m) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p ell) (P : SelectedCoupledFamily D.pathSupply G)
    (hp : p.val + 1 < m) (a target δ : ℝ) (hδ : 0 < δ) (hearlier : a < target)
    (H₁ : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) a)
    (K c : ℝ) (identities : ∀ q, (Z q).constant = K ∧ (Z q).precision = c ∧
      (Z q).far.threshold = H₁.threshold)
    {R₂ : PacketRequest m n k b} (shift : ℝ)
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
    (href : (leafChildRequest C ell R p target δ hδ).Refines R₂)
    (hrel : S.Successor shift S₂) (hexpr : ExpressionsKept S.family S₂.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (M : ℝ) (offset : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (H₂ : RateThreshold m)
    (hH₂ : ∀ e ∈ H₂.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1)
    (hpaid : ∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign p).collar →
      H₂.Ready (S₂.family.test q).path z.re →
      (target - a) * (((S₂.family.test q).geometry.determination sign p).scale p z).re ≤
        (c / 2) * (S₂.family.test q).path.joinCost p z.re) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign p).collar →
        z ∈ ((Z q).selected.geometry.room sign p).fringe →
        ((Z q).selected.geometry.room sign p).good z.re +
          ((Z q).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z →
        H.Ready (S₂.family.test q).path z.re →
        a ∈ C.tree.children sign p (prefixCoefficients ell p) →
        ((S₂.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z =
          ((Z q).raw sign).jet [] z ∧
        ‖Complex.exp (((target - a : ℝ) : ℂ) *
            ((S₂.family.test q).geometry.determination sign p).scale p z) *
          ((S₂.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤
          K * Real.exp (-(c / 2) * (S₂.family.test q).path.joinCost p z.re) := by
  classical
  let H : RateThreshold m := ⟨H₁.threshold.comparisons ++ H₂.comparisons⟩
  have hH : ∀ e ∈ H.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨t, ht, het⟩ := H₁.expressions e he
      obtain ⟨s, hs, hst⟩ := hexpr t ht
      exact ⟨s, hs, het.trans hst⟩
    · exact hH₂ e he
  have clock₂ : ∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor := by
    obtain ⟨e, he, heq⟩ := clock
    obtain ⟨t, ht, h⟩ := hexpr e he
    exact ⟨t, ht, h.symm.trans heq⟩
  have later q : (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + (M + shift) := by
    rw [(hrel q).2.1]
    linarith [(hrel q).1.2.2.2.2.1, offset q]
  obtain ⟨B, _, paid⟩ := leaf_bounds_above_working_anchor S₂.bounds H hH (M + shift) later clock₂
  refine ⟨B.threshold, B.threshold_expressions, ?_⟩
  intro q sign z hz hzOld above hrB hsupport
  have hr := (paid q z.re hrB).2.1
  have same : SamePacketPath (P.selected q).test (S₂.family.test q) :=
    leaf_same_path_trans (leaf_same_path_of_heq (P.request q) (P.tests q)) (hrel q).1
  have lifts : (S₂.evaluation q).lift = ((P.selected q).evaluation ()).lift :=
    (hrel q).2.2.1.trans (P.lifts q).symm
  have ready : (Z q).far.threshold.Ready (P.selected q).test.path z.re := by
    rw [(identities q).2.2]
    apply (leaf_same_path_ready same H₁.threshold z.re).mpr
    exact fun e he => hr e (List.mem_append_left _ he)
  have hcut : a < max 0 (leafChildTransition ell sign p target).budget + 1 := by
    dsimp [leafChildTransition, childBudget]
    linarith [le_max_left target 0, le_max_right 0 (max target 0 + 1)]
  have hlabel : (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈ R₂.labels := by
    apply href.1
    exact leafChildRequest_window_labels C ell R p target δ hδ sign
      (leafTransitionLabels_contains C _ sign _ a hcut (Or.inl ⟨rfl, hsupport, rfl⟩))
  have domain : z ∈ (S₂.evaluation q).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) a) :=
    (B.coverage q z
      ⟨(sub_le_self _ R₂.backstep_nonnegative).trans (paid q z.re hrB).2.2, hrB⟩).1 sign _
      (Or.inl ⟨⟨p.val + 1, hp⟩, Fin.snoc (prefixCoefficients ell p) a, rfl, hlabel,
        leaf_fringe_next_usable sign p hp z (leaf_collar_subset_fringe _ sign p hz)⟩)
  refine ⟨leaf_earlier_successor_raw_eq (P.selected q) (Z q) hp (S₂.family.test q)
    (S₂.evaluation q) same lifts sign z hzOld above ready domain, ?_⟩
  have paid := hpaid q sign z hz (fun e he => hr e (List.mem_append_right _ he))
  have paid' : (target - a) *
      (((S₂.family.test q).geometry.determination sign p).scale p z).re ≤
      ((Z q).precision / 2) * (S₂.family.test q).path.joinCost p z.re := by
    rw [(identities q).2.1]
    exact paid
  have bound := leaf_earlier_successor_weighted_bound (P.selected q) (Z q) hp
    (S₂.family.test q) (S₂.evaluation q) same lifts target sign z hzOld above ready domain paid'
  rwa [(identities q).1, (identities q).2.1] at bound

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
