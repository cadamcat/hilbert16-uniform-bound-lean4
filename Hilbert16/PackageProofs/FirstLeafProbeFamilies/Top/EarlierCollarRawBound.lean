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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.EarlierCollarPlacement
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.EarlierRawBound
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.EarlierRawComparison
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SamePathReadiness
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
/-!
# An arbitrary earlier raw value on the same later collar

The actual earlier history places the new collar in its upgrade domain.
The preserved path and lift identify the literal raw value there. A paid
current multiplier leaves half of the original positive precision.
Source: 03-separation.tex:1080–1092,1211–1218,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The actual raw term for any earlier child satisfies its paid estimate
throughout the later collar, with no overlap or placement premise. -/
theorem probe_earlier_collar_raw_bound {R R₁ R₂ : PacketRequest m n k b}
    {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    (hp : p.val + 1 < m) (t a : ℝ) (hta : t < a)
    (H₁ : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) t)
    (K c : ℝ) (constant : ∀ q, (Z q).constant = K) (precision : ∀ q, (Z q).precision = c)
    (history : ∀ q, (Z q).contourHistory = S₁.history q)
    (far : ∀ q, (Z q).far.threshold = H₁.threshold)
    {shift : ℝ} (successor : S.Successor shift S₂) (kept : ExpressionsKept S.family S₂.family)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (ε : ℝ) (hε : 0 < ε)
    (refines : (probeChildRequest C ell R p a ε hε).Refines R₂)
    (epsilon : ∀ q, 2 * (S₂.family.test q).geometry.epsilon p ≤ (S₁.family.test q).geometry.epsilon p)
    (rooms : ∀ q sign j u, j ≤ p → ((Z q).selected.geometry.room sign j).start < u →
      ((S₁.family.test q).geometry.room sign j).start < u →
      ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
      ((Z q).selected.geometry.room sign j).collarWidth u = ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
      ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u)
    (Hpay : RateThreshold m)
    (hHpay : ∀ e ∈ Hpay.comparisons, ∃ s ∈ S₂.family.threshold.comparisons, e.1 = s.1)
    (paid : ∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign p).collar →
      Hpay.Ready (S₂.family.test q).path z.re →
      |a - t| * (((S₂.family.test q).geometry.determination sign p).scale p z).re ≤
        (c / 2) * (S₂.family.test q).path.joinCost p z.re) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ s ∈ S₂.family.threshold.comparisons, e.1 = s.1) ∧
      ∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign p).collar →
        (S₂.family.test q).InWindow H z.re →
        t ∈ C.tree.children sign p (prefixCoefficients ell p) →
        ((S₂.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z =
            ((Z q).raw sign).jet [] z ∧
        ‖Complex.exp (((a - t : ℝ) : ℂ) *
            ((S₂.family.test q).geometry.determination sign p).scale p z) *
          ((S₂.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖ ≤
          K * Real.exp (-(c / 2) * (S₂.family.test q).path.joinCost p z.re) := by
  have order₂ : 2 ≤ R₂.taylorOrder :=
    (le_max_right _ _).trans refines.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Hplace, hHplace, place⟩ := probe_earlier_collar_placement S S₁ S₂ P H₁ Z
    history far successor kept clock offset anchor order₂ epsilon rooms
  let H : RateThreshold m :=
    ⟨((Hplace.comparisons ++ H₁.threshold.comparisons) ++ Hpay.comparisons) ++
      S₂.bounds.threshold.comparisons⟩
  have hH₁ : ∀ e ∈ H₁.threshold.comparisons,
      ∃ s ∈ S₂.family.threshold.comparisons, e.1 = s.1 := by
    intro e he
    obtain ⟨u, hu, heu⟩ := H₁.expressions e he
    obtain ⟨s, hs, hus⟩ := kept u hu
    exact ⟨s, hs, heu.trans hus⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact (List.mem_append.mp he).elim (fun h => (List.mem_append.mp h).elim
        (hHplace e) (hH₁ e)) (hHpay e)
    · exact S₂.bounds.threshold_expressions e he
  · intro q sign z hz hwin support
    have hr : ∀ e ∈ (Hplace.comparisons ++ H₁.threshold.comparisons) ++ Hpay.comparisons,
        e.2 ≤ e.1.eval (S₂.family.test q).path z.re :=
      fun e he => hwin.2 e (List.mem_append_left _ he)
    have hrplace : Hplace.Ready (S₂.family.test q).path z.re :=
      fun e he => hr e (List.mem_append_left _ (List.mem_append_left _ he))
    have hregion := place q sign z hz hrplace
    have same : SamePacketPath (P.selected q).test (S₂.family.test q) :=
      probe_same_path_trans (probe_same_path_of_heq (P.request q) (P.tests q)) (successor q).1
    have lifts : (S₂.evaluation q).lift = ((P.selected q).evaluation ()).lift :=
      (successor q).2.2.1.trans (P.lifts q).symm
    have ready : (Z q).far.threshold.Ready (P.selected q).test.path z.re := by
      rw [far q]
      apply (probe_same_path_ready same H₁.threshold z.re).mpr
      exact fun e he => hr e (List.mem_append_left _ (List.mem_append_right _ he))
    have hcut : t < max 0 (probeChildTransition ell sign p a).budget + 1 := by
      dsimp [probeChildTransition, childBudget]
      linarith [le_max_left a 0, le_max_right 0 (max a 0 + 1)]
    have label : (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈ R₂.labels := by
      apply refines.1
      exact probeChildRequest_window_labels C ell R p a ε hε sign
        (probeTransitionLabels_contains C _ sign _ t hcut (Or.inl ⟨rfl, support, rfl⟩))
    have domain : z ∈ (S₂.evaluation q).domain sign (PacketLabel.child p (prefixCoefficients ell p) t) :=
      (S₂.bounds.coverage q z
        ⟨hwin.1, fun e he => hwin.2 e (List.mem_append_right _ he)⟩).1 sign _
        (Or.inl ⟨⟨p.val + 1, hp⟩, Fin.snoc (prefixCoefficients ell p) t, rfl, label,
          probe_fringe_next_usable sign p hp z
            (probe_collar_subset_fringe (S₂.family.test q).geometry sign p hz)⟩)
    refine ⟨probe_earlier_successor_raw_eq (P.selected q) (Z q) hp (S₂.family.test q)
      (S₂.evaluation q) same lifts sign z hregion.1 hregion.2 ready domain, ?_⟩
    have pay := paid q sign z hz (fun e he => hr e (List.mem_append_right _ he))
    rw [abs_of_nonneg (sub_nonneg.mpr hta.le)] at pay
    have pay' : (a - t) * (((S₂.family.test q).geometry.determination sign p).scale p z).re ≤
        ((Z q).precision / 2) * (S₂.family.test q).path.joinCost p z.re := by
      rw [precision q]
      exact pay
    have hbound := probe_earlier_successor_weighted_bound (P.selected q) (Z q) hp
      (S₂.family.test q) (S₂.evaluation q) same lifts a sign z hregion.1 hregion.2 ready domain pay'
    rwa [constant q, precision q] at hbound

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
