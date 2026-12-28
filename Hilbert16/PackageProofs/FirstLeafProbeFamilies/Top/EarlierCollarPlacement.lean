import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarPlacement
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonTails
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedCollarClearance
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedContourStarts
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedGoodsComparison
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSideCosine
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
/-!
# Placement beyond an arbitrary retained earlier contour

The two original controlled contour families supply the comparisons.
Their retained contour values place the new collar above the earlier
collar and below its side, uniformly over the selected histories.
Source: 03-separation.tex:1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint CollarComparison
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- A more vertical successor collar lies in the selected fringe of any
earlier upgrade with its original controlled contour values retained. -/
theorem probe_earlier_collar_placement {R R₁ R₂ : PacketRequest m n k b}
    {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    {a : ℝ} (H₁ : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) a)
    (history : ∀ q, (Z q).contourHistory = S₁.history q)
    (far : ∀ q, (Z q).far.threshold = H₁.threshold)
    {shift : ℝ} (successor : S.Successor shift S₂) (kept : ExpressionsKept S.family S₂.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (order₂ : 2 ≤ R₂.taylorOrder)
    (epsilon : ∀ q, 2 * (S₂.family.test q).geometry.epsilon p ≤ (S₁.family.test q).geometry.epsilon p)
    (rooms : ∀ q sign j u, j ≤ p → ((Z q).selected.geometry.room sign j).start < u →
      ((S₁.family.test q).geometry.room sign j).start < u →
      ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
      ((Z q).selected.geometry.room sign j).collarWidth u = ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
      ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign p).collar →
        H.Ready (S₂.family.test q).path z.re →
        z ∈ ((Z q).selected.geometry.room sign p).fringe ∧
        ((Z q).selected.geometry.room sign p).good z.re +
          ((Z q).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z := by
  have same : ∀ q, SamePacketPath (S₂.family.test q) (S₁.family.test q) := by
    intro q
    exact probe_same_path_trans (probe_same_path_symm (successor q).1)
      (probe_same_path_trans (probe_same_path_symm (probe_same_path_of_heq (P.request q) (P.tests q)))
        (probe_selected_contour_path S₁ P.selected Z history q))
  have order₁ : 2 ≤ R₁.taylorOrder := by
    rw [← S₁.request 0, ← history 0]
    exact (Z 0).contour_order
  obtain ⟨c, starts₀⟩ := probe_selected_contour_starts S S₁ S₂ P H₁ Z history far
    successor kept clock offset anchor
  -- the ready filter restricted to the points one position after the anchor
  let lf : Filter (ℕ × ℝ) := readyFilter S₂.family ⊓
    𝓟 {x | (S₂.family.test x.1).path.anchor + c ≤ x.2}
  have hl : lf ≤ readyFilter S₂.family := inf_le_left
  have starts : ∀ᶠ x in lf, ∀ sign (j : Fin m),
      ((S₂.family.test x.1).geometry.room sign j).start < x.2 ∧
      ((Z x.1).selected.geometry.room sign j).start < x.2 ∧
      ((S₁.family.test x.1).geometry.room sign j).start < x.2 :=
    Filter.eventually_inf_principal.mpr starts₀
  have data := probe_selected_goods_under_sides S₁ S₂ P.selected Z
    same order₁ order₂ hl starts
    (fun q sign j u hj hs ho => ⟨(rooms q sign j u hj hs ho).1, (rooms q sign j u hj hs ho).2.2⟩)
  have hclear₀ := probe_selected_collar_clearance S₁ S₂ P.selected Z same
    order₁ order₂ epsilon hl data rooms
  obtain ⟨H₀, hH₀, -, hclear⟩ :=
    (eventually_readyFilter_iff S₂.family _).mp (Filter.eventually_inf_principal.mp hclear₀)
  -- the position enters as one clock comparison of the later family
  have clock₂ : ∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor := by
    obtain ⟨t, ht, heq⟩ := clock
    obtain ⟨s, hs, hes⟩ := kept t ht
    exact ⟨s, hs, hes.symm.trans heq⟩
  obtain ⟨tc, htc, htceq⟩ := clock₂
  refine ⟨⟨H₀.comparisons ++ [(tc.1, c)]⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · rw [List.mem_singleton] at he
      subst he
      exact ⟨tc, htc, rfl⟩
  intro q sign z hz hr
  have hstart : (S₂.family.test q).geometry.commonStart < z.re := by
    rw [← (S₂.family.test q).geometry.common_start sign p]
    exact hz.1.1
  have hpos : (S₂.family.test q).path.anchor + c ≤ z.re := by
    have h := hr (tc.1, c) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [htceq] at h
    change c ≤ z.re - (S₂.family.test q).path.anchor at h
    linarith
  have hc := hclear q z.re hstart (fun e he => hr e (List.mem_append_left _ he)) hpos sign
  exact probe_collar_placement _ _ hz hc.1 hc.2

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
