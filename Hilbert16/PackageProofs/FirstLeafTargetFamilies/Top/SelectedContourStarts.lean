import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogRates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathReadiness
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedLogComparison
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedSideCosine
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.Separation.ClockValue
/-!
# Common starts of actual earlier and later contours

The parent clock passes its path start. The common earlier threshold then
passes each selected narrowing. Its domain inclusion passes the original
contour start too; the later family's start bound uses its working anchor.
Source: 03-separation.tex:91–112,1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint CollarComparison
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- A test identified with another one has the same common start. -/
private theorem commonStart_lt_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') {u : ℝ} (hu : T'.geometry.commonStart < u) :
    T.geometry.commonStart < u := by
  cases hR
  cases eq_of_heq hT
  exact hu

/-- One permitted numerical threshold passes every selected earlier room,
its original controlled contour room and every later room. -/
theorem leaf_selected_contour_starts {R R₁ R₂ : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    {a : ℝ} (H₁ : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) a)
    (history : ∀ q, (Z q).contourHistory = S₁.history q)
    (far : ∀ q, (Z q).far.threshold = H₁.threshold)
    {shift : ℝ} (successor : S.Successor shift S₂) (kept : ExpressionsKept S.family S₂.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) :
    ∃ c : ℝ, ∀ᶠ x in readyFilter S₂.family, (S₂.family.test x.1).path.anchor + c ≤ x.2 →
      ∀ sign (j : Fin m),
      ((S₂.family.test x.1).geometry.room sign j).start < x.2 ∧
      ((Z x.1).selected.geometry.room sign j).start < x.2 ∧
      ((S₁.family.test x.1).geometry.room sign j).start < x.2 := by
  have clock₂ : ∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor := by
    obtain ⟨t, ht, heq⟩ := clock
    obtain ⟨s, hs, hes⟩ := kept t ht
    exact ⟨s, hs, hes.symm.trans heq⟩
  have anchor₂ : ∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + (offset + shift) := by
    intro q
    have hwa := (successor q).2.1
    have hpa := (successor q).1.2.2.2.2.1
    linarith [anchor q]
  -- one position after the anchor: past both working anchors and the clock positions of the far threshold
  let c : ℝ := max (max (offset + shift + 1) (offset + 1)) (Separation.clockValue H₁.threshold)
  have hc₁ : offset + shift + 1 ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hc₂ : offset + 1 ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hc₃ : Separation.clockValue H₁.threshold ≤ c := le_max_right _ _
  refine ⟨c, ?_⟩
  have hpath : ∀ᶠ x in readyFilter S₂.family, (S₂.family.test x.1).path.anchor + c ≤ x.2 →
      (S₂.family.test x.1).path.start < x.2 := by
    refine Eventually.of_forall fun x hx => ?_
    have hanchor := (S₂.family.test x.1).working_anchor_after_tuning
    have hstart := (S₂.family.test x.1).path.anchor_after_start
    have h₂ := anchor₂ x.1
    linarith
  have htime : ∀ᶠ x in readyFilter S₂.family, (S₂.family.test x.1).path.anchor + c ≤ x.2 →
      S₂.controls.start < x.2 := by
    filter_upwards [hpath, ulog_readyFilter_of_atTop S₂.family
      (eventually_gt_atTop S₂.controls.start)] with x hx ht hpos
    exact ht (hx hpos)
  have hgate : familyGate S₂.family H₁.threshold := by
    intro e he
    obtain ⟨t, ht, het⟩ := H₁.expressions e he
    obtain ⟨s, hs, hts⟩ := kept t ht
    exact ⟨s, hs, het.trans hts⟩
  -- the far threshold: its clock-free comparisons along the filter, its clock comparisons below the position
  have hfar : ∀ᶠ x in readyFilter S₂.family, (S₂.family.test x.1).path.anchor + c ≤ x.2 →
      H₁.threshold.Ready (S₂.family.test x.1).path x.2 := by
    classical
    let Hfree : RateThreshold m := ⟨H₁.threshold.comparisons.filter (fun e => e.1.ClockFree)⟩
    have hfreeGate : familyGate S₂.family Hfree := fun e he => hgate e (List.mem_filter.mp he).1
    have hfreeCF : Hfree.ClockFree := fun e he => of_decide_eq_true (List.mem_filter.mp he).2
    filter_upwards [readyFilter_ready_of_clockFree S₂.family Hfree hfreeGate hfreeCF] with
      x hx hxc e he
    by_cases hcf : e.1.ClockFree
    · exact hx e (List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩)
    · obtain ⟨t, ht, hte⟩ := H₁.expressions e he
      rcases S.clock_split t ht with htf | htc
      · exact absurd (by rw [hte]; exact htf) hcf
      · have hec : e.1 = .sinceAnchor := hte.trans htc
        have hle := Separation.le_clockValue he hec
        show e.2 ≤ e.1.eval (S₂.family.test x.1).path x.2
        rw [hec]
        change e.2 ≤ x.2 - (S₂.family.test x.1).path.anchor
        linarith
  filter_upwards [hpath, htime, hfar] with x hp₀ ht₀ hf₀ hpos sign j
  have hp := hp₀ hpos
  have ht := ht₀ hpos
  have hf := hf₀ hpos
  -- the earlier family's working anchor lies one unit before the time
  have hwS : (S.family.test x.1).workingAnchor + 1 ≤ x.2 := by
    have h₁ := anchor x.1
    have hpa := (successor x.1).1.2.2.2.2.1
    linarith
  have same : SamePacketPath (P.selected x.1).test (S₂.family.test x.1) :=
    leaf_same_path_trans (leaf_same_path_of_heq (P.request x.1) (P.tests x.1)) (successor x.1).1
  have hparent : (P.selected x.1).test.geometry.commonStart < x.2 :=
    commonStart_lt_of_heq (P.request x.1) (P.tests x.1)
      ((S.family.test x.1).commonStart_lt_workingAnchor.trans_le (by linarith))
  have hready : (Z x.1).far.threshold.Ready (P.selected x.1).test.path x.2 := by
    rw [far x.1]
    exact (leaf_same_path_ready same H₁.threshold x.2).mpr hf
  have hselected := (Z x.1).selected_ready x.2 hparent hready sign j
  have hR : (D.pathSupply.state (Z x.1).contourHistory).request = R₁ := by
    rw [history x.1]; exact S₁.request x.1
  have hT : HEq ((D.pathSupply.state (Z x.1).contourHistory).family.test ()) (S₁.family.test x.1) := by
    rw [history x.1]; exact S₁.tests x.1
  have hmem := (Z x.1).selected.domains sign j
    (Goods.ec_good_height_mem_band ((Z x.1).selected.geometry.room sign j) hselected)
  rw [leaf_test_room_domain_of_heq hR hT sign j] at hmem
  have hold : ((S₁.family.test x.1).geometry.room sign j).start < x.2 := by
    simpa only [Goods.ec_atHeight_re] using hmem.1
  refine ⟨?_, hselected, hold⟩
  rw [(S₂.family.test x.1).geometry.common_start]
  refine (S₂.controls.start_bound x.1).trans_lt (max_lt (max_lt hp ?_) ht)
  have hwa : (S₂.family.test x.1).workingAnchor + 1 ≤ x.2 := by
    have h₂ := anchor₂ x.1
    linarith
  have hback := R₂.backstep_nonnegative
  linarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
