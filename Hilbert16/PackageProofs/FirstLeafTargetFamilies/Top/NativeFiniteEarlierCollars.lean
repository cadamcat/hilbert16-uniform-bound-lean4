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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CollarUpper
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.EarlierCollarRawBound
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.EarlierMultiplierBudget
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeChildFamily
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
/-!
# One later family for finitely many earlier contour upgrades

All earlier precisions and controlled collar widths are fixed before
choosing one new collar. The original successor clause is used once.
Every earlier comparison then takes place on that same later family.
Source: 03-separation.tex:1080–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint CollarComparison
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- `leafChildRequest` is paid at the ceiling chosen for the finite set
of earlier comparisons. The receipt belongs to the successor used
to evaluate all those comparisons. -/
structure LeafChildContinuation (D : PacketData C) {R : PacketRequest m n k b}
    (ell : Space m) (p : Fin m) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (offset ε : ℝ) (hε : 0 < ε) where
  request : PacketRequest m n k b
  shift : ℝ
  next : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant request
  shift_nonneg : 0 ≤ shift
  refines : (leafChildRequest C ell R p a ε hε).Refines request
  extension : LaterRequestExtension R request
  joins : request.retainedJoins = insert p R.retainedJoins
  exact_history : next.Exact
  start_floor : next.StartFloor
  successor : S.Successor shift next
  expressions : ExpressionsKept S.family next.family
  clock : ∃ e ∈ next.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor
  phase : UniformHorizontalPhase next.family
  certified : D.uniform_forward_anchors.certified request next
  growth : next.GrowthAt (leafChildRequest C ell R p a ε hε) D.uniform_forward_anchors.growthBound
  anchor : ∀ q, (next.family.test q).workingAnchor ≤ (next.family.test q).path.anchor + (offset + shift)
  items : SelectedLeafItems C ell request

theorem leaf_child_continuation_nonempty {R : PacketRequest m n k b}
    (ell : Space m) (p : Fin m) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : SelectedLeafItems C ell R)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (ε : ℝ) (hε : 0 < ε) :
    Nonempty (LeafChildContinuation D ell p a S offset ε hε) := by
  obtain ⟨R₂, shift, hshift, _, refines, extension, _, joins₂, _, items₂, families⟩ :=
    first_leaf_native_child_successors C D ell S certified p a ha joins items offset anchor ε hε
  obtain ⟨S₂, exact₂, floor₂, successor, kept, clock₂, phase₂, certified₂, growth₂, anchor₂, _, _⟩ :=
    families shift le_rfl
  exact ⟨⟨R₂, shift, S₂, hshift, refines, extension, joins₂, exact₂, floor₂, successor,
    kept, clock₂, phase₂, certified₂, growth₂, anchor₂, items₂⟩⟩

/-- Pay all earlier comparisons on the successor selected at the common collar ceiling. -/
theorem leaf_finite_earlier_collars_with_successor {R : PacketRequest m n k b}
    (ell : Space m) (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (retained : ∀ {R' : PacketRequest m n k b},
      SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R' → Prop)
    (select : ∀ ε (hε : 0 < ε),
      ∃ T : LeafChildContinuation D ell p a S offset ε hε, retained T.next)
    (paid : Finset ℝ) (below : ∀ t ∈ paid, t < a)
    (R₁ : {t : ℝ // t ∈ paid} → PacketRequest m n k b)
    (S₁ : ∀ t, SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant (R₁ t))
    (H₁ : ∀ t : {t : ℝ // t ∈ paid}, CoupledFarThreshold G)
    (Z : ∀ (t : {t : ℝ // t ∈ paid}) q, EarlierChildUpgrade (P.selected q) t.val)
    (K c : {t : ℝ // t ∈ paid} → ℝ)
    (data : ∀ t q, (Z t q).constant = K t ∧ (Z t q).precision = c t ∧
      (Z t q).contourHistory = (S₁ t).history q ∧ (Z t q).far.threshold = (H₁ t).threshold)
    (rooms : ∀ t q sign j u, j ≤ p → ((Z t q).selected.geometry.room sign j).start < u →
      (((S₁ t).family.test q).geometry.room sign j).start < u →
      ((Z t q).selected.geometry.room sign j).good u = (((S₁ t).family.test q).geometry.room sign j).good u ∧
      ((Z t q).selected.geometry.room sign j).collarWidth u = (((S₁ t).family.test q).geometry.room sign j).collarWidth u ∧
      ((Z t q).selected.geometry.room sign j).side u = (((S₁ t).family.test q).geometry.room sign j).side u) :
    ∃ (ε : ℝ) (hε : 0 < ε) (T : LeafChildContinuation D ell p a S offset ε hε)
      (H : RateThreshold m),
      retained T.next ∧
      (∀ t, ε ≤ (S₁ t).controls.epsilon p / 2) ∧
      (∀ t, 4 * |a - t.val| * ε ≤ c t / 2) ∧
      (∀ q, (T.next.family.test q).geometry.epsilon p ≤ ε) ∧
      (∀ t q, 2 * (T.next.family.test q).geometry.epsilon p ≤ (S₁ t).controls.epsilon p) ∧
      (∀ e ∈ H.comparisons, ∃ s ∈ T.next.family.threshold.comparisons, e.1 = s.1) ∧
      (∀ t q sign z, z ∈ ((T.next.family.test q).geometry.room sign p).collar →
        H.Ready (T.next.family.test q).path z.re →
        |a - t.val| * (((T.next.family.test q).geometry.determination sign p).scale p z).re ≤
          (c t / 2) * (T.next.family.test q).path.joinCost p z.re) ∧
      ∀ t q sign z, z ∈ ((T.next.family.test q).geometry.room sign p).collar →
        H.Ready (T.next.family.test q).path z.re →
        t.val ∈ C.tree.children sign p (prefixCoefficients ell p) →
        ((T.next.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) t.val)).jet [] z =
            ((Z t q).raw sign).jet [] z ∧
        ‖Complex.exp (((a - t.val : ℝ) : ℂ) *
            ((T.next.family.test q).geometry.determination sign p).scale p z) *
          ((T.next.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) t.val)).jet [] z‖ ≤
          K t * Real.exp (-(c t / 2) * (T.next.family.test q).path.joinCost p z.re) := by
  classical
  let cAll : ℝ → ℝ := fun t => if ht : t ∈ paid then c ⟨t, ht⟩ else 1
  have hcAll : ∀ t ∈ paid, 0 < cAll t := by
    intro t ht
    simpa only [cAll, dif_pos ht, ← (data ⟨t, ht⟩ 0).2.1] using (Z ⟨t, ht⟩ 0).precision_positive
  obtain ⟨δ, hδ, hδbudget⟩ := leaf_finite_earlier_collar_ceiling paid a cAll hcAll
  let values : Finset ℝ := insert 1 ((Finset.univ : Finset {t : ℝ // t ∈ paid}).image
    (fun t => (S₁ t).controls.epsilon p / 2))
  let ceiling : ℝ := values.min' (Finset.insert_nonempty _ _)
  have hceiling : 0 < ceiling := by
    change 0 < values.min' (Finset.insert_nonempty _ _)
    have hmem := Finset.min'_mem values (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp h
      rw [← heq]
      exact half_pos ((S₁ t).controls.epsilon_positive p)
  have hceil (t : {t : ℝ // t ∈ paid}) : ceiling ≤ (S₁ t).controls.epsilon p / 2 :=
    Finset.min'_le values _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
  let ε : ℝ := min δ ceiling
  have hε : 0 < ε := lt_min hδ hceiling
  have hbudget (t : {t : ℝ // t ∈ paid}) : 4 * |a - t.val| * ε ≤ c t / 2 := by
    have h := (mul_le_mul_of_nonneg_left (min_le_left δ ceiling)
      (show 0 ≤ 4 * |a - t.val| by positivity)).trans (hδbudget t.val t.property)
    simpa only [cAll, dif_pos t.property] using h
  obtain ⟨T, hretained⟩ := select ε hε
  have heps (q : ℕ) : (T.next.family.test q).geometry.epsilon p ≤ ε := by
    have h := (T.next.family.test q).join_epsilon_guard p
    have hdemand : (leafChildRequest C ell R p a ε hε).maximumJoinEpsilon p ≤ ε := by
      simp only [leafChildRequest, ite_true]
      exact min_le_right _ _
    exact h.trans ((T.refines.2.2.2.2.2.1 p).trans hdemand)
  have gap (t : {t : ℝ // t ∈ paid}) (q : ℕ) :
      2 * (T.next.family.test q).geometry.epsilon p ≤ (S₁ t).controls.epsilon p := by
    have h := (heps q).trans ((min_le_right δ ceiling).trans (hceil t))
    linarith
  obtain ⟨Hpay, hHpay, upper⟩ := leaf_collar_scale_upper T.next.family
  have paidBound (t : {t : ℝ // t ∈ paid}) (q : ℕ) (sign : Bool) (z : ℂ)
      (hz : z ∈ ((T.next.family.test q).geometry.room sign p).collar)
      (hr : Hpay.Ready (T.next.family.test q).path z.re) :
      |a - t.val| * (((T.next.family.test q).geometry.determination sign p).scale p z).re ≤
        (c t / 2) * (T.next.family.test q).path.joinCost p z.re := by
    have hJ : 0 ≤ (T.next.family.test q).path.joinCost p z.re :=
      (div_pos (Real.exp_pos _) ((T.next.family.test q).geometry.rates_positive sign p z.re hz.1.1)).le
    have hu := upper q sign p z hz hr
    have hεmul := mul_le_mul_of_nonneg_right (heps q) hJ
    have hx : (((T.next.family.test q).geometry.determination sign p).scale p z).re ≤
        4 * ε * (T.next.family.test q).path.joinCost p z.re := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hx (abs_nonneg (a - t.val))
    have hpaid := mul_le_mul_of_nonneg_right (hbudget t) hJ
    nlinarith
  have each (t : {t : ℝ // t ∈ paid}) :=
    leaf_earlier_collar_raw_bound S (S₁ t) T.next P hp t.val a (below t.val t.property)
      (H₁ t) (Z t) (K t) (c t) (fun q => (data t q).1) (fun q => (data t q).2.1)
      (fun q => (data t q).2.2.1) (fun q => (data t q).2.2.2)
      T.successor T.expressions clock offset anchor ε hε T.refines
      (fun q => by rw [(S₁ t).controls.epsilon_fixed]; exact gap t q)
      (rooms t) Hpay hHpay (paidBound t)
  choose Hchild hHchild bound using each
  classical
  let H₀ : RateThreshold m :=
    ⟨(Finset.univ : Finset {t : ℝ // t ∈ paid}).toList.flatMap (fun t => (Hchild t).comparisons)⟩
  have hH₀ : ∀ e ∈ H₀.comparisons, ∃ s ∈ T.next.family.threshold.comparisons, e.1 = s.1 := by
    intro e he
    obtain ⟨t, -, he⟩ := List.mem_flatMap.mp he
    exact hHchild t e he
  have hready : ∀ q u, H₀.Ready (T.next.family.test q).path u →
      ∀ t : {t : ℝ // t ∈ paid}, (Hchild t).Ready (T.next.family.test q).path u :=
    fun q u hu t e he => hu e (List.mem_flatMap.mpr ⟨t, Finset.mem_toList.mpr (Finset.mem_univ t), he⟩)
  let H : RateThreshold m := ⟨H₀.comparisons ++ Hpay.comparisons⟩
  have allowed : ∀ e ∈ H.comparisons, ∃ s ∈ T.next.family.threshold.comparisons, e.1 = s.1 :=
    fun e he => (List.mem_append.mp he).elim (hH₀ e) (hHpay e)
  obtain ⟨B, _, ready⟩ := leaf_bounds_above_working_anchor T.next.bounds H allowed
    (offset + T.shift) T.anchor T.clock
  refine ⟨ε, hε, T, B.threshold, hretained,
    (fun t => (min_le_right δ ceiling).trans (hceil t)), hbudget, heps, gap,
    B.threshold_expressions, ?_, ?_⟩
  · intro t q sign z hz hr
    exact paidBound t q sign z hz (fun e he => (ready q z.re hr).2.1 e (List.mem_append_right _ he))
  · intro t q sign z hz hr support
    have h := ready q z.re hr
    exact bound t q sign z hz
      ⟨(sub_le_self _ T.request.backstep_nonnegative).trans h.2.2,
        hready q z.re (fun e he => h.2.1 e (List.mem_append_left _ he)) t⟩ support

/-- Any finite collection of retained earlier upgrades is small on ONE
actual certified successor, with its full construction metadata retained. -/
theorem leaf_native_finite_earlier_collars {R : PacketRequest m n k b}
    (ell : Space m) (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : SelectedLeafItems C ell R)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (paid : Finset ℝ) (below : ∀ t ∈ paid, t < a)
    (R₁ : {t : ℝ // t ∈ paid} → PacketRequest m n k b)
    (S₁ : ∀ t, SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant (R₁ t))
    (H₁ : ∀ t : {t : ℝ // t ∈ paid}, CoupledFarThreshold G)
    (Z : ∀ (t : {t : ℝ // t ∈ paid}) q, EarlierChildUpgrade (P.selected q) t.val)
    (K c : {t : ℝ // t ∈ paid} → ℝ)
    (data : ∀ t q, (Z t q).constant = K t ∧ (Z t q).precision = c t ∧
      (Z t q).contourHistory = (S₁ t).history q ∧ (Z t q).far.threshold = (H₁ t).threshold)
    (rooms : ∀ t q sign j u, j ≤ p → ((Z t q).selected.geometry.room sign j).start < u →
      (((S₁ t).family.test q).geometry.room sign j).start < u →
      ((Z t q).selected.geometry.room sign j).good u = (((S₁ t).family.test q).geometry.room sign j).good u ∧
      ((Z t q).selected.geometry.room sign j).collarWidth u = (((S₁ t).family.test q).geometry.room sign j).collarWidth u ∧
      ((Z t q).selected.geometry.room sign j).side u = (((S₁ t).family.test q).geometry.room sign j).side u) :
    ∃ (ε : ℝ) (hε : 0 < ε) (R₂ : PacketRequest m n k b) (shift : ℝ)
      (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
      (H : RateThreshold m),
      0 ≤ shift ∧ (leafChildRequest C ell R p a ε hε).Refines R₂ ∧
      LaterRequestExtension R R₂ ∧ R₂.retainedJoins = insert p R.retainedJoins ∧
      S₂.Exact ∧ S₂.StartFloor ∧ S.Successor shift S₂ ∧ ExpressionsKept S.family S₂.family ∧
      (∃ e ∈ S₂.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S₂.family ∧ D.uniform_forward_anchors.certified R₂ S₂ ∧
      S₂.GrowthAt (leafChildRequest C ell R p a ε hε) D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + (offset + shift)) ∧
      SelectedLeafItems C ell R₂ ∧
      (∀ t, ε ≤ (S₁ t).controls.epsilon p / 2) ∧
      (∀ t, 4 * |a - t.val| * ε ≤ c t / 2) ∧
      (∀ q, (S₂.family.test q).geometry.epsilon p ≤ ε) ∧
      (∀ t q, 2 * (S₂.family.test q).geometry.epsilon p ≤ (S₁ t).controls.epsilon p) ∧
      (∀ e ∈ H.comparisons, ∃ s ∈ S₂.family.threshold.comparisons, e.1 = s.1) ∧
      (∀ t q sign z, z ∈ ((S₂.family.test q).geometry.room sign p).collar →
        H.Ready (S₂.family.test q).path z.re →
        |a - t.val| * (((S₂.family.test q).geometry.determination sign p).scale p z).re ≤
          (c t / 2) * (S₂.family.test q).path.joinCost p z.re) ∧
      ∀ t q sign z, z ∈ ((S₂.family.test q).geometry.room sign p).collar →
        H.Ready (S₂.family.test q).path z.re →
        t.val ∈ C.tree.children sign p (prefixCoefficients ell p) →
        ((S₂.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) t.val)).jet [] z =
            ((Z t q).raw sign).jet [] z ∧
        ‖Complex.exp (((a - t.val : ℝ) : ℂ) *
            ((S₂.family.test q).geometry.determination sign p).scale p z) *
          ((S₂.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) t.val)).jet [] z‖ ≤
          K t * Real.exp (-(c t / 2) * (S₂.family.test q).path.joinCost p z.re) := by
  obtain ⟨ε, hε, T, H, _, small, budget, ceiling, gap, cofinal, paidBound, bound⟩ :=
    leaf_finite_earlier_collars_with_successor ell p hp a S P clock offset anchor (fun _ => True)
      (fun δ hδ => by
        obtain ⟨T⟩ := leaf_child_continuation_nonempty ell p a S certified ha joins items offset anchor δ hδ
        exact ⟨T, trivial⟩)
      paid below R₁ S₁ H₁ Z K c data rooms
  exact ⟨ε, hε, T.request, T.shift, T.next, H, T.shift_nonneg, T.refines, T.extension,
    T.joins, T.exact_history, T.start_floor, T.successor, T.expressions, T.clock, T.phase,
    T.certified, T.growth, T.anchor, T.items, small, budget, ceiling, gap, cofinal, paidBound, bound⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
