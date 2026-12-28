import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewLabelDomains
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
/-!
# The demand of a sum tail fits item by item

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}

section SumFitHelpers

open Classical

private def sumFitTrans (t : TransitionRequest m) : TransitionRequest m :=
  ⟨t.sign, t.band, t.prefixValues, summandBudget t.budget⟩

private def sumFitChildLabel (t : TransitionRequest m) (a : ℝ) : Bool × PacketLabel m :=
  (t.sign, (⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩ : PacketLabel m))

private def sumFitChildUse (t : TransitionRequest m) (a : ℝ) : PacketDomainUse m :=
  ⟨t.sign, ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩, none, t.band, .fringe⟩

private def sumFitChildren (V₁ V₂ : PacketAtlas Tag F n b) (t : TransitionRequest m) : List ℝ :=
  (sumSourceChildren V₁ V₂ t).toList

private def sumFitBalls (V₁ V₂ : PacketAtlas Tag F n b) (y : Bool × PacketLabel m) :
    List (Set (ComplexSpace n)) :=
  [Metric.ball (germPoint b) (labelRadius V₁ y), Metric.ball (germPoint b) (labelRadius V₂ y)]

private def sumFitLabelList (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) (y : Bool × PacketLabel m) :
    List (Set (ComplexSpace n)) :=
  sumFitBalls V₁ V₂ y ++ Ys.flatMap fun Y => Y.baseLabel C y

private def sumFitUseList (C : PacketCore Tag F n b) (Ys : List (ItemDomainLists m n b))
    (u : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  Ys.flatMap fun Y => Y.baseUse C u

private def sumFitTransitionList (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  Ys.flatMap (fun Y => Y.baseTransition C (sumFitTrans t)) ++
    (sumFitChildren V₁ V₂ t).flatMap (fun a => sumFitLabelList C V₁ V₂ Ys (sumFitChildLabel t a)) ++
    (sumFitChildren V₁ V₂ t).flatMap (fun a => sumFitUseList C Ys (sumFitChildUse t a))

private theorem sumFit_coeff_nhds {c} (o : OrdinaryCoefficient n b c) :
    o.domain ∈ nhds (fun j => (b j : ℂ)) :=
  o.domain_open.mem_nhds o.contains_germ

private theorem sumFit_labelTerminal_nhds (C : PacketCore Tag F n b) (x : Bool × PacketLabel m)
    {U : Set (ComplexSpace n)} (hU : U ∈ PacketRequest.labelTerminalDomains C x) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold PacketRequest.labelTerminalDomains at hU
  split_ifs at hU with hx
  · rw [List.mem_singleton] at hU
    subst hU
    exact sumFit_coeff_nhds _
  · simp at hU

private theorem sumFit_window_mem (C : PacketCore Tag F n b) (t : TransitionRequest m)
    {U : Set (ComplexSpace n)} :
    U ∈ PacketRequest.transitionWindowDomains C t ↔
      ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m) (a : ℝ),
        a < max 0 t.budget + 1 ∧
        ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
            α = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
            α = PacketLabel.child j 0 a) ∧
        U = (C.coefficient sign (α.terminalExponent hα)).domain := by
  unfold PacketRequest.transitionWindowDomains
  split_ifs with hfin
  · rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    try rfl
  · exact absurd (PacketRequest.transitionWindowDomains_finite C t) hfin

private theorem sumFit_window_nhds (C : PacketCore Tag F n b) (t : TransitionRequest m)
    {U : Set (ComplexSpace n)} (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  obtain ⟨sign, α, hα, a, -, -, rfl⟩ := (sumFit_window_mem C t).mp hU
  exact sumFit_coeff_nhds _

private theorem sumFit_window_mono (C : PacketCore Tag F n b) (t : TransitionRequest m) {B : ℝ}
    (hB : t.budget ≤ B) {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ PacketRequest.transitionWindowDomains C { t with budget := B } := by
  obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := (sumFit_window_mem C t).mp hU
  refine (sumFit_window_mem C { t with budget := B }).mpr ⟨sign, α, hα, a, ?_, hcase, rfl⟩
  have hm : max 0 t.budget ≤ max 0 B := max_le_max (le_refl (0:ℝ)) hB
  show a < max 0 B + 1
  linarith

private theorem sumFit_baseTransition_mono (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) {U : Set (ComplexSpace n)}
    (hU : U ∈ Y.baseTransition C t) : U ∈ Y.baseTransition C { t with budget := B } := by
  unfold ItemDomainLists.baseTransition at hU ⊢
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact List.mem_append_left _ (List.mem_append_left _ (sumFit_window_mono C t hB h'))
    · exact List.mem_append_left _ (List.mem_append_right _
        (C.transitionDomains_budget t B U hB h'))
  · exact List.mem_append_right _ (Y.transition_budget t B U hB h)

private theorem sumFit_baseTransition_nhds (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (t : TransitionRequest m) {U : Set (ComplexSpace n)} (hU : U ∈ Y.baseTransition C t) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseTransition at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact sumFit_window_nhds C t h'
    · exact C.transitionDomains_nhds t U h'
  · exact Y.transition_nhds t U h

private theorem sumFit_baseLabel_nhds (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)} (hU : U ∈ Y.baseLabel C x) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseLabel at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact sumFit_labelTerminal_nhds C x h'
    · exact C.labelDomains_nhds x U h'
  · exact Y.label_nhds x U h

private theorem sumFit_baseUse_nhds (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)} (hU : U ∈ Y.baseUse C u) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseUse at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact sumFit_labelTerminal_nhds C (u.sign, u.label) h'
    · exact C.useDomains_nhds u U h'
  · exact Y.use_nhds u U h

private theorem sumFit_balls_nhds (V₁ V₂ : PacketAtlas Tag F n b) (y : Bool × PacketLabel m)
    {U : Set (ComplexSpace n)} (hU : U ∈ sumFitBalls V₁ V₂ y) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold sumFitBalls at hU
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl
  · exact Metric.ball_mem_nhds _ (labelRadius_pos V₁ y)
  · exact Metric.ball_mem_nhds _ (labelRadius_pos V₂ y)

private theorem sumFit_labelList_nhds (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) (y : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (hU : U ∈ sumFitLabelList C V₁ V₂ Ys y) : U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold sumFitLabelList at hU
  rcases List.mem_append.mp hU with h | h
  · exact sumFit_balls_nhds V₁ V₂ y h
  · obtain ⟨Y, -, hY⟩ := List.mem_flatMap.mp h
    exact sumFit_baseLabel_nhds C Y y hY

private theorem sumFit_useList_nhds (C : PacketCore Tag F n b) (Ys : List (ItemDomainLists m n b))
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)} (hU : U ∈ sumFitUseList C Ys u) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold sumFitUseList at hU
  obtain ⟨Y, -, hY⟩ := List.mem_flatMap.mp hU
  exact sumFit_baseUse_nhds C Y u hY

private theorem sumFit_transitionList_nhds (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (hU : U ∈ sumFitTransitionList C V₁ V₂ Ys t) : U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold sumFitTransitionList at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · obtain ⟨Y, -, hY⟩ := List.mem_flatMap.mp h'
      exact sumFit_baseTransition_nhds C Y _ hY
    · obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp h'
      exact sumFit_labelList_nhds C V₁ V₂ Ys _ ha
  · obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp h
    exact sumFit_useList_nhds C Ys _ ha

private theorem summandBudget_mono {x y : ℝ} (h : x ≤ y) :
    summandBudget x ≤ summandBudget y := by
  unfold summandBudget
  have := max_le_max (le_refl (0:ℝ)) h
  linarith

private theorem sourcePrefix_terms_mono (T : PacketTree m n b) (s : Bool) (j : Fin m)
    (α : Space j.val) {M M' : ℝ} (hM : M ≤ M') {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T s j α M).terms) :
    a ∈ (sourcePrefixTruncation T s j α M').terms := by
  have h1 := (sourcePrefixTruncation T s j α M).exact_terms a
  have h2 := (sourcePrefixTruncation T s j α M').exact_terms a
  have hc : (sourcePrefixTruncation T s j α M).cutoff ≤
      (sourcePrefixTruncation T s j α M').cutoff := by
    change max 0 M + 1 ≤ max 0 M' + 1
    have := max_le_max (le_refl (0:ℝ)) hM
    linarith
  exact h2.mpr ⟨(h1.mp ha).1, lt_of_lt_of_le (h1.mp ha).2 hc⟩

private theorem sumFit_children_mono (V₁ V₂ : PacketAtlas Tag F n b) (t : TransitionRequest m)
    {B : ℝ} (hB : t.budget ≤ B) {a : ℝ} (ha : a ∈ sumFitChildren V₁ V₂ t) :
    a ∈ sumFitChildren V₁ V₂ { t with budget := B } := by
  unfold sumFitChildren sumSourceChildren at ha ⊢
  rw [Finset.mem_toList] at ha ⊢
  exact sourcePrefix_terms_mono _ _ _ _ (summandBudget_mono hB) ha

private theorem sumFit_transitionList_mono (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B)
    {U : Set (ComplexSpace n)} (hU : U ∈ sumFitTransitionList C V₁ V₂ Ys t) :
    U ∈ sumFitTransitionList C V₁ V₂ Ys { t with budget := B } := by
  unfold sumFitTransitionList at hU ⊢
  simp only [List.mem_append, List.mem_flatMap] at hU ⊢
  rcases hU with (⟨Y, hY, h⟩ | ⟨a, ha, h⟩) | ⟨a, ha, h⟩
  · exact Or.inl (Or.inl ⟨Y, hY, sumFit_baseTransition_mono C Y (sumFitTrans t)
      (summandBudget_mono hB) h⟩)
  · exact Or.inl (Or.inr ⟨a, sumFit_children_mono V₁ V₂ t hB ha, h⟩)
  · exact Or.inr ⟨a, sumFit_children_mono V₁ V₂ t hB ha, h⟩

private theorem sumFit_balls_open (V₁ V₂ : PacketAtlas Tag F n b) (y : Bool × PacketLabel m)
    {U : Set (ComplexSpace n)} (hU : U ∈ sumFitBalls V₁ V₂ y) : IsOpen U := by
  unfold sumFitBalls at hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl
  · exact Metric.isOpen_ball
  · exact Metric.isOpen_ball

private theorem sumFit_labelList_open (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) (y : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (hU : U ∈ sumFitLabelList C V₁ V₂ Ys y) : IsOpen U := by
  unfold sumFitLabelList at hU
  rcases List.mem_append.mp hU with h | h
  · exact sumFit_balls_open V₁ V₂ y h
  · obtain ⟨Y, -, hY⟩ := List.mem_flatMap.mp h
    exact ItemDomainLists.baseLabel_open C Y y U hY

private theorem sumFit_useList_open (C : PacketCore Tag F n b) (Ys : List (ItemDomainLists m n b))
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)} (hU : U ∈ sumFitUseList C Ys u) :
    IsOpen U := by
  unfold sumFitUseList at hU
  obtain ⟨Y, -, hY⟩ := List.mem_flatMap.mp hU
  exact ItemDomainLists.baseUse_open C Y u U hY

private theorem sumFit_transitionList_open (C : PacketCore Tag F n b)
    (V₁ V₂ : PacketAtlas Tag F n b) (Ys : List (ItemDomainLists m n b)) (t : TransitionRequest m)
    {U : Set (ComplexSpace n)} (hU : U ∈ sumFitTransitionList C V₁ V₂ Ys t) : IsOpen U := by
  unfold sumFitTransitionList at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · obtain ⟨Y, -, hY⟩ := List.mem_flatMap.mp h'
      exact ItemDomainLists.baseTransition_open C Y (sumFitTrans t) U hY
    · obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp h'
      exact sumFit_labelList_open C V₁ V₂ Ys _ ha
  · obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp h
    exact sumFit_useList_open C Ys _ ha

/- Sketch. Mirror the `_nhds` facts of the same lists in this file with `IsOpen`: coefficient
domains by `OrdinaryCoefficient.domain_open`, balls by `Metric.isOpen_ball`, base lists by
`ItemDomainLists.baseTransition_open`, `baseLabel_open`, `baseUse_open` and the `PacketCore`
openness laws (Blueprint/FlagCalculus/DemandItemFits.lean, PacketRealizations.lean).
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
/-- Every listed domain is open. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
private theorem sumFitLists_open (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)), U ∈ sumFitTransitionList C V₁ V₂ Ys t → IsOpen U) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)), U ∈ sumFitLabelList C V₁ V₂ Ys x → IsOpen U) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)), U ∈ sumFitUseList C Ys u → IsOpen U) :=
  ⟨fun t _ hU => sumFit_transitionList_open C V₁ V₂ Ys t hU,
    fun x _ hU => sumFit_labelList_open C V₁ V₂ Ys x hU,
    fun u _ hU => sumFit_useList_open C Ys u hU⟩

private def sumFitLists (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) : ItemDomainLists m n b where
  transition := sumFitTransitionList C V₁ V₂ Ys
  label := sumFitLabelList C V₁ V₂ Ys
  use := sumFitUseList C Ys
  transition_nhds := fun _ _ hU => sumFit_transitionList_nhds C V₁ V₂ Ys _ hU
  label_nhds := fun _ _ hU => sumFit_labelList_nhds C V₁ V₂ Ys _ hU
  use_nhds := fun _ _ hU => sumFit_useList_nhds C Ys _ hU
  transition_open := (sumFitLists_open C V₁ V₂ Ys).1
  label_open := (sumFitLists_open C V₁ V₂ Ys).2.1
  use_open := (sumFitLists_open C V₁ V₂ Ys).2.2
  transition_budget := fun _ _ _ hB hU => sumFit_transitionList_mono C V₁ V₂ Ys _ hB hU

private theorem sumFit_mem_transition_base (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) {Y : ItemDomainLists m n b} (hY : Y ∈ Ys)
    (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (h : U ∈ Y.baseTransition C (sumFitTrans t)) :
    U ∈ (sumFitLists C V₁ V₂ Ys).baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  refine List.mem_append_right _ ?_
  show U ∈ sumFitTransitionList C V₁ V₂ Ys t
  unfold sumFitTransitionList
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨Y, hY, h⟩))

private theorem sumFit_mem_transition_child_label (C : PacketCore Tag F n b)
    (V₁ V₂ : PacketAtlas Tag F n b) (Ys : List (ItemDomainLists m n b)) {Y : ItemDomainLists m n b}
    (hY : Y ∈ Ys) (t : TransitionRequest m) (a : ℝ) (ha : a ∈ sumFitChildren V₁ V₂ t)
    {U : Set (ComplexSpace n)} (h : U ∈ Y.baseLabel C (sumFitChildLabel t a)) :
    U ∈ (sumFitLists C V₁ V₂ Ys).baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  refine List.mem_append_right _ ?_
  show U ∈ sumFitTransitionList C V₁ V₂ Ys t
  unfold sumFitTransitionList
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_append_right _ (List.mem_flatMap.mpr ⟨Y, hY, h⟩)⟩

private theorem sumFit_mem_transition_child_use (C : PacketCore Tag F n b)
    (V₁ V₂ : PacketAtlas Tag F n b) (Ys : List (ItemDomainLists m n b)) {Y : ItemDomainLists m n b}
    (hY : Y ∈ Ys) (t : TransitionRequest m) (a : ℝ) (ha : a ∈ sumFitChildren V₁ V₂ t)
    {U : Set (ComplexSpace n)} (h : U ∈ Y.baseUse C (sumFitChildUse t a)) :
    U ∈ (sumFitLists C V₁ V₂ Ys).baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  refine List.mem_append_right _ ?_
  show U ∈ sumFitTransitionList C V₁ V₂ Ys t
  unfold sumFitTransitionList
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨Y, hY, h⟩⟩)

private theorem sumFit_mem_label_base (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) {Y : ItemDomainLists m n b} (hY : Y ∈ Ys)
    (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)} (h : U ∈ Y.baseLabel C x) :
    U ∈ (sumFitLists C V₁ V₂ Ys).baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  refine List.mem_append_right _ ?_
  show U ∈ sumFitLabelList C V₁ V₂ Ys x
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨Y, hY, h⟩)

private theorem sumFit_mem_use_base (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) {Y : ItemDomainLists m n b} (hY : Y ∈ Ys)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)} (h : U ∈ Y.baseUse C u) :
    U ∈ (sumFitLists C V₁ V₂ Ys).baseUse C u := by
  unfold ItemDomainLists.baseUse
  refine List.mem_append_right _ ?_
  show U ∈ sumFitUseList C Ys u
  exact List.mem_flatMap.mpr ⟨Y, hY, h⟩

private theorem sumFit_balls_mem_baseLabel (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) (y : Bool × PacketLabel m)
    {U : Set (ComplexSpace n)} (h : U ∈ sumFitBalls V₁ V₂ y) :
    U ∈ (sumFitLists C V₁ V₂ Ys).baseLabel C y := by
  unfold ItemDomainLists.baseLabel
  refine List.mem_append_right _ ?_
  show U ∈ sumFitLabelList C V₁ V₂ Ys y
  exact List.mem_append_left _ h

private theorem sumFit_balls_mem_transition (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) (t : TransitionRequest m) (a : ℝ)
    (ha : a ∈ sumFitChildren V₁ V₂ t) {U : Set (ComplexSpace n)}
    (h : U ∈ sumFitBalls V₁ V₂ (sumFitChildLabel t a)) :
    U ∈ (sumFitLists C V₁ V₂ Ys).baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  refine List.mem_append_right _ ?_
  show U ∈ sumFitTransitionList C V₁ V₂ Ys t
  unfold sumFitTransitionList
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨a, ha, List.mem_append_left _ h⟩))

private theorem transitionDomains_mem_baseTransition (C : PacketCore Tag F n b)
    (Y : ItemDomainLists m n b) (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (h : U ∈ C.transitionDomains t) : U ∈ Y.baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem labelDomains_mem_baseLabel (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)} (h : U ∈ C.labelDomains x) :
    U ∈ Y.baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem useDomains_mem_baseUse (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)} (h : U ∈ C.useDomains u) :
    U ∈ Y.baseUse C u := by
  unfold ItemDomainLists.baseUse
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem terminal_mem_baseLabel (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.labelTerminalDomains C x) : U ∈ Y.baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem terminal_mem_baseUse (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.labelTerminalDomains C (u.sign, u.label)) : U ∈ Y.baseUse C u := by
  unfold ItemDomainLists.baseUse
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem terminal_mem_baseTransition (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.transitionWindowDomains C t) : U ∈ Y.baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem sumFit_terminal_mem (C : PacketCore Tag F n b) (sign : Bool) (α : PacketLabel m)
    (hα : α.1 = Fin.last m) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.labelTerminalDomains C (sign, α) := by
  unfold PacketRequest.labelTerminalDomains
  split_ifs with h
  · exact List.mem_singleton_self _
  · exact absurd hα h

private theorem sumFit_root_not_terminal (p : Fin m) (π : Space p.val) {x : Bool × PacketLabel m}
    (hα : x.2.1 = Fin.last m) (hx : x.2 = ⟨p.castSucc, π⟩) : False := by
  have h1 : x.2.1.val = p.val := by simp [hx]
  have h2 : x.2.1.val = m := by simp [hα]
  have := p.isLt
  omega

private theorem sumFit_summand_trans_mem {V₁ V₂ : PacketAtlas Tag F n b} {R : PacketRequest m n k b}
    {t' : TransitionRequest m} :
    t' ∈ (summandRequest V₁ V₂ R).transitions ↔ ∃ t ∈ R.transitions, sumFitTrans t = t' := by
  constructor
  · intro h
    have h' : t' ∈ R.transitions.map sumFitTrans := h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h'
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    show sumFitTrans t ∈ R.transitions.map sumFitTrans
    exact List.mem_map_of_mem ht

private theorem sumFit_cut_labels_mem {V₁ V₂ : PacketAtlas Tag F n b}
    {R : PacketRequest m n k b} {x : Bool × PacketLabel m} :
    x ∈ R.labels ∪ summandChildLabels V₁ V₂ R ↔
      x ∈ R.labels ∨ ∃ t ∈ R.transitions, ∃ a ∈ sumFitChildren V₁ V₂ t,
        sumFitChildLabel t a = x := by
  rw [Finset.mem_union]
  unfold summandChildLabels
  rw [List.mem_toFinset]
  constructor
  · rintro (hx | hx)
    · exact Or.inl hx
    · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨a, ha, hx⟩ := List.mem_map.mp hx
      exact Or.inr ⟨t, ht, a, ha, hx⟩
  · rintro (hx | ⟨t, ht, a, ha, hx⟩)
    · exact Or.inl hx
    · exact Or.inr (List.mem_flatMap.mpr
        ⟨t, ht, List.mem_map.mpr ⟨a, ha, hx⟩⟩)

private theorem sumFit_summand_uses_mem {V₁ V₂ : PacketAtlas Tag F n b}
    {R : PacketRequest m n k b} {u : PacketDomainUse m} :
    u ∈ (summandRequest V₁ V₂ R).domainUses ↔
      u ∈ R.domainUses ∨ ∃ t ∈ R.transitions, ∃ a ∈ sumFitChildren V₁ V₂ t,
        sumFitChildUse t a = u := by
  show u ∈ R.domainUses ++ summandChildUses V₁ V₂ R ↔ _
  rw [List.mem_append]
  unfold summandChildUses
  constructor
  · rintro (hu | hu)
    · exact Or.inl hu
    · obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨a, ha, hu⟩ := List.mem_map.mp hu
      exact Or.inr ⟨t, ht, a, ha, hu⟩
  · rintro (hu | ⟨t, ht, a, ha, hu⟩)
    · exact Or.inl hu
    · exact Or.inr (List.mem_flatMap.mpr
        ⟨t, ht, List.mem_map.mpr ⟨a, ha, hu⟩⟩)

private theorem sumFit_summand_refines (V₁ V₂ : PacketAtlas Tag F n b) {L R : PacketRequest m n k b}
    (hLR : L.Refines R) : (summandRequest V₁ V₂ L).Refines (summandRequest V₁ V₂ R) := by
  obtain ⟨hLab, hJ, hD, hU, hSide, hEps, hTr, hNorm, hJet, hTay, hBack, hSm, hLg, hReq⟩ := hLR
  refine ⟨hLab, hJ, hD, ?_, hSide, hEps, ?_, hNorm, hJet, hTay, hBack, hSm, hLg, hReq⟩
  · intro u hu
    rcases sumFit_summand_uses_mem.mp hu with hu | ⟨t, ht, a, ha, hu⟩
    · exact sumFit_summand_uses_mem.mpr (Or.inl (hU u hu))
    · exact sumFit_summand_uses_mem.mpr (Or.inr ⟨t, hTr t ht, a, ha, hu⟩)
  · intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := sumFit_summand_trans_mem.mp ht
    exact sumFit_summand_trans_mem.mpr ⟨t₀, hTr t₀ ht₀, rfl⟩

private theorem sumFit_transfer (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (X Y : ItemDomainLists m n b) {L R : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (hT : ∀ (t : TransitionRequest m) (W : Set (ComplexSpace n)),
      W ∈ Y.baseTransition C (sumFitTrans t) → W ∈ X.baseTransition C t)
    (hTU : ∀ (t : TransitionRequest m) (a : ℝ), a ∈ sumFitChildren V₁ V₂ t →
      ∀ (W : Set (ComplexSpace n)), W ∈ Y.baseUse C (sumFitChildUse t a) →
        W ∈ X.baseTransition C t)
    (hLb : ∀ (x : Bool × PacketLabel m) (W : Set (ComplexSpace n)),
      W ∈ Y.baseLabel C x → W ∈ X.baseLabel C x)
    (hUb : ∀ (u : PacketDomainUse m) (W : Set (ComplexSpace n)),
      W ∈ Y.baseUse C u → W ∈ X.baseUse C u)
    (h : PacketRequest.NewBaseItemDomain C Y (summandRequest V₁ V₂ L) (summandRequest V₁ V₂ R) U) :
    PacketRequest.NewBaseItemDomain C X L R U := by
  rcases h with ⟨t', ht', hnot, hW⟩ | ⟨x, hx, hnot, hW⟩ | ⟨u, hu, hnot, hW⟩
  · obtain ⟨t, ht, rfl⟩ := sumFit_summand_trans_mem.mp ht'
    have htL : t ∉ L.transitions := fun hL' =>
      hnot (sumFit_summand_trans_mem.mpr ⟨t, hL', rfl⟩)
    exact Or.inl ⟨t, ht, htL, hT t U hW⟩
  · exact Or.inr (Or.inl ⟨x, hx, hnot, hLb x U hW⟩)
  · rcases sumFit_summand_uses_mem.mp hu with huR | ⟨t, ht, a, ha, rfl⟩
    · have huL : u ∉ L.domainUses := fun hL' =>
        hnot (sumFit_summand_uses_mem.mpr (Or.inl hL'))
      exact Or.inr (Or.inr ⟨u, huR, huL, hUb u U hW⟩)
    · have htL : t ∉ L.transitions := fun hL' =>
        hnot (sumFit_summand_uses_mem.mpr (Or.inr ⟨t, hL', a, ha, rfl⟩))
      exact Or.inl ⟨t, ht, htL, hTU t a ha U hW⟩

private theorem sumFit_newBall (C : PacketCore Tag F n b) (V₁ V₂ : PacketAtlas Tag F n b)
    (Ys : List (ItemDomainLists m n b)) {L R : PacketRequest m n k b}
    {y : Bool × PacketLabel m}
    (hy : y ∈ R.labels ∪ summandChildLabels V₁ V₂ R)
    (hy' : y ∉ L.labels ∪ summandChildLabels V₁ V₂ L)
    {U : Set (ComplexSpace n)} (hU : U ∈ sumFitBalls V₁ V₂ y) :
    PacketRequest.NewBaseItemDomain C (sumFitLists C V₁ V₂ Ys) L R U := by
  rcases sumFit_cut_labels_mem.mp hy with hyR | ⟨t, ht, a, ha, rfl⟩
  · have hyL : y ∉ L.labels := fun hL' => hy' (sumFit_cut_labels_mem.mpr (Or.inl hL'))
    exact Or.inr (Or.inl ⟨y, hyR, hyL, sumFit_balls_mem_baseLabel C V₁ V₂ Ys y hU⟩)
  · have htL : t ∉ L.transitions := fun hL' =>
      hy' (sumFit_cut_labels_mem.mpr (Or.inr ⟨t, hL', a, ha, rfl⟩))
    exact Or.inl ⟨t, ht, htL, sumFit_balls_mem_transition C V₁ V₂ Ys t a ha hU⟩

private theorem sumFit_ball_mem_left (V₁ V₂ : PacketAtlas Tag F n b) (y : Bool × PacketLabel m) :
    Metric.ball (germPoint b) (labelRadius V₁ y) ∈ sumFitBalls V₁ V₂ y := by
  simp [sumFitBalls]

private theorem sumFit_ball_mem_right (V₁ V₂ : PacketAtlas Tag F n b) (y : Bool × PacketLabel m) :
    Metric.ball (germPoint b) (labelRadius V₂ y) ∈ sumFitBalls V₁ V₂ y := by
  simp [sumFitBalls]

private theorem sumFit_tail_labels_mem (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b)
    (x : Bool × PacketLabel m) :
    x ∈ (tailRequested p π R).labels ↔
      x ∈ R.labels ∨ x = (true, ⟨p.castSucc, π⟩) ∨ x = (false, ⟨p.castSucc, π⟩) := by
  unfold tailRequested
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

private theorem sumFit_leaf_labels_mem (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (x : Bool × PacketLabel m) :
    x ∈ (sumLeafDemand T₁ T₂ R hR).labels ↔
      x ∈ (tailRequested p π R).labels ∨ x ∈ (firstSummandDemand T₁ T₂ R hR).labels ∨
        x ∈ (secondSummandDemand T₁ T₂ R hR).labels := by
  show x ∈ ((tailRequested p π R).labels ∪ (firstSummandDemand T₁ T₂ R hR).labels) ∪
    (secondSummandDemand T₁ T₂ R hR).labels ↔ _
  rw [Finset.mem_union, Finset.mem_union, or_assoc]

private theorem sumFit_leaf_uses_mem (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (u : PacketDomainUse m) :
    u ∈ (sumLeafDemand T₁ T₂ R hR).domainUses ↔
      u ∈ R.domainUses ∨ u ∈ (firstSummandDemand T₁ T₂ R hR).domainUses ∨
        u ∈ (secondSummandDemand T₁ T₂ R hR).domainUses := by
  show u ∈ (R.domainUses ++ (firstSummandDemand T₁ T₂ R hR).domainUses) ++
    (secondSummandDemand T₁ T₂ R hR).domainUses ↔ _
  rw [List.mem_append, List.mem_append, or_assoc]

private theorem sumFit_leaf_trans_mem (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (t : TransitionRequest m) :
    t ∈ (sumLeafDemand T₁ T₂ R hR).transitions ↔
      t ∈ R.transitions ∨ t ∈ (firstSummandDemand T₁ T₂ R hR).transitions ∨
        t ∈ (secondSummandDemand T₁ T₂ R hR).transitions := by
  show t ∈ (R.transitions ++ (firstSummandDemand T₁ T₂ R hR).transitions) ++
    (secondSummandDemand T₁ T₂ R hR).transitions ↔ _
  rw [List.mem_append, List.mem_append, or_assoc]

private theorem sumFit_leaf_req_mem (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (U : Set (ComplexSpace n)) :
    U ∈ (sumLeafDemand T₁ T₂ R hR).ordinaryDomainRequirements ↔
      U ∈ R.ordinaryDomainRequirements ∨ U ∈ (firstSummandDemand T₁ T₂ R hR).ordinaryDomainRequirements ∨
        U ∈ (secondSummandDemand T₁ T₂ R hR).ordinaryDomainRequirements := by
  show U ∈ (R.ordinaryDomainRequirements ++ (firstSummandDemand T₁ T₂ R hR).ordinaryDomainRequirements) ++
    (secondSummandDemand T₁ T₂ R hR).ordinaryDomainRequirements ↔ _
  rw [List.mem_append, List.mem_append, or_assoc]

private def sumFitCut (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) : PacketRequest m n k b :=
  { sumDemand T₁ T₂ R hR with labels := sumCutLabels T₁ T₂ R }

private theorem sumFit_leaf_larger (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (sumLeafDemand T₁ T₂ R hR).ordinary.larger =
      ((sumDemand T₁ T₂ R hR).ordinary.larger ∩
          Metric.ball (germPoint b) (2 * requestRadius T₂.atlas (sumFitCut T₁ T₂ R hR))) ∩
        Metric.ball (germPoint b) (2 * requestRadius T₁.atlas (sumFitCut T₁ T₂ R hR)) := rfl

private theorem sumFit_leaf_smaller (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (sumLeafDemand T₁ T₂ R hR).ordinary.smaller =
      ((sumDemand T₁ T₂ R hR).ordinary.smaller ∩
          Metric.ball (germPoint b) (requestRadius T₂.atlas (sumFitCut T₁ T₂ R hR))) ∩
        Metric.ball (germPoint b) (requestRadius T₁.atlas (sumFitCut T₁ T₂ R hR)) := rfl

private theorem sumFit_sum_larger (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (sumDemand T₁ T₂ R hR).ordinary.larger =
      (R.ordinary.larger ∩ (firstSummandDemand T₁ T₂ R hR).ordinary.larger) ∩
        (secondSummandDemand T₁ T₂ R hR).ordinary.larger := rfl

private theorem sumFit_sum_smaller (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (sumDemand T₁ T₂ R hR).ordinary.smaller =
      (R.ordinary.smaller ∩ (firstSummandDemand T₁ T₂ R hR).ordinary.smaller) ∩
        (secondSummandDemand T₁ T₂ R hR).ordinary.smaller := rfl

private theorem foldr_min_one_le (l : List ℝ) : l.foldr min 1 ≤ 1 := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact (min_le_right _ _).trans ih

private theorem foldr_min_le_of_mem' {l : List ℝ} {a : ℝ} (ha : a ∈ l) : l.foldr min 1 ≤ a := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih ha)

private theorem lt_foldr_min' {l : List ℝ} {x : ℝ} (h1 : x < 1) (h2 : ∀ a ∈ l, x < a) :
    x < l.foldr min 1 := by
  induction l with
  | nil => exact h1
  | cons c l ih =>
    exact lt_min (h2 c (by simp)) (ih fun a ha => h2 a (by simp [ha]))

private theorem requestRadius_lt_of (V : PacketAtlas Tag F n b) (Q : PacketRequest m n k b)
    {x : ℝ} (h1 : x < 1) (h2 : ∀ y ∈ Q.labels, x < labelRadius V y) :
    x < requestRadius V Q := by
  unfold requestRadius
  apply lt_foldr_min' h1
  intro a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  exact h2 y (Finset.mem_toList.mp hy)

private theorem requestRadius_le_label (V : PacketAtlas Tag F n b) (Q : PacketRequest m n k b)
    {y : Bool × PacketLabel m} (hy : y ∈ Q.labels) :
    requestRadius V Q ≤ labelRadius V y := by
  unfold requestRadius
  exact foldr_min_le_of_mem' (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩)

private theorem requestRadius_le_one' (V : PacketAtlas Tag F n b) (Q : PacketRequest m n k b) :
    requestRadius V Q ≤ 1 := by
  unfold requestRadius
  exact foldr_min_one_le _

private theorem dist_lt_two_mul_requestRadius (V : PacketAtlas Tag F n b)
    {Q Q' : PacketRequest m n k b} {z : ComplexSpace n}
    (hd : dist z (germPoint b) < 2 * requestRadius V Q)
    (hnew : ∀ y ∈ Q'.labels, y ∉ Q.labels → dist z (germPoint b) < labelRadius V y) :
    dist z (germPoint b) < 2 * requestRadius V Q' := by
  have hd0 : 0 ≤ dist z (germPoint b) := dist_nonneg
  have key : dist z (germPoint b) / 2 < requestRadius V Q' := by
    apply requestRadius_lt_of
    · have := requestRadius_le_one' V Q
      linarith
    · intro y hy
      by_cases hyQ : y ∈ Q.labels
      · have := requestRadius_le_label V Q hyQ
        linarith
      · have := hnew y hy hyQ
        linarith
  linarith

private theorem dist_lt_requestRadius_new (V : PacketAtlas Tag F n b)
    {Q Q' : PacketRequest m n k b} {z : ComplexSpace n}
    (hd : dist z (germPoint b) < requestRadius V Q)
    (hnew : ∀ y ∈ Q'.labels, y ∉ Q.labels → dist z (germPoint b) < labelRadius V y) :
    dist z (germPoint b) < requestRadius V Q' := by
  apply requestRadius_lt_of
  · have := requestRadius_le_one' V Q
    linarith
  · intro y hy
    by_cases hyQ : y ∈ Q.labels
    · have := requestRadius_le_label V Q hyQ
      linarith
    · exact hnew y hy hyQ

end SumFitHelpers

/- Proof sketch. Write S(R) := summandRequest T₁.atlas T₂.atlas R.
Take the two fixed lists X₁, X₂ supplied by the summands' demand_itemFits.
For each input item x, list the base domains (with X₁ and X₂) of the finitely
many S-items generated by x; append the balls of labelRadius V y for each
V in [T₁.atlas,T₂.atlas] and each label y of S(x). The selector sumCutLabels
reads exactly S(R).labels, not labels added by either abstract nested demand.
All generators are finite and item-local, and transition generators grow
with the budget. Each set is a base listed neighbourhood or a positive-radius
ball. Parts 1–3: apply the nested item-fit clauses at S(L), S(R), transferring
a new S-item to a new input item; tailRequested and unionReq only add fixed
roots or preserve requirements. Use newLabel_domain_mem for the requested
part, and the nested clauses for nested demands, without enumerating their
opaque labels. Part 4: use the nested fourth clauses for the two demand
rooms, then the selected outer cut. Old selected labels have radii at least
the old minimum; new selected labels are generated by a new input item, so
their listed balls contain closure V and hence both V and W. This proves
both box inclusions on the same arbitrary room (W,V) from DemandItemFits.
No ball for an internally generated nested-demand label is needed.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
/-- The cut demand of a sum tail fits item by item on lists chosen once.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
theorem sumLeafDemand_itemFits (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h) :
    ∃ X : ItemDomainLists m n b, ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest p π L)
      (hR : PrefixTailRequest p π R), L.Refines R →
        DemandItemFits C X L R (sumLeafDemand T₁ T₂ L hL) (sumLeafDemand T₁ T₂ R hR) := by
  obtain ⟨X₁, hX₁⟩ := T₁.demand_itemFits
  obtain ⟨X₂, hX₂⟩ := T₂.demand_itemFits
  refine ⟨sumFitLists C T₁.atlas T₂.atlas [X₁, X₂], ?_⟩
  intro L R hL hR hLR
  have hX1 : X₁ ∈ [X₁, X₂] := by simp
  have hX2 : X₂ ∈ [X₁, X₂] := by simp
  have N₁ : DemandItemFits C X₁ (summandRequest T₁.atlas T₂.atlas L)
      (summandRequest T₁.atlas T₂.atlas R) (firstSummandDemand T₁ T₂ L hL)
      (firstSummandDemand T₁ T₂ R hR) :=
    hX₁ (summandRequest T₁.atlas T₂.atlas L) (summandRequest T₁.atlas T₂.atlas R)
      ((summandSpec T₁.atlas T₂.atlas).tail L hL) ((summandSpec T₁.atlas T₂.atlas).tail R hR)
      (sumFit_summand_refines T₁.atlas T₂.atlas hLR)
  have N₂ : DemandItemFits C X₂ (summandRequest T₁.atlas T₂.atlas L)
      (summandRequest T₁.atlas T₂.atlas R) (secondSummandDemand T₁ T₂ L hL)
      (secondSummandDemand T₁ T₂ R hR) :=
    hX₂ (summandRequest T₁.atlas T₂.atlas L) (summandRequest T₁.atlas T₂.atlas R)
      ((summandSpec T₁.atlas T₂.atlas).tail L hL) ((summandSpec T₁.atlas T₂.atlas).tail R hR)
      (sumFit_summand_refines T₁.atlas T₂.atlas hLR)
  obtain ⟨N₁a, N₁b, N₁c, N₁d⟩ := N₁
  obtain ⟨N₂a, N₂b, N₂c, N₂d⟩ := N₂
  have tr₁ : ∀ U : Set (ComplexSpace n),
      PacketRequest.NewBaseItemDomain C X₁ (summandRequest T₁.atlas T₂.atlas L)
        (summandRequest T₁.atlas T₂.atlas R) U →
      PacketRequest.NewBaseItemDomain C (sumFitLists C T₁.atlas T₂.atlas [X₁, X₂]) L R U :=
    fun U hU => sumFit_transfer C T₁.atlas T₂.atlas (sumFitLists C T₁.atlas T₂.atlas [X₁, X₂]) X₁
      (fun t W hW => sumFit_mem_transition_base C T₁.atlas T₂.atlas [X₁, X₂] hX1 t hW)
      (fun t a ha W hW =>
        sumFit_mem_transition_child_use C T₁.atlas T₂.atlas [X₁, X₂] hX1 t a ha hW)
      (fun x W hW => sumFit_mem_label_base C T₁.atlas T₂.atlas [X₁, X₂] hX1 x hW)
      (fun u W hW => sumFit_mem_use_base C T₁.atlas T₂.atlas [X₁, X₂] hX1 u hW) hU
  have tr₂ : ∀ U : Set (ComplexSpace n),
      PacketRequest.NewBaseItemDomain C X₂ (summandRequest T₁.atlas T₂.atlas L)
        (summandRequest T₁.atlas T₂.atlas R) U →
      PacketRequest.NewBaseItemDomain C (sumFitLists C T₁.atlas T₂.atlas [X₁, X₂]) L R U :=
    fun U hU => sumFit_transfer C T₁.atlas T₂.atlas (sumFitLists C T₁.atlas T₂.atlas [X₁, X₂]) X₂
      (fun t W hW => sumFit_mem_transition_base C T₁.atlas T₂.atlas [X₁, X₂] hX2 t hW)
      (fun t a ha W hW =>
        sumFit_mem_transition_child_use C T₁.atlas T₂.atlas [X₁, X₂] hX2 t a ha hW)
      (fun x W hW => sumFit_mem_label_base C T₁.atlas T₂.atlas [X₁, X₂] hX2 x hW)
      (fun u W hW => sumFit_mem_use_base C T₁.atlas T₂.atlas [X₁, X₂] hX2 u hW) hU
  unfold DemandItemFits
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- part 1: new terminal labels
    intro sign α hα hNL
    rcases hNL with ⟨hmem, hnot⟩ | ⟨u, hu, hnot, hs, hlab⟩ | ⟨t, ht, hnot, a, ha, hcase⟩
    · rcases (sumFit_leaf_labels_mem T₁ T₂ R hR (sign, α)).mp hmem with
        htail | hfirst | hsecond
      · rcases (sumFit_tail_labels_mem p π R (sign, α)).mp htail with hR' | hroot | hroot
        · have hL' : (sign, α) ∉ L.labels := fun h' =>
            hnot ((sumFit_leaf_labels_mem T₁ T₂ L hL (sign, α)).mpr
              (Or.inl ((sumFit_tail_labels_mem p π L (sign, α)).mpr (Or.inl h'))))
          exact Or.inr (Or.inl ⟨(sign, α), hR', hL',
            terminal_mem_baseLabel C _ (sign, α) (sumFit_terminal_mem C sign α hα)⟩)
        · exact (sumFit_root_not_terminal p π (x := (sign, α)) hα (congrArg Prod.snd hroot)).elim
        · exact (sumFit_root_not_terminal p π (x := (sign, α)) hα (congrArg Prod.snd hroot)).elim
      · have hnot' : (sign, α) ∉ (firstSummandDemand T₁ T₂ L hL).labels := fun h' =>
          hnot ((sumFit_leaf_labels_mem T₁ T₂ L hL (sign, α)).mpr (Or.inr (Or.inl h')))
        exact tr₁ _ (N₁a sign α hα (Or.inl ⟨hfirst, hnot'⟩))
      · have hnot' : (sign, α) ∉ (secondSummandDemand T₁ T₂ L hL).labels := fun h' =>
          hnot ((sumFit_leaf_labels_mem T₁ T₂ L hL (sign, α)).mpr (Or.inr (Or.inr h')))
        exact tr₂ _ (N₂a sign α hα (Or.inl ⟨hsecond, hnot'⟩))
    · rcases (sumFit_leaf_uses_mem T₁ T₂ R hR u).mp hu with huR | hufirst | husecond
      · have huL : u ∉ L.domainUses := fun h' =>
          hnot ((sumFit_leaf_uses_mem T₁ T₂ L hL u).mpr (Or.inl h'))
        subst hs
        subst hlab
        exact Or.inr (Or.inr ⟨u, huR, huL,
          terminal_mem_baseUse C _ u (sumFit_terminal_mem C u.sign u.label hα)⟩)
      · have huL : u ∉ (firstSummandDemand T₁ T₂ L hL).domainUses := fun h' =>
          hnot ((sumFit_leaf_uses_mem T₁ T₂ L hL u).mpr (Or.inr (Or.inl h')))
        exact tr₁ _ (N₁a sign α hα (Or.inr (Or.inl ⟨u, hufirst, huL, hs, hlab⟩)))
      · have huL : u ∉ (secondSummandDemand T₁ T₂ L hL).domainUses := fun h' =>
          hnot ((sumFit_leaf_uses_mem T₁ T₂ L hL u).mpr (Or.inr (Or.inr h')))
        exact tr₂ _ (N₂a sign α hα (Or.inr (Or.inl ⟨u, husecond, huL, hs, hlab⟩)))
    · rcases (sumFit_leaf_trans_mem T₁ T₂ R hR t).mp ht with htR | htfirst | htsecond
      · have htL : t ∉ L.transitions := fun h' =>
          hnot ((sumFit_leaf_trans_mem T₁ T₂ L hL t).mpr (Or.inl h'))
        exact Or.inl ⟨t, htR, htL, terminal_mem_baseTransition C _ t
          ((sumFit_window_mem C t).mpr ⟨sign, α, hα, a, ha, hcase, rfl⟩)⟩
      · have htL : t ∉ (firstSummandDemand T₁ T₂ L hL).transitions := fun h' =>
          hnot ((sumFit_leaf_trans_mem T₁ T₂ L hL t).mpr (Or.inr (Or.inl h')))
        exact tr₁ _ (N₁a sign α hα (Or.inr (Or.inr ⟨t, htfirst, htL, a, ha, hcase⟩)))
      · have htL : t ∉ (secondSummandDemand T₁ T₂ L hL).transitions := fun h' =>
          hnot ((sumFit_leaf_trans_mem T₁ T₂ L hL t).mpr (Or.inr (Or.inr h')))
        exact tr₂ _ (N₂a sign α hα (Or.inr (Or.inr ⟨t, htsecond, htL, a, ha, hcase⟩)))
  · -- part 2: ordinary domain requirements
    intro U hU hUL hUR
    rcases (sumFit_leaf_req_mem T₁ T₂ R hR U).mp hU with hRU | hfirst | hsecond
    · exact absurd hRU hUR
    · have hUL' : U ∉ (firstSummandDemand T₁ T₂ L hL).ordinaryDomainRequirements := fun h' =>
        hUL ((sumFit_leaf_req_mem T₁ T₂ L hL U).mpr (Or.inr (Or.inl h')))
      exact tr₁ U (N₁b U hfirst hUL' hUR)
    · have hUL' : U ∉ (secondSummandDemand T₁ T₂ L hL).ordinaryDomainRequirements := fun h' =>
        hUL ((sumFit_leaf_req_mem T₁ T₂ L hL U).mpr (Or.inr (Or.inr h')))
      exact tr₂ U (N₂b U hsecond hUL' hUR)
  · -- part 3: new base items of the core
    intro U hU
    rcases hU with ⟨t, ht, htP, hUt⟩ | ⟨x, hx, hxP, hUx⟩ | ⟨u, hu, huP, hUu⟩
    · rcases (sumFit_leaf_trans_mem T₁ T₂ R hR t).mp ht with htR | htfirst | htsecond
      · have htL : t ∉ L.transitions := fun h' =>
          htP ((sumFit_leaf_trans_mem T₁ T₂ L hL t).mpr (Or.inl h'))
        exact Or.inl ⟨t, htR, htL, transitionDomains_mem_baseTransition C _ t hUt⟩
      · have htL : t ∉ (firstSummandDemand T₁ T₂ L hL).transitions := fun h' =>
          htP ((sumFit_leaf_trans_mem T₁ T₂ L hL t).mpr (Or.inr (Or.inl h')))
        exact tr₁ U (N₁c U (Or.inl ⟨t, htfirst, htL, hUt⟩))
      · have htL : t ∉ (secondSummandDemand T₁ T₂ L hL).transitions := fun h' =>
          htP ((sumFit_leaf_trans_mem T₁ T₂ L hL t).mpr (Or.inr (Or.inr h')))
        exact tr₂ U (N₂c U (Or.inl ⟨t, htsecond, htL, hUt⟩))
    · rcases (sumFit_leaf_labels_mem T₁ T₂ R hR x).mp hx with htail | hfirst | hsecond
      · rcases (sumFit_tail_labels_mem p π R x).mp htail with hxR | hroot | hroot
        · have hxL : x ∉ L.labels := fun h' =>
            hxP ((sumFit_leaf_labels_mem T₁ T₂ L hL x).mpr
              (Or.inl ((sumFit_tail_labels_mem p π L x).mpr (Or.inl h'))))
          exact Or.inr (Or.inl ⟨x, hxR, hxL, labelDomains_mem_baseLabel C _ x hUx⟩)
        · exact absurd ((sumFit_leaf_labels_mem T₁ T₂ L hL x).mpr (Or.inl
            ((sumFit_tail_labels_mem p π L x).mpr (Or.inr (Or.inl hroot))))) hxP
        · exact absurd ((sumFit_leaf_labels_mem T₁ T₂ L hL x).mpr (Or.inl
            ((sumFit_tail_labels_mem p π L x).mpr (Or.inr (Or.inr hroot))))) hxP
      · have hxL : x ∉ (firstSummandDemand T₁ T₂ L hL).labels := fun h' =>
          hxP ((sumFit_leaf_labels_mem T₁ T₂ L hL x).mpr (Or.inr (Or.inl h')))
        exact tr₁ U (N₁c U (Or.inr (Or.inl ⟨x, hfirst, hxL, hUx⟩)))
      · have hxL : x ∉ (secondSummandDemand T₁ T₂ L hL).labels := fun h' =>
          hxP ((sumFit_leaf_labels_mem T₁ T₂ L hL x).mpr (Or.inr (Or.inr h')))
        exact tr₂ U (N₂c U (Or.inr (Or.inl ⟨x, hsecond, hxL, hUx⟩)))
    · rcases (sumFit_leaf_uses_mem T₁ T₂ R hR u).mp hu with huR | hufirst | husecond
      · have huL : u ∉ L.domainUses := fun h' =>
          huP ((sumFit_leaf_uses_mem T₁ T₂ L hL u).mpr (Or.inl h'))
        exact Or.inr (Or.inr ⟨u, huR, huL, useDomains_mem_baseUse C _ u hUu⟩)
      · have huL : u ∉ (firstSummandDemand T₁ T₂ L hL).domainUses := fun h' =>
          huP ((sumFit_leaf_uses_mem T₁ T₂ L hL u).mpr (Or.inr (Or.inl h')))
        exact tr₁ U (N₁c U (Or.inr (Or.inr ⟨u, hufirst, huL, hUu⟩)))
      · have huL : u ∉ (secondSummandDemand T₁ T₂ L hL).domainUses := fun h' =>
          huP ((sumFit_leaf_uses_mem T₁ T₂ L hL u).mpr (Or.inr (Or.inr h')))
        exact tr₂ U (N₂c U (Or.inr (Or.inr ⟨u, husecond, huL, hUu⟩)))
  · -- part 4: the room fits
    intro V W hVR hWR hWV hclos
    obtain ⟨F₁L, F₁S⟩ := N₁d V W hVR hWR hWV (fun U hU => hclos U (tr₁ U hU))
    obtain ⟨F₂L, F₂S⟩ := N₂d V W hVR hWR hWV (fun U hU => hclos U (tr₂ U hU))
    have new₁ : ∀ y ∈ (sumFitCut T₁ T₂ R hR).labels, y ∉ (sumFitCut T₁ T₂ L hL).labels →
        ∀ z ∈ V, dist z (germPoint b) < labelRadius T₁.atlas y := by
      intro y hy hy' z hz
      have hb := hclos _ (sumFit_newBall C T₁.atlas T₂.atlas [X₁, X₂] (L := L) (R := R) hy hy'
        (sumFit_ball_mem_left T₁.atlas T₂.atlas y))
      exact Metric.mem_ball.mp (hb (subset_closure hz))
    have new₂ : ∀ y ∈ (sumFitCut T₁ T₂ R hR).labels, y ∉ (sumFitCut T₁ T₂ L hL).labels →
        ∀ z ∈ V, dist z (germPoint b) < labelRadius T₂.atlas y := by
      intro y hy hy' z hz
      have hb := hclos _ (sumFit_newBall C T₁.atlas T₂.atlas [X₁, X₂] (L := L) (R := R) hy hy'
        (sumFit_ball_mem_right T₁.atlas T₂.atlas y))
      exact Metric.mem_ball.mp (hb (subset_closure hz))
    constructor
    · rintro z ⟨hzP, hzV⟩
      rw [sumFit_leaf_larger T₁ T₂ L hL, sumFit_sum_larger T₁ T₂ L hL] at hzP
      rw [sumFit_leaf_larger T₁ T₂ R hR, sumFit_sum_larger T₁ T₂ R hR]
      obtain ⟨⟨hzO, hb2⟩, hb1⟩ := hzP
      obtain ⟨⟨_, hzOF1⟩, hzOF2⟩ := hzO
      refine ⟨⟨⟨⟨hVR hzV, F₁L ⟨hzOF1, hzV⟩⟩, F₂L ⟨hzOF2, hzV⟩⟩, ?_⟩, ?_⟩
      · exact Metric.mem_ball.mpr (dist_lt_two_mul_requestRadius T₂.atlas
          (Q := sumFitCut T₁ T₂ L hL) (Q' := sumFitCut T₁ T₂ R hR)
          (Metric.mem_ball.mp hb2) (fun y hy hy' => new₂ y hy hy' z hzV))
      · exact Metric.mem_ball.mpr (dist_lt_two_mul_requestRadius T₁.atlas
          (Q := sumFitCut T₁ T₂ L hL) (Q' := sumFitCut T₁ T₂ R hR)
          (Metric.mem_ball.mp hb1) (fun y hy hy' => new₁ y hy hy' z hzV))
    · rintro z ⟨hzP, hzW⟩
      have hzV : z ∈ V := hWV hzW
      rw [sumFit_leaf_smaller T₁ T₂ L hL, sumFit_sum_smaller T₁ T₂ L hL] at hzP
      rw [sumFit_leaf_smaller T₁ T₂ R hR, sumFit_sum_smaller T₁ T₂ R hR]
      obtain ⟨⟨hzO, hs2⟩, hs1⟩ := hzP
      obtain ⟨⟨_, hzOF1⟩, hzOF2⟩ := hzO
      refine ⟨⟨⟨⟨hWR hzW, F₁S ⟨hzOF1, hzW⟩⟩, F₂S ⟨hzOF2, hzW⟩⟩, ?_⟩, ?_⟩
      · exact Metric.mem_ball.mpr (dist_lt_requestRadius_new T₂.atlas
          (Q := sumFitCut T₁ T₂ L hL) (Q' := sumFitCut T₁ T₂ R hR)
          (Metric.mem_ball.mp hs2) (fun y hy hy' => new₂ y hy hy' z hzV))
      · exact Metric.mem_ball.mpr (dist_lt_requestRadius_new T₁.atlas
          (Q := sumFitCut T₁ T₂ L hL) (Q' := sumFitCut T₁ T₂ R hR)
          (Metric.mem_ball.mp hs1) (fun y hy hy' => new₁ y hy hy' z hzV))

end Hilbert16.OwningSymbols
