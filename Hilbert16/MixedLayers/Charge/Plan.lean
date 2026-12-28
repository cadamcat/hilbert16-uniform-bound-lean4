import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourcePlanKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.RawBoundsPlanned
import Hilbert16.OneRateLayers.Pending.SameFamilyPlanned
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Plans of a charge chart

The plans are the generic finite source plans with the working ordinary room shrunk into the box room
and the connected terminal coefficient room, and the side weight raised to cover the presentations of
the requested charges, the chart's own weight, the affine-clock ratio mass, the budgets, the derivative
order and the prefix mass.

Source: `08-mixed.tex:438–517,1138–1423`; `03-separation.tex:91–205`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.FlagPresentation

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : Hilbert16.Blueprint.RealFlagCoordinates F n b}
  {E : FlagChartExtension D}

theorem sideWeight_nonneg (P : FlagPresentation E) : 0 ≤ P.sideWeight := by
  unfold sideWeight
  refine Finset.sum_nonneg fun t _ => add_nonneg ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  split_ifs
  · positivity
  · exact le_rfl

theorem le_sideWeight (P : FlagPresentation E) (t : Fin P.count) (h : flagFirstIndex (P.exponent t) < m) :
    2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), h⟩ then 0
      else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), h⟩| ≤ P.sideWeight := by
  unfold sideWeight
  refine le_trans ?_ (Finset.single_le_sum (fun t _ => add_nonneg ?_
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (Finset.mem_univ t))
  · rw [dif_pos h]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · split_ifs
    · positivity
    · exact le_rfl

end Hilbert16.OneRateLayers.FlagPresentation

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

/-- The presentation side weight of the charge of a label (zero for a negative charge). -/
def labelWeight (l : Bool × PacketLabel m) : ℝ :=
  if hν : 0 ≤ mixedLeadCharge A l.2.2 then (X.pres _ hν).sideWeight else 0

theorem labelWeight_nonneg (l : Bool × PacketLabel m) : 0 ≤ X.labelWeight l := by
  unfold labelWeight
  split_ifs
  · exact FlagPresentation.sideWeight_nonneg _
  · exact le_rfl

/-- The Cauchy weight of a transition on the presentation of its charge (zero for a negative charge):
four times `1 +` the exponent `matchDegree + transitionDegree + 1` of `FlagPresentation.extract_transition_bound`
with cutoff `max 0 budget + 1`, times `1 +` the exponent mass of the presentation. -/
def transitionWeight (t : TransitionRequest m) : ℝ :=
  if hν : 0 ≤ mixedLeadCharge A t.prefixValues then
    4 * (1 + (((X.pres _ hν).matchDegree t.band.val t.band.isLt.le t.prefixValues : ℝ) +
      ((X.pres _ hν).transitionDegree t.band.val t.band.isLt t.prefixValues (max 0 t.budget + 1) : ℝ) + 1)) *
      (1 + ∑ s, ∑ l, |(X.pres _ hν).exponent s l|)
  else 0

theorem transitionWeight_nonneg (t : TransitionRequest m) : 0 ≤ X.transitionWeight t := by
  unfold transitionWeight
  split_ifs with hν
  · have h2 : 0 ≤ ∑ s, ∑ l, |(X.pres _ hν).exponent s l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  · exact le_rfl

/-- The largest Cauchy weight of the transitions of a request: on the fringe of band `j` the shifted
arguments are at most `exp (θ Re Z_j)` with `θ` the exponent mass over the side weight, so this term
makes the loss of the transition count at most `exp (Re Z_j / 4)`. The source chooses the side weight
after the request (`02-flags.tex:602–615`). -/
def transitionSideWeight (W : PacketRequest m n k b) : ℝ :=
  W.transitions.foldr (fun t s => max (X.transitionWeight t) s) 0

theorem transitionSideWeight_nonneg (W : PacketRequest m n k b) : 0 ≤ X.transitionSideWeight W := by
  unfold transitionSideWeight
  generalize W.transitions = l
  induction l with
  | nil => exact le_rfl
  | cons t l ih => exact ih.trans (le_max_right _ _)

/-- Reserve half the fixed ratio margin as well as the radius of the
finite expansion. Side dominance at this smaller radius leaves room for
the bounded motions in the independent variables.
Source: 08-mixed.tex:217–262,385–397,493–517. -/
def detuningRadius (t : TransitionRequest m) : ℝ :=
  min (X.expansion ((max 0 t.budget + 1) / mixedLeadCoeff A) (1 / (8 * mixedLeadCoeff A)) 2
    (div_pos one_pos (mul_pos (by norm_num) (mixedLeadCoeff_pos A)))).choose_spec.choose_spec.choose
    (X.passage.ratioRadius / 2)

theorem detuningRadius_pos (t : TransitionRequest m) : 0 < X.detuningRadius t :=
  lt_min (X.expansion ((max 0 t.budget + 1) / mixedLeadCoeff A) (1 / (8 * mixedLeadCoeff A)) 2
    (div_pos one_pos (mul_pos (by norm_num) (mixedLeadCoeff_pos A)))).choose_spec.choose_spec.choose_spec.1
    (half_pos X.passage.ratioRadius_positive)

/-- The side weight of a transition that makes the real detuning small against `Re L` at the leading fringe: there
`|Re H| ≤ mass · ∑_{l > i} Re Z_l + C ≤ (mass / sideWeight) Re Z_i + C` (`side_buffer`; the coefficients of `H = W - c₀ L`
vanish up to the leading node) and `Re L ≥ (A_L / 2) Re Z_i`, so `|Re H| ≤ δ₁ Re L` beyond thresholds once the side weight
is at least `4 (1 + mass) / (A_L δ₁)`, `δ₁ = X.detuningRadius t`. The source fixes the cone first and lets the side
constant pay the slope constants after the request (`08-mixed.tex:217–246,494–517`). -/
def detuningWeight (t : TransitionRequest m) : ℝ :=
  4 * (1 + ∑ l, |clockCoefficients (A.clockExpression 1) l - c₀ * clockCoefficients (A.clockExpression 0) l|) /
    (mixedLeadCoeff A * X.detuningRadius t)

theorem detuningWeight_nonneg (t : TransitionRequest m) : 0 ≤ X.detuningWeight t := by
  unfold detuningWeight
  exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    (mul_pos (mixedLeadCoeff_pos A) (X.detuningRadius_pos t)).le

/-- The largest detuning weight of the transitions of a request. -/
def detuningSideWeight (W : PacketRequest m n k b) : ℝ :=
  W.transitions.foldr (fun t s => max (X.detuningWeight t) s) 0

theorem detuningSideWeight_nonneg (W : PacketRequest m n k b) : 0 ≤ X.detuningSideWeight W := by
  unfold detuningSideWeight
  generalize W.transitions = l
  induction l with
  | nil => exact le_rfl
  | cons t l ih => exact ih.trans (le_max_right _ _)

/-- The minimal side weight of the plans. The budget-scaled factor pays the later coefficient mass
of the first affine clock, so side dominance controls its real part at the leading fringe.
Source: `08-mixed.tex:220–240,494–517`. -/
def sideWeight (W : PacketRequest m n k b) : ℝ :=
  (2 + 2 * maxTransitionBudget W) * (1 + maxDerivativeLength W) * (1 + maxPrefixMass W) * (m + 3) *
    (2 + X.extraWeight + 4 * ∑ l, |mixedRatioCoeff A l| + ∑ l ∈ requestedMainLabels W, X.labelWeight l) + X.transitionSideWeight W + X.detuningSideWeight W

/-- The working ordinary room lies in the fixed inner box and in the connected terminal
coefficient room inside the original box. -/
def planRoom (W : PacketRequest m n k b) : Set (ComplexSpace n) :=
  X.boxRoom ∩ (leafComponentRoom (X.jet array).toPacketAtlas W X.boxRoom ∩ X.innerBox)

theorem isOpen_planRoom (W : PacketRequest m n k b) : IsOpen (X.planRoom array W) :=
  X.boxRoom_open.inter ((leafComponentRoom_open_mem _ W X.boxRoom_open X.germ_mem_boxRoom).1.inter
    X.innerOrdinaryRoom.smaller_open)

theorem germ_mem_planRoom (W : PacketRequest m n k b) : (fun j => (b j : ℂ)) ∈ X.planRoom array W :=
  ⟨X.germ_mem_boxRoom, (leafComponentRoom_open_mem _ W X.boxRoom_open X.germ_mem_boxRoom).2,
    X.innerOrdinaryRoom.contains_germ⟩

/-- The finite request plans. -/
def plan : ∀ R' : PacketRequest m n k b, PlannedPacketRequest ((X.jet array).toCore X.nodes_pos) R' :=
  fun R' =>
    let P := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest
    fitPlanRoom P (X.planRoom array P.working) (X.isOpen_planRoom array P.working)
      (X.germ_mem_planRoom array P.working) (X.sideWeight P.working)

/-- The selected charge plan preserves the items paid at its retained joins.
Source: 03-separation.tex:132–147,191–205 and 04-calculus.tex:141–158. -/
theorem plan_held :
    PreparationKeepsHeld ((X.jet array).toCore X.nodes_pos) (fun R => (X.plan array R).working) := by
  intro L R zeros kept
  obtain ⟨⟨labels, uses, normalizations, transitions, earlierTransitions⟩, entries⟩ :=
    buildInitialSourcePlan_keepsHeld ((X.jet array).toCore X.nodes_pos) zeros kept
  exact ⟨⟨labels, uses, normalizations, transitions, earlierTransitions⟩, entries⟩

#print axioms plan_held

theorem plan_sideWeight (R' : PacketRequest m n k b) :
    X.sideWeight (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working ≤
      (X.plan array R').working.minimumSideWeight :=
  fitPlanRoom_sideWeight _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _) _

theorem sideWeight_factor (W : PacketRequest m n k b) :
    1 ≤ (2 + 2 * maxTransitionBudget W) * (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) *
      ((m : ℝ) + 3) := by
  have hB := maxTransitionBudget_nonneg W
  have hM := maxPrefixMass_nonneg W
  have h1 : 1 ≤ 2 + 2 * maxTransitionBudget W := by linarith
  have h2 : 1 ≤ 1 + (maxDerivativeLength W : ℝ) := by
    have : (0 : ℝ) ≤ maxDerivativeLength W := Nat.cast_nonneg _
    linarith
  have h3 : 1 ≤ 1 + maxPrefixMass W := by linarith
  have h4 : (1 : ℝ) ≤ (m : ℝ) + 3 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr

/-- The plans dominate the chart's own weight. -/
theorem extra_sideWeight (R' : PacketRequest m n k b) :
    2 + X.extraWeight ≤ (X.plan array R').working.minimumSideWeight := by
  refine le_trans ?_ (X.plan_sideWeight array R')
  set W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have hs : 0 ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l := Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hx := X.extraWeight_nonneg
  have hclock : 0 ≤ 4 * ∑ l, |mixedRatioCoeff A l| := by positivity
  unfold sideWeight
  calc 2 + X.extraWeight ≤ 2 + X.extraWeight + 4 * ∑ l, |mixedRatioCoeff A l| + ∑ l ∈ requestedMainLabels W, X.labelWeight l := by linarith
    _ ≤ (2 + 2 * maxTransitionBudget W) * (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) * ((m : ℝ) + 3) *
        (2 + X.extraWeight + 4 * ∑ l, |mixedRatioCoeff A l| + ∑ l ∈ requestedMainLabels W, X.labelWeight l) :=
      le_mul_of_one_le_left (by linarith) (sideWeight_factor W)
    _ ≤ _ := (le_add_of_nonneg_right (X.transitionSideWeight_nonneg W)).trans
      (le_add_of_nonneg_right (X.detuningSideWeight_nonneg W))

/-- The plans dominate the presentation side weight of the charge of every requested label. -/
theorem requested_sideWeight (R' : PacketRequest m n k b) {l : Bool × PacketLabel m}
    (hl : (X.plan array R').working.RequestedMainLabel l.1 l.2) :
    X.labelWeight l ≤ (X.plan array R').working.minimumSideWeight := by
  refine le_trans ?_ (X.plan_sideWeight array R')
  set W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have hl' : l ∈ requestedMainLabels W :=
    mem_requestedMainLabels.mpr hl
  have hsum : X.labelWeight l ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l :=
    Finset.single_le_sum (f := fun l => X.labelWeight l) (fun l _ => X.labelWeight_nonneg l) hl'
  have hs : 0 ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l := Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hx := X.extraWeight_nonneg
  have hclock : 0 ≤ 4 * ∑ l, |mixedRatioCoeff A l| := by positivity
  unfold sideWeight
  calc X.labelWeight l ≤ 2 + X.extraWeight + 4 * ∑ l, |mixedRatioCoeff A l| + ∑ l ∈ requestedMainLabels W, X.labelWeight l := by linarith
    _ ≤ (2 + 2 * maxTransitionBudget W) * (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) * ((m : ℝ) + 3) *
        (2 + X.extraWeight + 4 * ∑ l, |mixedRatioCoeff A l| + ∑ l ∈ requestedMainLabels W, X.labelWeight l) :=
      le_mul_of_one_le_left (by linarith) (sideWeight_factor W)
    _ ≤ _ := (le_add_of_nonneg_right (X.transitionSideWeight_nonneg W)).trans
      (le_add_of_nonneg_right (X.detuningSideWeight_nonneg W))

/-- A listed label is paid by the same finite side reserve. -/
theorem label_sideWeight (R' : PacketRequest m n k b) {l : Bool × PacketLabel m}
    (hl : l ∈ (X.plan array R').working.labels) :
    X.labelWeight l ≤ (X.plan array R').working.minimumSideWeight :=
  X.requested_sideWeight array R' (Or.inl hl)

#print axioms requested_sideWeight

/-- The plans dominate the Cauchy weight of every transition of the initial plan. -/
theorem transition_sideWeight (R' : PacketRequest m n k b) :
    X.transitionSideWeight
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working ≤
      (X.plan array R').working.minimumSideWeight := by
  refine le_trans ?_ (X.plan_sideWeight array R')
  set W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have hs : 0 ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l := Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hx := X.extraWeight_nonneg
  have hclock : 0 ≤ 4 * ∑ l, |mixedRatioCoeff A l| := by positivity
  have hf := sideWeight_factor W
  unfold sideWeight
  have hp : 0 ≤ (2 + 2 * maxTransitionBudget W) * (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) *
      ((m : ℝ) + 3) * (2 + X.extraWeight + 4 * ∑ l, |mixedRatioCoeff A l| + ∑ l ∈ requestedMainLabels W, X.labelWeight l) :=
    mul_nonneg (by linarith) (by linarith)
  have hd := X.detuningSideWeight_nonneg W
  linarith

/-- The plans dominate the detuning weight of every transition of the initial plan. -/
theorem detuning_sideWeight (R' : PacketRequest m n k b) :
    X.detuningSideWeight
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working ≤
      (X.plan array R').working.minimumSideWeight := by
  refine le_trans ?_ (X.plan_sideWeight array R')
  set W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have hs : 0 ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l := Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hx := X.extraWeight_nonneg
  have hclock : 0 ≤ 4 * ∑ l, |mixedRatioCoeff A l| := by positivity
  have hf := sideWeight_factor W
  have ht := X.transitionSideWeight_nonneg W
  unfold sideWeight
  have hp : 0 ≤ (2 + 2 * maxTransitionBudget W) * (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) *
      ((m : ℝ) + 3) * (2 + X.extraWeight + 4 * ∑ l, |mixedRatioCoeff A l| + ∑ l ∈ requestedMainLabels W, X.labelWeight l) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Requested labels whose raw function is the central function. -/
def LabelCentral (sign : Bool) (j : Fin m) (α : Space j.val) : Prop :=
  j.val = 0 ∨ (¬ labelAbsent (X.jet array).tree sign ⟨j.castSucc, α⟩ ∧ j.val ≤ (mixedLeadNode A).val)

/-- Present labels after the leading node. -/
def LabelPrefix (sign : Bool) (j : Fin m) (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ ¬ labelAbsent (X.jet array).tree sign ⟨j.castSucc, α⟩ ∧ (mixedLeadNode A).val < j.val

/-- Absent labels other than the root. -/
def LabelAbsent (sign : Bool) (j : Fin m) (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ labelAbsent (X.jet array).tree sign ⟨j.castSucc, α⟩

theorem label_cover (sign : Bool) (j : Fin m) (α : Space j.val) :
    X.LabelCentral array sign j α ∨ X.LabelPrefix array sign j α ∨ X.LabelAbsent array sign j α := by
  unfold LabelCentral LabelPrefix LabelAbsent
  by_cases h0 : j.val = 0
  · exact Or.inl (Or.inl h0)
  by_cases ha : labelAbsent (X.jet array).tree sign ⟨j.castSucc, α⟩
  · exact Or.inr (Or.inr ⟨h0, ha⟩)
  by_cases hl : j.val ≤ (mixedLeadNode A).val
  · exact Or.inl (Or.inr ⟨ha, hl⟩)
  · exact Or.inr (Or.inl ⟨h0, ha, by omega⟩)

end MixedChargeChart

end Hilbert16.MixedLayers
