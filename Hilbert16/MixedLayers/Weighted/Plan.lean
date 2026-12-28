import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.BinTransitionJoint
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Plans of a weighted charge chart

As for a charge chart: the generic finite source plans with the working ordinary room shrunk into the
box room and the connected terminal coefficient room, and the side weight raised to cover the shared
arguments of the requested charges, the chart's own weight, the budgets, the derivative order and the
prefix mass.

Source: `08-mixed.tex:1138–1423`; `03-separation.tex:91–205`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

/-- The presentation side weight of the charge of a label (zero for a negative charge). -/
def labelWeight (l : Bool × PacketLabel m) : ℝ :=
  if hν : 0 ≤ X.charge l.2.2 then (X.basePres _ hν).sideWeight else 0

theorem labelWeight_nonneg (l : Bool × PacketLabel m) : 0 ≤ X.labelWeight l := by
  unfold labelWeight
  split_ifs
  · exact FlagPresentation.sideWeight_nonneg _
  · exact le_rfl

/-- The bin-transition degrees `(Nw, Np)` of a transition: the witnesses that `bin_transition_regular` gives at the
transition's band, prefix and cutoff `max 0 budget + 1` (chosen once), and `(0, 0)` off the bands with bins or at a
negative charge. The plans reserve side weight for them (`binDegreeSideWeight`), as the charge chart reserves its explicit
transition degree: the producers' degrees are not a fixed formula. -/
def binDegrees (t : TransitionRequest m) : ℕ × ℕ := by
  classical
  exact if h : 0 ≤ X.charge t.prefixValues ∧ X.lead.val < t.band.val ∧ t.band.val < X.binLimit then
    ((X.bin_transition_regular (X.charge t.prefixValues) h.1 t.band.val t.band.isLt h.2.1 h.2.2 t.prefixValues
        (max 0 t.budget + 1)).choose_spec.choose,
      (X.bin_transition_regular (X.charge t.prefixValues) h.1 t.band.val t.band.isLt h.2.1 h.2.2 t.prefixValues
        (max 0 t.budget + 1)).choose_spec.choose_spec.choose)
  else (0, 0)

/-- The side weight reserved for the bin transition of a transition request (zero at a negative charge):
`4 (1 + Nw) (1 + Np) (1 + mass) (1 + ∑ 1/|e|)`, with `(Nw, Np) := binDegrees t`, `mass` the exponent mass of the
presentation and the last sum over the arguments current at the band, `e` their exponent there. On the fringe of band
`j` the shifted arguments are at most `exp (θ Re Z_j)` with `θ` the mass over the side weight, so this term gives
`W^Nw ≤ exp (Re Z_j / 4)` for `W := exp (θ Re Z_j)`, and `W^Np` stays below a quarter power of the current arguments'
decay `exp (-|e| Re Z_j / 2)`. Source: `02-flags.tex:602–615`; `08-mixed.tex:646–675,1138–1225`. -/
def binDegreeWeight (t : TransitionRequest m) : ℝ := by
  classical
  exact if hν : 0 ≤ X.charge t.prefixValues then
    4 * (1 + ((X.binDegrees t).1 : ℝ)) * (1 + ((X.binDegrees t).2 : ℝ)) *
      (1 + ∑ s, ∑ l, |(X.basePres _ hν).exponent s l|) *
      (1 + ∑ s, if (X.basePres _ hν).Current t.band.val s then |(X.basePres _ hν).exponent s t.band|⁻¹ else 0)
  else 0

theorem binDegreeWeight_nonneg (t : TransitionRequest m) : 0 ≤ X.binDegreeWeight t := by
  classical
  unfold binDegreeWeight
  split_ifs with hν
  · have h2 : 0 ≤ ∑ s, ∑ l, |(X.basePres _ hν).exponent s l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ ∑ s, (if (X.basePres _ hν).Current t.band.val s then
        |(X.basePres _ hν).exponent s t.band|⁻¹ else 0) :=
      Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
    positivity
  · exact le_rfl

/-- The bin-transition reserve includes the requested derivative length and the dimension:
the radius has a power `m+1+Np` of the exponential argument bound, so its Cauchy loss must be
paid together with the value loss. Source: `02-flags.tex:602–615`; `08-mixed.tex:1132–1134,1138–1225`. -/
def binDegreeSideWeight (W : PacketRequest m n k b) : ℝ :=
  (4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength W : ℝ))) *
    W.transitions.foldr (fun t s => max (X.binDegreeWeight t) s) 0

theorem binDegreeSideWeight_nonneg (W : PacketRequest m n k b) : 0 ≤ X.binDegreeSideWeight W := by
  unfold binDegreeSideWeight
  refine mul_nonneg (by positivity) ?_
  generalize W.transitions = l
  induction l with
  | nil => exact le_rfl
  | cons t l ih => exact ih.trans (le_max_right _ _)

/-- The explicit transition-degree reserve on final bands, zero outside those bands.
Source: `08-mixed.tex:1132–1134,1138–1225`; `07-regular.tex:478–509`. -/
def finalDegreeWeight (t : TransitionRequest m) : ℝ := by
  classical
  exact if h : 0 ≤ X.charge t.prefixValues ∧ X.binLimit ≤ t.band.val then
    let P := X.basePres (X.charge t.prefixValues) h.1
    let cut : ℝ := max 0 t.budget + 1
    let Nw : ℕ :=
      P.matchDegree t.band.val t.band.isLt.le t.prefixValues +
        P.transitionDegree t.band.val t.band.isLt t.prefixValues cut + 1
    4 * (1 + (Nw : ℝ)) *
      (1 + ∑ s, ∑ l, |P.exponent s l|) *
      (1 + ∑ s, if P.Current t.band.val s then |P.exponent s t.band|⁻¹ else 0)
  else 0

theorem finalDegreeWeight_nonneg (t : TransitionRequest m) : 0 ≤ X.finalDegreeWeight t := by
  classical
  unfold finalDegreeWeight
  split_ifs with h
  · have h2 : 0 ≤ ∑ s, ∑ l, |(X.basePres _ h.1).exponent s l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ ∑ s, (if (X.basePres _ h.1).Current t.band.val s then
        |(X.basePres _ h.1).exponent s t.band|⁻¹ else 0) :=
      Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
    positivity
  · exact le_rfl

/-- The final-band value and Cauchy reserve for a finite request.
Source: `02-flags.tex:602–615`; `08-mixed.tex:1132–1134,1138–1225`. -/
def finalDegreeSideWeight (W : PacketRequest m n k b) : ℝ :=
  (4 * ((m : ℝ) + 2) * (1 + (maxDerivativeLength W : ℝ))) *
    W.transitions.foldr (fun t s => max (X.finalDegreeWeight t) s) 0

theorem finalDegreeSideWeight_nonneg (W : PacketRequest m n k b) : 0 ≤ X.finalDegreeSideWeight W := by
  unfold finalDegreeSideWeight
  refine mul_nonneg (by positivity) ?_
  generalize W.transitions = l
  induction l with
  | nil => exact le_rfl
  | cons t l ih => exact ih.trans (le_max_right _ _)

/-- The minimal side weight of the plans: the budgets, derivative order, prefix mass and nodes times the shared
arguments and the chart's own weight, plus the bin-transition and final-band degree reserves. -/
def sideWeight (W : PacketRequest m n k b) : ℝ :=
  (2 + 2 * maxTransitionBudget W) * (1 + maxDerivativeLength W) * (1 + maxPrefixMass W) * (m + 3) *
    (2 + X.extraWeight + ∑ l ∈ requestedMainLabels W, X.labelWeight l) + X.binDegreeSideWeight W + X.finalDegreeSideWeight W

/-- The working room: the chart box, connected terminal coefficient room, and fixed inner box. -/
def planRoom (W : PacketRequest m n k b) : Set (ComplexSpace n) :=
  X.boxRoom ∩ (leafComponentRoom (X.jet array).toPacketAtlas W X.boxRoom ∩ X.innerBox)

theorem isOpen_planRoom (W : PacketRequest m n k b) : IsOpen (X.planRoom array W) :=
  X.boxRoom_open.inter ((leafComponentRoom_open_mem _ W X.boxRoom_open X.germ_mem_boxRoom).1.inter
    X.innerOrdinaryRoom.smaller_open)

theorem germ_mem_planRoom (W : PacketRequest m n k b) : (fun j => (b j : ℂ)) ∈ X.planRoom array W :=
  ⟨X.germ_mem_boxRoom, (leafComponentRoom_open_mem _ W X.boxRoom_open X.germ_mem_boxRoom).2,
    X.innerOrdinaryRoom.contains_germ⟩

/-- The finite request plans, with working jet order at least two. -/
def plan : ∀ R' : PacketRequest m n k b, PlannedPacketRequest ((X.jet array).toCore X.nodes_pos) R' :=
  fun R' =>
    let P := raisePlanJetOrder
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest 2
    fitPlanRoom P (X.planRoom array P.working) (X.isOpen_planRoom array P.working)
      (X.germ_mem_planRoom array P.working) (X.sideWeight P.working)

/-- The selected weighted plan preserves the items paid at its retained joins.
Source: 03-separation.tex:132–147,191–205 and 04-calculus.tex:141–158. -/
theorem plan_held :
    PreparationKeepsHeld ((X.jet array).toCore X.nodes_pos) (fun R => (X.plan array R).working) := by
  intro L R zeros kept
  obtain ⟨⟨labels, uses, normalizations, transitions, earlierTransitions⟩, entries⟩ :=
    buildInitialSourcePlan_keepsHeld ((X.jet array).toCore X.nodes_pos) zeros kept
  exact ⟨⟨labels, uses, normalizations, transitions, earlierTransitions⟩, entries⟩

#print axioms plan_held

theorem plan_jetOrder (R' : PacketRequest m n k b) : 2 ≤ (X.plan array R').working.jetOrder :=
  raisePlanJetOrder_jetOrder _ 2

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
  have hbw := X.binDegreeSideWeight_nonneg W
  unfold sideWeight
  refine le_add_of_le_of_nonneg ?_ (X.finalDegreeSideWeight_nonneg W)
  calc 2 + X.extraWeight ≤ 2 + X.extraWeight + ∑ l ∈ requestedMainLabels W, X.labelWeight l := by linarith
    _ ≤ _ := le_add_of_le_of_nonneg (le_mul_of_one_le_left (by linarith) (sideWeight_factor W)) hbw

/-- The plans dominate the presentation side weight of the charge of every requested label. -/
theorem requested_sideWeight (R' : PacketRequest m n k b) {l : Bool × PacketLabel m}
    (hl : (X.plan array R').working.RequestedMainLabel l.1 l.2) :
    X.labelWeight l ≤ (X.plan array R').working.minimumSideWeight := by
  refine le_trans ?_ (X.plan_sideWeight array R')
  set W := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  have hl' : l ∈ requestedMainLabels W := mem_requestedMainLabels.mpr hl
  have hsum : X.labelWeight l ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l :=
    Finset.single_le_sum (f := fun l => X.labelWeight l) (fun l _ => X.labelWeight_nonneg l) hl'
  have hs : 0 ≤ ∑ l ∈ requestedMainLabels W, X.labelWeight l := Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hx := X.extraWeight_nonneg
  have hbw := X.binDegreeSideWeight_nonneg W
  unfold sideWeight
  refine le_add_of_le_of_nonneg ?_ (X.finalDegreeSideWeight_nonneg W)
  calc X.labelWeight l ≤ 2 + X.extraWeight + ∑ l ∈ requestedMainLabels W, X.labelWeight l := by linarith
    _ ≤ _ := le_add_of_le_of_nonneg (le_mul_of_one_le_left (by linarith) (sideWeight_factor W)) hbw

/-- The selected side reserve covers every listed label. -/
theorem label_sideWeight (R' : PacketRequest m n k b) {l : Bool × PacketLabel m}
    (hl : l ∈ (X.plan array R').working.labels) :
    X.labelWeight l ≤ (X.plan array R').working.minimumSideWeight :=
  X.requested_sideWeight array R' (Or.inl hl)

#print axioms requested_sideWeight

/-- Requested labels whose raw function is the central function. -/
def LabelCentral (sign : Bool) (j : Fin m) (α : Space j.val) : Prop :=
  j.val = 0 ∨ (¬ labelAbsent (X.jet array).tree sign ⟨j.castSucc, α⟩ ∧ j ≤ X.lead)

/-- Present labels after the leading node on the bands with bins. -/
def LabelWeighted (sign : Bool) (j : Fin m) (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ ¬ labelAbsent (X.jet array).tree sign ⟨j.castSucc, α⟩ ∧ X.lead < j ∧ j.val < X.binLimit

/-- Present labels on the bands without bins. -/
def LabelFinal (sign : Bool) (j : Fin m) (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ ¬ labelAbsent (X.jet array).tree sign ⟨j.castSucc, α⟩ ∧ X.lead < j ∧ X.binLimit ≤ j.val

/-- Absent labels other than the root. -/
def LabelAbsent (sign : Bool) (j : Fin m) (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ labelAbsent (X.jet array).tree sign ⟨j.castSucc, α⟩

theorem label_cover (sign : Bool) (j : Fin m) (α : Space j.val) :
    X.LabelCentral array sign j α ∨ X.LabelWeighted array sign j α ∨ X.LabelFinal array sign j α ∨
      X.LabelAbsent array sign j α := by
  unfold LabelCentral LabelWeighted LabelFinal LabelAbsent
  by_cases h0 : j.val = 0
  · exact Or.inl (Or.inl h0)
  by_cases ha : labelAbsent (X.jet array).tree sign ⟨j.castSucc, α⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h0, ha⟩))
  by_cases hl : j ≤ X.lead
  · exact Or.inl (Or.inr ⟨ha, hl⟩)
  by_cases hb : j.val < X.binLimit
  · exact Or.inr (Or.inl ⟨h0, ha, not_le.mp hl, hb⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, ha, not_le.mp hl, not_lt.mp hb⟩))

end MixedWeightedChart

end Hilbert16.MixedLayers
