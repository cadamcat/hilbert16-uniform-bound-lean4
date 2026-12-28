import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.NumericalColumn.CommonColumns
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
/-! # Rate comparisons in a finite primitive cohort

The common column construction inherits the comparison expressions of
its controlled family. A delay measured from each member's anchor is
independent of the common rates and gaps.
Source: `03-separation.tex:149–172`, `04-calculus.tex:59–77,110–122`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- If the controlled family lists only rate and gap comparisons, the
common numerical column threshold also uses only rates and gaps. -/
theorem primitive_common_rate_columns
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (family : CommonFar T T.threshold)
    {s : ℕ} {core : Fin s → PacketCore Tag F n b}
    (Ev : ∀ e i, PacketEvaluation (core e) (T.test i))
    (Good : ∀ e i, PacketEvaluation (core e) (T.test i) → Prop)
    (cert : ∀ e, NumericalChartFrameColumnCertificate T (Ev e) (Good e)) :
    ∃ (Ev' : ∀ e i, PacketEvaluation (core e) (T.test i))
      (D : ∀ e, DifferentiatedPacketBounds T (Ev' e)) (H : RateThreshold m),
      CommonFar T H ∧
      (∀ e i, (Ev' e i).lift = (Ev e i).lift) ∧ (∀ e i, Good e i (Ev' e i)) ∧
      (∀ e, NumericalChartFrameCrossControl T (D e)) ∧
      (∀ e (src : PacketSourceIndex (D e).toUniformPacketBounds),
        src.term.mechanism.joinIndex = none) ∧
      (∀ e i u, H.Ready (T.test i).path u → (D e).threshold.Ready (T.test i).path u) ∧
      ∀ i a, (T.test i).geometry.commonStart < a →
        (∀ u ∈ Icc a (a + R.safeIntervalLength), H.Ready (T.test i).path u) →
        ∃ u ∈ Icc a (a + R.safeIntervalLength),
          ∀ e, SafeColumn (Ev' e i) (D e).threshold (D e).constant u := by
  obtain ⟨Ev',D,H,lifts,good,cross,cut,comparisons,_,bounds,safe⟩ :=
    exists_common_columns_of_numerical_certificates T Ev Good cert
  refine ⟨Ev',D,H,?_,lifts,good,cross,cut,bounds,safe⟩
  intro e he
  obtain ⟨d,hd,same⟩ := comparisons e he
  exact same.symm ▸ family d hd

/-- The selected frame estimate retains its rates and gaps through the
library's final retagging. Source: `03-separation.tex:149–172`. -/
theorem frame_estimate_common_rate_threshold
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {s : ℕ} {Y : Fin s → FrameAtom C}
    {seed : ∀ e i, PacketEvaluation (Y e).core (A.test i)}
    {Good : ∀ (R : PacketRequest m n k b) (t : PacketTest F n b R) (e : Fin s),
      PacketEvaluation (Y e).core t → Prop}
    (estimate : FrameEstimates A s Y seed Good) (rates : CommonFar A A.threshold) :
    CommonFar A estimate.commonThreshold := by
  intro e he
  obtain ⟨prior,hit,same⟩ := estimate.common_threshold_expressions e he
  exact same.symm ▸ rates prior hit

/-- The selected response serves the original forward targets once its
own window and its differentiated bounds are ready on rate and gap
comparisons. Source: `04-calculus.tex:46–77,110–122`. -/
theorem response_at_rate_gap_targets
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (response : FlagPacketResponse A seed)
    (window : CommonFar A response.threshold)
    (bounds : CommonFar A response.bounds.threshold) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets response far := by
  refine ⟨⟨response.threshold.comparisons ++ response.bounds.threshold.comparisons⟩,
    window.append bounds,?_⟩
  intro i z ready
  obtain ⟨windowReady,boundsReady⟩ :=
    (RateThreshold.ready_append response.threshold response.bounds.threshold).mp ready.2.2
  constructor
  · intro past sign j
    have root := (response.full_forward_ray i z.re past windowReady sign).1
    rw [(response.family.test i).geometry.common_start sign j]
    rw [(response.family.test i).geometry.common_start sign C.firstBand] at root
    simpa only [Complex.ofReal_re] using root
  · have same := response.same_inputs i
    exact RateThreshold.ready_congr same.2.1 same.2.2.2.2.1 boundsReady

/-- On a family whose comparison expressions are rates and gaps, the
selected response's usual source-loss event yields the numerical losses
on the same evaluation and bounds. Source: `04-calculus.tex:110–122,407–429`. -/
theorem response_source_losses_of_rate_gap_family
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (response : FlagPacketResponse A seed)
    (rates : CommonFar response.family response.family.threshold) :
    ResponseSourceLosses response := by
  intro ε positive
  obtain ⟨K,H,expressions,loss⟩ := response.bounds.sourceLossEvent ε positive
  have far : CommonFar response.family H := by
    intro e he
    obtain ⟨t,ht,eq⟩ := expressions e he
    exact eq.symm ▸ rates t ht
  have nonneg := (loss K H le_rfl (fun _ h => h)).1
  let joined : RateThreshold m := ⟨response.bounds.threshold.comparisons ++ H.comparisons⟩
  exact ⟨K,H,nonneg,far,
    (loss K joined le_rfl (fun _ he => List.mem_append_right _ he)).2
      (fun _ he => List.mem_append_left _ he)⟩

/-- On a rate and gap family the original response's own comparisons,
differentiated bounds, and source-loss event give full forward service.
Source: `04-calculus.tex:46–77,110–122`. -/
theorem response_serves_rate_gap_family_PrimitiveRateThreshold
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (response : FlagPacketResponse A seed) (rates : CommonFar A A.threshold) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets response far ∧
      ResponseSourceLosses response := by
  have inherited {H : RateThreshold m}
      (h : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
      CommonFar A H := by
    intro e he
    obtain ⟨t,ht,eq⟩ := h e he
    exact eq.symm ▸ rates t ht
  have family : CommonFar response.family response.family.threshold :=
    inherited response.family_threshold_expressions
  have bounds : CommonFar A response.bounds.threshold := by
    intro e he
    obtain ⟨t,ht,eq⟩ := response.bounds.threshold_expressions e he
    exact eq.symm ▸ family t ht
  obtain ⟨far,common,served⟩ :=
    response_at_rate_gap_targets response (inherited response.threshold_expressions) bounds
  exact ⟨far,common,served,response_source_losses_of_rate_gap_family response family⟩

section SelectedTrace

open Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)}
  {X : ChartDispersal A word array E} {Q : ChartFramePacket A word E' V}

/-- The full-forward estimate needed on the supplied datum of the exact
dispersal selected by the trace. Source: `04-calculus.tex:46–77,110–122`. -/
def SelectedTraceFullForward (trace : ChartFrameCohortPlanTrace X Q) : Prop :=
  let Y := trace.selectedDatum.choose
  let B := trace.selectedDatum.choose_spec.2.2.2.2.choose
  let D := ChartDispersal.suppliedFreePacketDataOf Y B
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (family : ControlledPacketTests F b (D.plan R).working ι)
    (covers : family.Covers (D.plan R).comparisons) (rooms : D.familyRooms R ι family)
    (seed : ∀ i, PacketFlagEvaluation Y.core (family.test i)),
    FamilyCapControl family.test →
    Nonempty (OrdinaryTaylorControl family (D.plan R).working.taylorOrder) →
    ∃ far : RateThreshold m, CommonFar family far ∧
      ResponseAtTargets (D.planned_response R ι family covers rooms seed) far ∧
      ResponseSourceLosses (D.planned_response R ι family covers rooms seed)

private theorem fullForward_of_identical_datum
    {Tag : Type} {C Z : PacketCore Tag F n b} {data : PacketData C} {data' : PacketData Z}
    (core : C = Z) (same : HEq data data') (hf : FullForwardData data') :
    FullForwardData data := by
  subst Z
  rwa [eq_of_heq same]

/-- Transport the estimate through the trace's core and datum identities.
Source: `04-calculus.tex:95–122,1107–1136`. -/
theorem fullForward_of_selected_trace (trace : ChartFrameCohortPlanTrace X Q)
    (forward : SelectedTraceFullForward trace) : FullForwardData Q.data := by
  let Y := trace.selectedDatum.choose
  let B := trace.selectedDatum.choose_spec.2.2.2.2.choose
  have identity := trace.selectedDatum.choose_spec.2.2.2.2.choose_spec
  have plan := (Y.suppliedFreePacketDataOf_chartMetadata B).1
  have full : FullForwardData (Y.suppliedFreePacketDataOf B) := by
    refine ⟨?_,forward⟩
    intro R e he
    change e ∈ ((Y.suppliedFreePacketDataOf B).plan R).comparisons at he
    simp only [plan,Y.plan_comparisons,List.not_mem_nil] at he
  exact fullForward_of_identical_datum identity.1 identity.2 full

end SelectedTrace

/-- The controlled-family interface admits a clock comparison on the
same tests. Its ordinary derivative estimate is read in the later window. -/
theorem controlled_family_with_clock
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type}
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ι) (d : ℝ) :
    ∃ B : ControlledPacketTests F b R ι, B.test = A.test ∧
      B.threshold.comparisons = (.sinceAnchor,d) :: A.threshold.comparisons := by
  let H : RateThreshold m := ⟨(.sinceAnchor,d) :: A.threshold.comparisons⟩
  have prior {e : RateExpression m × ℝ} (he : e ∈ A.threshold.comparisons) :
      e ∈ H.comparisons := List.mem_cons_of_mem _ he
  have insert {e : RateExpression m}
      (h : ∃ t ∈ A.threshold.comparisons, t.1 = e) : ∃ t ∈ H.comparisons, t.1 = e :=
    h.imp fun _ ht => ⟨prior ht.1,ht.2⟩
  let B : ControlledPacketTests F b R ι :=
    { A with
      threshold := H
      logarithm_comparisons := fun j => insert (A.logarithm_comparisons j)
      speed_comparisons := fun j => insert (A.speed_comparisons j)
      gap_comparisons := fun i j h => insert (A.gap_comparisons i j h)
      speed_gap_comparisons := fun i j h => insert (A.speed_gap_comparisons i j h)
      comparisons_diverge := fun i e he => by
        rcases List.mem_cons.mp he with rfl | earlier
        · apply tendsto_atTop.mpr
          intro L
          filter_upwards [eventually_ge_atTop (L + (A.test i).path.anchor)] with u late
          change L ≤ u - (A.test i).path.anchor
          linarith
        · exact A.comparisons_diverge i e earlier
      ordinary_room_growth := by
        obtain ⟨K,growth⟩ := A.ordinary_room_growth
        exact ⟨K,fun i sign j z hz start ready =>
          growth i sign j z hz start (fun _ he => ready _ (prior he))⟩ }
  exact ⟨B,rfl,rfl⟩

private theorem single_free_rate_equal (e : RateExpression 1) (clockFree : e.ClockFree)
    (q : ℕ) (u : ℝ) : e.eval (singleFreePath q) u = e.eval (singleFreePath 0) u := by
  induction e with
  | constant c => rfl
  | logarithm j => rfl
  | scale j => rfl
  | speed j => rfl
  | sinceAnchor => exact clockFree.elim
  | add a b ha hb => exact congrArg₂ (· + ·) (ha clockFree.1) (hb clockFree.2)
  | mul a b ha hb => exact congrArg₂ (· * ·) (ha clockFree.1) (hb clockFree.2)
  | inv a ha => exact congrArg Inv.inv (ha clockFree)
  | exp a ha => exact congrArg Real.exp (ha clockFree)
  | log a ha => exact congrArg Real.log (ha clockFree)

/-- A positive delay after the individual anchor cannot be forced by any
fixed list of diverging clock-free comparisons. All paths in the example
have identical reference logarithms and rates. -/
theorem single_free_clock_not_implied (d : ℝ) (positive : 0 < d) :
    ¬ ∃ H : RateThreshold 1, H.ClockFree ∧
      (∀ e ∈ H.comparisons, Tendsto (e.1.eval (singleFreePath 0)) atTop atTop) ∧
      ∀ q u, (singleFreePath q).anchor ≤ u → H.Ready (singleFreePath q) u →
        (⟨[(.sinceAnchor,d)]⟩ : RateThreshold 1).Ready (singleFreePath q) u := by
  rintro ⟨H,clockFree,diverges,claim⟩
  have far : ∀ᶠ u in atTop, H.Ready (singleFreePath 0) u :=
    (eventually_all_finite H.comparisons.finite_toSet).mpr
      (fun e he => (diverges e he).eventually_ge_atTop e.2)
  have anchors : Tendsto (fun q : ℕ => (singleFreePath q).anchor) atTop atTop :=
    tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
  obtain ⟨q,hq⟩ := (anchors.eventually far).exists
  have ready : H.Ready (singleFreePath q) (singleFreePath q).anchor := by
    intro e he
    rw [single_free_rate_equal e.1 (clockFree e he)]
    exact hq e he
  have delay := claim q (singleFreePath q).anchor le_rfl ready (.sinceAnchor,d) (by simp)
  have : d ≤ 0 := by simpa only [RateExpression.eval,sub_self] using delay
  exact (not_le_of_gt positive) this

#print axioms primitive_common_rate_columns
#print axioms frame_estimate_common_rate_threshold
#print axioms response_at_rate_gap_targets
#print axioms response_source_losses_of_rate_gap_family
#print axioms response_serves_rate_gap_family_PrimitiveRateThreshold
#print axioms fullForward_of_selected_trace
#print axioms controlled_family_with_clock
#print axioms single_free_clock_not_implied

end Hilbert16.CleanRoom
