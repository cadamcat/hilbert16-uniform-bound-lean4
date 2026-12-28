import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonContinuationFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.DifferentiatedBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SelectedFamilyFacts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.StateContinuation
/-! # Uniform continuation with canonical bounds and exact selected histories -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The uniform fitted continuation keeps the same side power at every
member. Source: 02-flags.tex:602 to 634; 03-separation.tex:91 to 112. -/
theorem fittedFamily_continue_sidePower (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 R)
    (R' : PacketRequest m n k b) (hr : LaterRequestExtension R R')
    (hval : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (initialChartFittedPlan C E hm hV hVsub R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧
      (initialChartFittedPlan C E hm hV hVsub R').working.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2
          (initialChartFittedPlan C E hm hV hVsub R').working,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ ChartFamilyStarts E S'.family.test ∧
        (∀ q, (S'.family.test q).geometry.sidePower = (S.family.test q).geometry.sidePower) := by
  classical
  let W := (initialChartFittedPlan C E hm hV hVsub R').working
  have hmem := fittedFamily_members C hm E hV hVsub S
  have hvalW : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ W.ordinary.larger := by
    rw [show W.ordinary = R'.ordinary from hkeep]
    exact hval
  obtain ⟨ms, hms0, hmsb, Tall, hTT, hpath, hvalue, hanchor, hstart, hrooms, hlog,
    hcontext, heps, hretained, hrate, hcontrols, hphase, hstartsAll, hpower⟩ :=
    commonContinuationFamily_exists_sidePower hm S (fun q j => (hmem q).1.2.1 j)
      (fun q => (hmem q).2) W (fittedPlan_later C hm E hV hVsub hr) hvalW hstarts
  have hsAll : ∀ x, SuppliedTest E (Tall.test x)
      (fun _ j => flagBandLift (Tall.test x).path j) :=
    fun x => ⟨rfl, heps x, hcontext x⟩
  let seed : ∀ x, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (Tall.test x) :=
    fun x => selectedFlagEvaluation (Tall.test x)
    (initialChartFittedPlan_chart C E hm hV hVsub R') (hsAll x) (hlog x)
  let EvAll := fun x => canonicalEvaluation (Tall.test x)
    (initialChartFittedPlan_chart C E hm hV hVsub R') (seed x)
  let BAll := fittedDifferentiatedBounds C hm E hV hVsub R' Tall seed
  refine ⟨ms, hms0, hmsb, fun shift hshift => ?_⟩
  let index : ℕ → {shift : ℝ // ms ≤ shift} × ℕ := fun q => (⟨shift, hshift⟩, q)
  let Tf := Tall.reindex index
  let Ev := fun q => EvAll (index q)
  let B : DifferentiatedPacketBounds Tf Ev := BAll.onSubfamily index
  have hp : ∀ q, (Tf.test q).path = (S.family.test q).path := fun q => hpath (index q)
  have ha : ∀ q, (Tf.test q).workingAnchor = (S.family.test q).workingAnchor + shift :=
    fun q => hanchor (index q)
  have hTTf : Tf.threshold.comparisons = S.family.threshold.comparisons ++
      [(RateExpression.sinceAnchor, (0 : ℝ))] := hTT
  have hsup : ∀ q, SuppliedTest E (Tf.test q) (Ev q).lift := fun q => hsAll (index q)
  let s := fun q => chartMemberState Tf Ev B q
  have good : ∀ q, FittedSelectedState C hm E hV hVsub (s q) :=
    fun q => ⟨hsup q, hrooms (index q), R', rfl⟩
  let hist : ℕ → (fittedAvailability C hm E hV hVsub).History := fun q => ⟨s q, good q⟩
  have hfwd : Tf.UniformClockFreeThresholds := by
    intro H' hH' hH'e backstep hbs
    have hex : ∀ e ∈ H'.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
      intro e he
      obtain ⟨t, ht, hte⟩ := hH'e e he
      rw [hTTf] at ht
      rcases List.mem_append.1 ht with ht | ht
      · exact ⟨t, ht, hte⟩
      · have ht' := List.mem_singleton.1 ht
        subst t
        have h := hH' e he
        rw [hte] at h
        simp [RateExpression.ClockFree] at h
    obtain ⟨N₀, hN₀⟩ := S.forward H' hH' hex (backstep - shift) (by linarith)
    refine ⟨N₀, fun q hq u hu => ?_⟩
    rw [hp q]
    exact hN₀ q hq u (by rw [ha q] at hu; linarith)
  have hclock : ∀ e ∈ Tf.threshold.comparisons,
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor := by
    intro e he
    rw [hTTf] at he
    rcases List.mem_append.1 he with h | h
    · exact S.clock_split e h
    · exact Or.inr (congrArg Prod.fst (List.mem_singleton.1 h))
  have hanch : Tendsto (fun q => (Tf.test q).workingAnchor) atTop atTop := by
    have hh : (fun q => (Tf.test q).workingAnchor) =
        fun q => (S.family.test q).workingAnchor + shift := funext ha
    rw [hh]
    exact tendsto_atTop_add_const_right atTop shift S.anchors_far
  let S' : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 W :=
    { family := Tf
      evaluation := Ev
      bounds := B
      history := hist
      request := fun _ => rfl
      tests := fun _ => HEq.rfl
      lifts := fun _ => rfl
      forward := hfwd
      clock_split := hclock
      controls := (hcontrols ⟨shift, hshift⟩).some
      anchors_far := hanch
      rate := fun q => hrate (index q) }
  have hlift : ∀ q, (S'.evaluation q).lift = (S.evaluation q).lift := by
    intro q
    change (fun _ j => flagBandLift (Tf.test q).path j) = _
    rw [hp q, (hmem q).1.1]
  refine ⟨S', fun q => ⟨B.onSubfamily (fun _ : Unit => q), rfl⟩, ?_, ?_, ?_, ?_,
    hphase ⟨shift, hshift⟩, ?_, fun q => hpower (index q)⟩
  · refine Filter.Eventually.of_forall fun q => ?_
    change (Tf.test q).workingAnchor - W.backstep - 2 ≤ (Tf.test q).geometry.commonStart
    rw [ha q]
    exact (sub_le_self _ zero_le_two).trans (le_of_eq (hstart (index q)).symm)
  · intro q
    refine ⟨?_, ha q, hlift q, fun sign j hj => hretained (index q) sign j hj⟩
    change SamePacketPath (S.family.test q) (Tf.test q)
    unfold SamePacketPath
    rw [hp q]
    exact ⟨rfl, rfl, rfl, rfl, rfl, (hvalue (index q)).symm⟩
  · intro e he
    exact ⟨e, by rw [hTTf]; exact List.mem_append_left _ he, rfl⟩
  · refine ⟨(RateExpression.sinceAnchor, (0 : ℝ)), ?_, rfl⟩
    change _ ∈ Tf.threshold.comparisons
    rw [hTTf]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  · exact hstartsAll.reindex index

/-- A family with common later-order starts continues on its exact old paths
and ordinary functions at every sufficiently large common shift.
Source: 03-separation.tex:1211 to 1299. -/
theorem fittedFamily_continue (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 R)
    (R' : PacketRequest m n k b) (hr : LaterRequestExtension R R')
    (hval : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (initialChartFittedPlan C E hm hV hVsub R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧
      (initialChartFittedPlan C E hm hV hVsub R').working.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2
          (initialChartFittedPlan C E hm hV hVsub R').working,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ ChartFamilyStarts E S'.family.test := by
  obtain ⟨ms, nonnegative, backstep, family⟩ :=
    fittedFamily_continue_sidePower C hm E hV hVsub S R' hr hval hkeep hstarts
  refine ⟨ms, nonnegative, backstep, fun shift sufficient => ?_⟩
  obtain ⟨T, exactHistory, floor, next, kept, clock, phase, starts, _⟩ := family shift sufficient
  exact ⟨T, exactHistory, floor, next, kept, clock, phase, starts⟩

/-- Continue the same selected histories with angular domains contained in
the corresponding old ones.
Source: `03-separation.tex:91–112,413–433`; `04-calculus.tex:46–77`. -/
theorem fittedFamily_continueWithDomains (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 R)
    (R' : PacketRequest m n k b) (hr : LaterRequestExtension R R')
    (hval : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (initialChartFittedPlan C E hm hV hVsub R').working.ordinary = R'.ordinary)
    (hstarts : ChartFamilyStarts E S.family.test) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧
      (initialChartFittedPlan C E hm hV hVsub R').working.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2
          (initialChartFittedPlan C E hm hV hVsub R').working,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ ChartFamilyStarts E S'.family.test ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain) := by
  classical
  let W := (initialChartFittedPlan C E hm hV hVsub R').working
  have hmem := fittedFamily_members C hm E hV hVsub S
  have hvalW : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ W.ordinary.larger := by
    rw [show W.ordinary = R'.ordinary from hkeep]
    exact hval
  obtain ⟨ms, hms0, hmsb, Tall, hTT, hpath, hvalue, hanchor, hstart, hrooms, hlog,
    hcontext, heps, hretained, hrate, hcontrols, hphase, hstartsAll, hdomains⟩ :=
    commonContinuationFamily_withDomains hm S (fun q j => (hmem q).1.2.1 j)
      (fun q => (hmem q).2) W (fittedPlan_later C hm E hV hVsub hr) hvalW hstarts
  have hsAll : ∀ x, SuppliedTest E (Tall.test x)
      (fun _ j => flagBandLift (Tall.test x).path j) :=
    fun x => ⟨rfl, heps x, hcontext x⟩
  let seed : ∀ x, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (Tall.test x) :=
    fun x => selectedFlagEvaluation (Tall.test x)
    (initialChartFittedPlan_chart C E hm hV hVsub R') (hsAll x) (hlog x)
  let EvAll := fun x => canonicalEvaluation (Tall.test x)
    (initialChartFittedPlan_chart C E hm hV hVsub R') (seed x)
  let BAll := fittedDifferentiatedBounds C hm E hV hVsub R' Tall seed
  refine ⟨ms, hms0, hmsb, fun shift hshift => ?_⟩
  let index : ℕ → {shift : ℝ // ms ≤ shift} × ℕ := fun q => (⟨shift, hshift⟩, q)
  let Tf := Tall.reindex index
  let Ev := fun q => EvAll (index q)
  let B : DifferentiatedPacketBounds Tf Ev := BAll.onSubfamily index
  have hp : ∀ q, (Tf.test q).path = (S.family.test q).path := fun q => hpath (index q)
  have ha : ∀ q, (Tf.test q).workingAnchor = (S.family.test q).workingAnchor + shift :=
    fun q => hanchor (index q)
  have hTTf : Tf.threshold.comparisons = S.family.threshold.comparisons ++
      [(RateExpression.sinceAnchor, (0 : ℝ))] := hTT
  have hsup : ∀ q, SuppliedTest E (Tf.test q) (Ev q).lift := fun q => hsAll (index q)
  let s := fun q => chartMemberState Tf Ev B q
  have good : ∀ q, FittedSelectedState C hm E hV hVsub (s q) :=
    fun q => ⟨hsup q, hrooms (index q), R', rfl⟩
  let hist : ℕ → (fittedAvailability C hm E hV hVsub).History := fun q => ⟨s q, good q⟩
  have hfwd : Tf.UniformClockFreeThresholds := by
    intro H' hH' hH'e backstep hbs
    have hex : ∀ e ∈ H'.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
      intro e he
      obtain ⟨t, ht, hte⟩ := hH'e e he
      rw [hTTf] at ht
      rcases List.mem_append.1 ht with ht | ht
      · exact ⟨t, ht, hte⟩
      · have ht' := List.mem_singleton.1 ht
        subst t
        have h := hH' e he
        rw [hte] at h
        simp [RateExpression.ClockFree] at h
    obtain ⟨N₀, hN₀⟩ := S.forward H' hH' hex (backstep - shift) (by linarith)
    refine ⟨N₀, fun q hq u hu => ?_⟩
    rw [hp q]
    exact hN₀ q hq u (by rw [ha q] at hu; linarith)
  have hclock : ∀ e ∈ Tf.threshold.comparisons,
      e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor := by
    intro e he
    rw [hTTf] at he
    rcases List.mem_append.1 he with h | h
    · exact S.clock_split e h
    · exact Or.inr (congrArg Prod.fst (List.mem_singleton.1 h))
  have hanch : Tendsto (fun q => (Tf.test q).workingAnchor) atTop atTop := by
    have hh : (fun q => (Tf.test q).workingAnchor) =
        fun q => (S.family.test q).workingAnchor + shift := funext ha
    rw [hh]
    exact tendsto_atTop_add_const_right atTop shift S.anchors_far
  let S' : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 W :=
    { family := Tf
      evaluation := Ev
      bounds := B
      history := hist
      request := fun _ => rfl
      tests := fun _ => HEq.rfl
      lifts := fun _ => rfl
      forward := hfwd
      clock_split := hclock
      controls := (hcontrols ⟨shift, hshift⟩).some
      anchors_far := hanch
      rate := fun q => hrate (index q) }
  have hlift : ∀ q, (S'.evaluation q).lift = (S.evaluation q).lift := by
    intro q
    change (fun _ j => flagBandLift (Tf.test q).path j) = _
    rw [hp q, (hmem q).1.1]
  refine ⟨S', fun q => ⟨B.onSubfamily (fun _ : Unit => q), rfl⟩, ?_, ?_, ?_, ?_,
    hphase ⟨shift, hshift⟩, ?_, fun i sign j => hdomains (index i) sign j⟩
  · refine Filter.Eventually.of_forall fun q => ?_
    change (Tf.test q).workingAnchor - W.backstep - 2 ≤ (Tf.test q).geometry.commonStart
    rw [ha q]
    exact (sub_le_self _ zero_le_two).trans (le_of_eq (hstart (index q)).symm)
  · intro q
    refine ⟨?_, ha q, hlift q, fun sign j hj => hretained (index q) sign j hj⟩
    change SamePacketPath (S.family.test q) (Tf.test q)
    unfold SamePacketPath
    rw [hp q]
    exact ⟨rfl, rfl, rfl, rfl, rfl, (hvalue (index q)).symm⟩
  · intro e he
    exact ⟨e, by rw [hTTf]; exact List.mem_append_left _ he, rfl⟩
  · refine ⟨(RateExpression.sinceAnchor, (0 : ℝ)), ?_, rfl⟩
    change _ ∈ Tf.threshold.comparisons
    rw [hTTf]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  · exact hstartsAll.reindex index

end Hilbert16.TerminalAtlas.InitialChartData
