import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMemberPrecision
import Hilbert16.CleanRoom.Calculus.AngularPreciseMember
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.InitialChartListLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.DifferentiatedBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
/-! # The initial precise list on its literal chart

The constant chart starts the derivative list with the unit source and
join rates of its actual fitted replies.
Source: 03-separation.tex:91–112,1146–1162,1211–1254;
04-calculus.tex:34–77,95–158,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData Hilbert16.OneRateLayers
open private noSource everyColumn from Hilbert16.CleanRoom.Calculus.InitialChartListLaw

section ConstantAnswers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)

local notation "Core" => initialChartCore C hm E V hV hVsub
local notation "Plan" => initialChartFittedPlan C E hm hV hVsub

variable {C hm E hV hVsub}

/-- The bounds of the constant scalar at one fitted working request.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,90–158`. -/
private theorem Fitted.bounds_exist_withPrecision {U : PacketRequest m n k b} (fit : Fitted C hm E hV hVsub U) {ι : Type}
    (A : ControlledPacketTests F b U ι) (seed : ∀ i, PacketFlagEvaluation Core (A.test i)) :
    ∃ (e : ∀ i, PacketEvaluation Core (A.test i)) (B : DifferentiatedPacketBounds A e),
      B.sourcePrecision = 1 ∧ B.joinPrecision = 1 ∧
      (∀ i, (e i).lift = (seed i).lift) ∧ (PacketSourceIndex B.toUniformPacketBounds → False) ∧
      (∀ t ht, (B.transition t ht).truncation = fit.cuts.truncation t ht) ∧
      (∀ l sign j t ht matchAt, (B.background_transition l sign j t ht matchAt).truncation =
        fit.cuts.backgroundTruncation l sign j t ht matchAt) ∧
      (∀ Q, Q.Refines U → PacketLabelGrowth A e Q (requestGrowthBound E Q)) ∧ CommonFar A B.threshold ∧
      (∀ i u, SafeColumn (e i) B.threshold B.constant u) ∧ CutoffFactorControl A B B.threshold := by
  have general : ∀ (R : PacketRequest m n k b) (U : PacketRequest m n k b) (eq : (Plan R).working = U)
      (A : ControlledPacketTests F b U ι) (seed : ∀ i, PacketFlagEvaluation Core (A.test i)),
      ∃ (e : ∀ i, PacketEvaluation Core (A.test i)) (B : DifferentiatedPacketBounds A e),
        B.sourcePrecision = 1 ∧ B.joinPrecision = 1 ∧
      (∀ i, (e i).lift = (seed i).lift) ∧ (PacketSourceIndex B.toUniformPacketBounds → False) ∧
        (∀ t ht, (B.transition t ht).truncation = (eq ▸ WorkingCuts.ofPlan (Plan R) : WorkingCuts Core U).truncation t ht) ∧
        (∀ l sign j t ht matchAt, (B.background_transition l sign j t ht matchAt).truncation =
          (eq ▸ WorkingCuts.ofPlan (Plan R) : WorkingCuts Core U).backgroundTruncation l sign j t ht matchAt) ∧
        (∀ Q, Q.Refines U → PacketLabelGrowth A e Q (requestGrowthBound E Q)) ∧ CommonFar A B.threshold ∧
        (∀ i u, SafeColumn (e i) B.threshold B.constant u) ∧ CutoffFactorControl A B B.threshold := by
    rintro R _ rfl A seed
    exact ⟨_, fittedDifferentiatedBounds C hm E hV hVsub R A seed, rfl, rfl, fun _ => rfl, noSource C hm E hV hVsub R A seed,
      fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun Q small => fittedRequestGrowth C hm E hV hVsub R A _ Q small
        (PacketFamilyCoverage.of_bounds (fittedDifferentiatedBounds C hm E hV hVsub R A seed).toUniformPacketBounds),
      fun e he => Or.inl ((logarithmic_scale_large A).choose_spec.2.1 e he), everyColumn C hm E hV hVsub R A seed,
      fitted_cutoffControl R A seed⟩
  exact general _ U fit.choose_spec A seed

/-- The joint reply of repeated constant scalars, each at its own fitted demands.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429`. -/
private theorem constant_reply_withPrecision {u : ℕ} (W : ListRequest m n k u b) (fit : ∀ e, Fitted C hm E hV hVsub (W.member e)) {ι : Type}
    {Good : (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))}
    (A : ControlledPacketTests F b W.controls ι) (seed : ∀ e i, PacketFlagEvaluation Core ((A.withItems (W.items e)).test i))
    (width : ℝ) :
    ∃ J : OwnEstimates W A (fun _ => FrameAtom.context Core),
      (∀ e, 1 ≤ (J.bounds e).sourcePrecision ∧ 1 ≤ (J.bounds e).joinPrecision) ∧
      ListReplyWithinAt W A (fun _ => FrameAtom.context Core) (fun e => (fit e).cuts) seed
        (fun _ => requestGrowthBound E) Good width J := by
  choose e B sourcePrec joinPrec lift noSource cuts background grows far safe control using
    fun x => (fit x).bounds_exist_withPrecision (A.withItems (W.items x)) (seed x)
  let cut : RateThreshold m := ⟨(List.finRange u).flatMap fun x => (B x).threshold.comparisons⟩
  have ready (x : Fin u) {P : FreePath F} {t : ℝ} (h : cut.Ready P t) : (B x).threshold.Ready P t :=
    fun d hd => h d (List.mem_flatMap.mpr ⟨x, List.mem_finRange x, hd⟩)
  have source {d} (hd : d ∈ cut.comparisons) : ∃ x, d ∈ (B x).threshold.comparisons := by
    obtain ⟨x, _, h⟩ := List.mem_flatMap.mp hd
    exact ⟨x, h⟩
  refine ⟨{
    evaluation := e
    bounds := B
    threshold := cut
    threshold_expressions := fun d hd => by
      obtain ⟨x, h⟩ := source hd
      exact (B x).threshold_expressions d h
    bounds_ready := fun x _ _ h => ready x h
    bounds_rates := far
    joinWeight := 0
    joinWeight_nonnegative := le_rfl
    join_room := fun x src _ _ => (noSource x src).elim
    own_losses := fun x ε _ => ⟨0, ⟨[]⟩, le_rfl, fun _ h => (List.not_mem_nil h).elim, by
      constructor <;> exact fun src => (noSource x src).elim⟩
    cross_losses := fun ε _ => ⟨0, ⟨[]⟩, le_rfl, fun _ h => (List.not_mem_nil h).elim,
      fun _ y src => (noSource y src).elim⟩
    cutoff_sources := fun x src => (noSource x src).elim
    cutoff_control := fun x => (control x).mono fun _ _ h => ready x h
    safe_columns := fun i a _ _ => ⟨a, ⟨le_rfl, le_add_of_nonneg_right W.controls.safeIntervalLength_positive.le⟩,
      fun x => safe x i a⟩ }, fun x => ⟨(sourcePrec x).ge, (joinPrec x).ge⟩, lift, fun _ _ c => c.elim, cuts, background, grows, cut,
    fun d hd => ?_, fun i z target => target.2.2, fun x i u _ _ _ => safe x i u⟩
  obtain ⟨x, h⟩ := source hd
  exact far x d h

/-- The selected constant answer has unit source and join precision
at each positive choice of angles. -/
theorem constantAnswers_preciseAt (Z : ServedChart Core) (v : ℕ)
    (answer : (constantAnswers Z v).Answer) (angles : Fin m → ℝ) :
    (constantAnswers Z v).PreciseAt answer angles (fun _ => 1) (fun _ => 1) := by
  intro u index on ι A angular carried fixed seed lifts δ hδ
  obtain ⟨J, rate, reply⟩ :=
    constant_reply_withPrecision (Good := fun _ => ((constantAnswers Z v).good answer).sets δ) (answer.select index)
    (fun e => (on (index e) (mem_range_self e)).1) A seed (answer.select index).controls.safeIntervalLength
  exact ⟨J, rate, reply⟩

/-- Every selected fitted constant answer pays the unit source precision
and columns at the specified width on the same joint estimates. -/
theorem constantAnswers_shortReply_withPrecision (Z : ServedChart Core) (v : ℕ)
    (answer : (constantAnswers Z v).Answer) {u : ℕ} (index : Fin (u + 1) → Fin v)
    (on : (constantAnswers Z v).On answer (range index)) {ι : Type}
    (A : ControlledPacketTests F b ((constantAnswers Z v).working answer).controls ι)
    (seed : ∀ e i, PacketFlagEvaluation Core ((A.withItems (((constantAnswers Z v).working answer).items (index e))).test i))
    (δ width : ℝ) :
    let S := constantAnswers Z v
    let W := (S.working answer).select index
    ∃ J : OwnEstimates W A (fun _ => FrameAtom.context Core),
      (∀ e, 1 ≤ (J.bounds e).sourcePrecision) ∧
      ListReplyWithinAt W A (fun _ => FrameAtom.context Core)
        (fun e => S.cuts answer (index e) (S.on_subset answer _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
        seed (fun _ => requestGrowthBound E) (fun _ => (S.good answer).sets δ) width J := by
  obtain ⟨J, rate, reply⟩ := constant_reply_withPrecision (Good := fun _ => ((constantAnswers Z v).good answer).sets δ)
    (answer.select index) (fun e => (on (index e) (mem_range_self e)).1) A seed width
  exact ⟨J, fun e => (rate e).1, reply⟩

end ConstantAnswers

variable {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {U : Set (Space k)} {hU : IsOpen U} {hUsub : U ⊆ C.freeDomain}
  {Z : ServedChart (initialChartCore C hm E U hU hUsub)}

/-- The exact constant answer of the fitted chart is a native precise root. -/
def initialChart_preciseNativeMember (e : Fin v) :
    PreciseNativeMember Z (initialChartCore C hm E U hU hUsub) where
  size := v
  atoms _ := FrameAtom.context _
  selected := e
  core := rfl
  growth _ := requestGrowthBound E
  shapes _ _ _ same := requestGrowthBound_sameShape E same
  answers := constantAnswers Z v
  precision answer angles _ :=
    ⟨fun _ => 1, fun _ => 1, fun _ => ⟨one_pos, one_pos⟩, constantAnswers_preciseAt Z v answer angles⟩

#print axioms initialChart_preciseNativeMember
#print axioms constantAnswers_shortReply_withPrecision

end Hilbert16.CleanRoom.JointGrowth
