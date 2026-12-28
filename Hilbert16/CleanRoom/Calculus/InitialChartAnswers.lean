import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Set.Finite.List
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffControlGrowth
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.InitialChartListLaw
import Hilbert16.CleanRoom.Calculus.PlannedRequests
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.BackgroundJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.DifferentiatedBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanFits
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Planning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
/-! # The constant scalar of the initial chart has the law of a finite list

The constant scalar of any chart answers every list of its repetitions at the fitted plans of the demands of each
member. Its bounds have no sources, every column is safe, and a later room which lies in a fitted room is kept. The
initial chart serves every finite request in one neighbourhood of the ordinary point, and it is read at the marks of the
free paths. So the law of a finite list, with its room service, is satisfied at the initial chart.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,663–694,1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData Hilbert16.OneRateLayers
open private noSource everyColumn from Hilbert16.CleanRoom.Calculus.InitialChartListLaw
open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)

/-- The truncations of a finite plan. -/
def WorkingCuts.ofPlan {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (P : PlannedPacketRequest K R) : WorkingCuts K P.working where
  truncation := P.truncation
  truncation_terms := P.truncation_terms
  child_use := P.child_use
  backgroundTruncation := P.backgroundTruncation
  backgroundTruncation_terms := P.backgroundTruncation_terms
  background_child_use := P.background_child_use

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)

local notation "Core" => initialChartCore C hm E V hV hVsub
local notation "Plan" => initialChartFittedPlan C E hm hV hVsub

/-- A working request of the fitted plans. -/
def Fitted (U : PacketRequest m n k b) : Prop := ∃ R, (Plan R).working = U

variable {C hm E hV hVsub}

/-- The truncations of a fitted working request. -/
def Fitted.cuts {U : PacketRequest m n k b} (fit : Fitted C hm E hV hVsub U) : WorkingCuts Core U :=
  fit.choose_spec ▸ WorkingCuts.ofPlan (Plan fit.choose)

/-- The truncations of a fitted working request keep the children of the canonical ones. -/
theorem Fitted.cuts_canonical {U : PacketRequest m n k b} (fit : Fitted C hm E hV hVsub U) (t : TransitionRequest m)
    (ht : t ∈ U.transitions) : (fit.cuts.truncation t ht).terms =
      (sourcePrefixTruncation (Core).tree t.sign t.band t.prefixValues t.budget).terms := by
  have key : ∀ (R : PacketRequest m n k b) (h : (Plan R).working = U),
      ((h ▸ WorkingCuts.ofPlan (Plan R) : WorkingCuts Core U).truncation t ht).terms =
        (sourcePrefixTruncation (Core).tree t.sign t.band t.prefixValues t.budget).terms := by
    intro R h
    subst h
    rfl
  exact key fit.choose fit.choose_spec

/-- The constant scalar of a fitted plan has the cutoff control past the threshold of its bounds: its raws have norm at
most one and its backgrounds are the chart backgrounds over a compact room.
Source: `03-separation.tex:149–158,174–191`; `04-calculus.tex:95–109,407–415`. -/
theorem fitted_cutoffControl (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (Plan R).working ι) (seed : ∀ i, PacketFlagEvaluation Core (A.test i)) :
    CutoffFactorControl A (fittedDifferentiatedBounds C hm E hV hVsub R A seed)
      (fittedDifferentiatedBounds C hm E hV hVsub R A seed).threshold := by
  classical
  have finite := List.finite_length_le (ComplexDerivativeSlot (n + k)) ((Plan R).working.derivatives.sup List.length)
  obtain ⟨M, -, hM⟩ := exists_compact_background_jet_bound E (Plan R).working.ordinary.larger_compact_closure
    (initialChartFittedPlan_closure_chart C E hm hV hVsub R) finite.toFinset
  refine ScaleLoss.cutoffFactorControl_of_growth A _ (M := 1) (B₀ := M) ?_ ?_
  · intro i sign α _ _ _ _ z _ _ w _
    exact canonicalEvaluation_raw_bound (A.test i) (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i) sign α w z
  · intro i sign j l z below _ w hw
    rw [canonicalEvaluation_background]
    apply hM l w (finite.mem_toFinset.mpr hw)
    have hord : complexOrdinaryPart ((A.test i).input z) = (A.test i).ordinary.value z := by
      ext q
      simp [complexOrdinaryPart, PacketTest.input]
    rw [hord]
    exact subset_closure ((A.test i).room_ordinary_range below.1).2

/-- The bounds of the constant scalar at one fitted working request.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,90–158`. -/
theorem Fitted.bounds_exist {U : PacketRequest m n k b} (fit : Fitted C hm E hV hVsub U) {ι : Type}
    (A : ControlledPacketTests F b U ι) (seed : ∀ i, PacketFlagEvaluation Core (A.test i)) :
    ∃ (e : ∀ i, PacketEvaluation Core (A.test i)) (B : DifferentiatedPacketBounds A e),
      (∀ i, (e i).lift = (seed i).lift) ∧ (PacketSourceIndex B.toUniformPacketBounds → False) ∧
      (∀ t ht, (B.transition t ht).truncation = fit.cuts.truncation t ht) ∧
      (∀ l sign j t ht matchAt, (B.background_transition l sign j t ht matchAt).truncation =
        fit.cuts.backgroundTruncation l sign j t ht matchAt) ∧
      (∀ Q, Q.Refines U → PacketLabelGrowth A e Q (requestGrowthBound E Q)) ∧ CommonFar A B.threshold ∧
      (∀ i u, SafeColumn (e i) B.threshold B.constant u) ∧ CutoffFactorControl A B B.threshold := by
  have general : ∀ (R : PacketRequest m n k b) (U : PacketRequest m n k b) (eq : (Plan R).working = U)
      (A : ControlledPacketTests F b U ι) (seed : ∀ i, PacketFlagEvaluation Core (A.test i)),
      ∃ (e : ∀ i, PacketEvaluation Core (A.test i)) (B : DifferentiatedPacketBounds A e),
        (∀ i, (e i).lift = (seed i).lift) ∧ (PacketSourceIndex B.toUniformPacketBounds → False) ∧
        (∀ t ht, (B.transition t ht).truncation = (eq ▸ WorkingCuts.ofPlan (Plan R) : WorkingCuts Core U).truncation t ht) ∧
        (∀ l sign j t ht matchAt, (B.background_transition l sign j t ht matchAt).truncation =
          (eq ▸ WorkingCuts.ofPlan (Plan R) : WorkingCuts Core U).backgroundTruncation l sign j t ht matchAt) ∧
        (∀ Q, Q.Refines U → PacketLabelGrowth A e Q (requestGrowthBound E Q)) ∧ CommonFar A B.threshold ∧
        (∀ i u, SafeColumn (e i) B.threshold B.constant u) ∧ CutoffFactorControl A B B.threshold := by
    rintro R _ rfl A seed
    exact ⟨_, fittedDifferentiatedBounds C hm E hV hVsub R A seed, fun _ => rfl, noSource C hm E hV hVsub R A seed,
      fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun Q small => fittedRequestGrowth C hm E hV hVsub R A _ Q small
        (PacketFamilyCoverage.of_bounds (fittedDifferentiatedBounds C hm E hV hVsub R A seed).toUniformPacketBounds),
      fun e he => Or.inl ((logarithmic_scale_large A).choose_spec.2.1 e he), everyColumn C hm E hV hVsub R A seed,
      fitted_cutoffControl R A seed⟩
  exact general _ U fit.choose_spec A seed

/-- A fitted plan has the numerical controls of its request. -/
theorem fitted_withItems (R : PacketRequest m n k b) (kept : (Plan R).working.ordinary = R.ordinary) :
    R.withItems (Plan R).working = (Plan R).working := by
  have same : R.withItems (Plan R).working = { (Plan R).working with ordinary := R.ordinary } := rfl
  rw [same, ← kept]

/-- Every ordinary room fits the demands of a fitted plan: the coefficients of the constant scalar are entire.
Source: `03-separation.tex:91–98,1146–1162`; `04-calculus.tex:46–57`. -/
theorem fits_constant (O U : PacketRequest m n k b) (none : U.ordinaryDomainRequirements = []) :
    OrdinaryRoomFits Core O U := by
  refine ⟨fun _ _ _ _ => subset_univ _, fun A h _ => ?_, fun A new => ?_⟩
  · rw [none] at h
    exact (List.not_mem_nil h).elim
  · rcases new with ⟨t, _, _, h⟩ | ⟨x, _, _, h⟩ | ⟨u, _, _, h⟩
    · change A ∈ ([] : List (Set (ComplexSpace n))) at h
      exact (List.not_mem_nil h).elim
    · change A ∈ ([] : List (Set (ComplexSpace n))) at h
      exact (List.not_mem_nil h).elim
    · change A ∈ ([] : List (Set (ComplexSpace n))) at h
      exact (List.not_mem_nil h).elim

/-- The joint reply of repeated constant scalars, each at its own fitted demands.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429`. -/
theorem constant_reply {u : ℕ} (W : ListRequest m n k u b) (fit : ∀ e, Fitted C hm E hV hVsub (W.member e)) {ι : Type}
    {Good : (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))}
    (A : ControlledPacketTests F b W.controls ι) (seed : ∀ e i, PacketFlagEvaluation Core ((A.withItems (W.items e)).test i)) :
    ListReply W A (fun _ : Fin u => FrameAtom.context Core) (fun e => (fit e).cuts) seed
      (fun _ => requestGrowthBound E) Good := by
  choose e B lift noSource cuts background grows far safe control using
    fun x => (fit x).bounds_exist (A.withItems (W.items x)) (seed x)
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
      fun x => safe x i a⟩ }, lift, fun _ _ c => c.elim, cuts, background, grows, cut,
    fun d hd => ?_, fun i z target => target.2.2, fun x i u _ _ _ => safe x i u⟩
  obtain ⟨x, h⟩ := source hd
  exact far x d h

/-- The fitted plan reads no angle, side weight or backstep of its request before the ceiling.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–43`. -/
theorem fittedPlan_before {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    (Plan R).working.SameBeforeCeiling (Plan R').working := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
  dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The later answer of the repetitions of the constant scalar keeps the numerical controls of the later request, its
orders included. Source: `03-separation.tex:91–112,1107–1115,1146–1162,1211–1254`; `04-calculus.tex:34–77`. -/
theorem constantLater {v : ℕ} (W : ListRequest m n k v b) (P : Set (Fin v)) (R : ListRequest m n k v b) (some : P.Nonempty)
    (on : ∀ e ∈ P, Fitted C hm E hV hVsub (W.member e) ∧ RoomInRequirements (W.member e))
    (extension : ∀ e ∈ P, LaterRequestExtension (W.member e) (R.member e)) :
    ∃ W' : ListRequest m n k v b, (∀ e ∈ P, Fitted C hm E hV hVsub (W'.member e) ∧ RoomInRequirements (W'.member e)) ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) (W'.member e) ∧ LaterRequestExtension (W.member e) (W'.member e)) ∧
      W'.controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits Core ((W.member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ W'.controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits Core ((W.member e).withRoom R.controls.ordinary) (W'.member e)) ∧
      W'.controls.jetOrder = R.controls.jetOrder ∧ W'.controls.taylorOrder = R.controls.taylorOrder := by
  classical
  obtain ⟨e₀, he₀⟩ := some
  obtain ⟨R₀, first⟩ := (on e₀ he₀).1
  have inside : R.controls.ordinary.larger ⊆ (Plan R₀).working.ordinary.larger := by
    rw [first]
    have h := laterRequestExtension_room_subset (extension e₀ he₀)
    exact h
  -- the later room is kept when it lies in the named requirements of the members; else a smaller room is taken
  let reqs : List (Set (ComplexSpace n)) :=
    (List.finRange v).flatMap (fun e => if e ∈ P then (R.member e).ordinaryDomainRequirements else [])
  let X : PacketRequest m n k b := { R.controls with ordinaryDomainRequirements := reqs }
  obtain ⟨small, smallS, smallL, inReq⟩ := exists_roomInRequirements X R.controls.ordinary
  let room : OrdinaryRoom n b := if RoomInRequirements X then R.controls.ordinary else small
  have roomS : room.smaller ⊆ R.controls.ordinary.smaller := by
    by_cases h : RoomInRequirements X
    · exact (congrArg OrdinaryRoom.smaller (show room = R.controls.ordinary from if_pos h)).subset
    · exact (congrArg OrdinaryRoom.smaller (show room = small from if_neg h)).subset.trans smallS
  have roomL : room.larger ⊆ R.controls.ordinary.larger := by
    by_cases h : RoomInRequirements X
    · exact (congrArg OrdinaryRoom.larger (show room = R.controls.ordinary from if_pos h)).subset
    · exact (congrArg OrdinaryRoom.larger (show room = small from if_neg h)).subset.trans smallL
  have roomReq (e : Fin v) (he : e ∈ P) (U : Set (ComplexSpace n)) (listed : U ∈ (R.member e).ordinaryDomainRequirements)
      (near : U ∈ nhds (complexify b)) : closure room.larger ⊆ U := by
    have inX : U ∈ X.ordinaryDomainRequirements :=
      List.mem_flatMap.mpr ⟨e, List.mem_finRange e, by rw [if_pos he]; exact listed⟩
    by_cases h : RoomInRequirements X
    · rw [show room = R.controls.ordinary from if_pos h]
      exact h U inX near
    · rw [show room = small from if_neg h]
      exact inReq U inX near
  let M (e : Fin v) : PacketRequest m n k b := (R.member e).withRoom room
  have kept (e : Fin v) : (Plan (M e)).working.ordinary = (M e).ordinary :=
    initialChartFittedPlan_keeps C E hm hV hVsub R₀ (M e) (roomL.trans inside)
  let W' : ListRequest m n k v b := ⟨R.controls.withRoom room, fun e => (Plan (M e)).working⟩
  have member (e : Fin v) : W'.member e = (Plan (M e)).working := fitted_withItems (M e) (kept e)
  have laterM (e : Fin v) (he : e ∈ P) : LaterRequestExtension (W.member e) (M e) :=
    laterRequestExtension_trans (extension e he) (later_withRoom (R.member e) roomS roomL)
  refine ⟨W', fun e he => ⟨⟨_, (member e).symm⟩, ?_⟩, fun e he => ?_, rfl, fun fits => ⟨?_, fun e he => ?_⟩, rfl, rfl⟩
  · rw [member e]
    intro U listed near
    rw [kept e]
    exact roomReq e he U listed near
  · change PaysFiniteRequest _ (W'.member e) ∧ LaterRequestExtension _ (W'.member e)
    rw [member e]
    exact ⟨⟨(later_withRoom (R.member e) roomS roomL).1.trans (Plan _).refines, (Plan _).buffer_requests,
      (Plan _).safe_interval, (Plan _).collar_window⟩, fittedPlan_later C hm E hV hVsub (laterM e he)⟩
  all_goals
    have hX : RoomInRequirements X := by
      intro U listed near
      obtain ⟨e, -, hU⟩ := List.mem_flatMap.mp listed
      by_cases he : e ∈ P
      · rw [if_pos he] at hU
        by_cases old : U ∈ (W.member e).ordinaryDomainRequirements
        · exact (closure_mono (laterRequestExtension_room_subset (extension e he))).trans ((on e he).2 U old near)
        · exact (fits e he).2.1 U hU old
      · rw [if_neg he] at hU
        exact (List.not_mem_nil hU).elim
    have hroom : room = R.controls.ordinary := if_pos hX
  · change R.controls.ordinary.larger ⊆ room.larger
    exact (congrArg OrdinaryRoom.larger hroom).symm.subset
  · change OrdinaryRoomFits _ _ (W'.member e)
    rw [member e]
    have same : M e = R.member e :=
      (congrArg (fun r : OrdinaryRoom n b => (R.member e).withRoom r) hroom).trans rfl
    rw [same]
    exact fittedPlan_fits C hm E hV hVsub _ _ (fits e he)

/-- The answers of the repetitions of the constant scalar over any served chart of its frame.
Source: `03-separation.tex:91–112,1107–1115,1146–1162,1211–1254`; `04-calculus.tex:34–77`. -/
def constantAnswers (Z : ServedChart Core) (v : ℕ) :
    ListAnswers Z (fun _ : Fin v => FrameAtom.context Core) fun _ => requestGrowthBound E where
  Answer := ListRequest m n k v b
  working := id
  On W P := ∀ e ∈ P, Fitted C hm E hV hVsub (W.member e) ∧ RoomInRequirements (W.member e)
  on_subset _ _ _ sub on e he := on e (sub he)
  cuts _ e on := (on e rfl).1.cuts
  cuts_canonical _ e on := (on e rfl).1.cuts_canonical
  ordinary W e on t inside := by
    obtain ⟨R, same⟩ := (on e rfl).1
    refine initialChartFittedPlan_ordinary C E hm hV hVsub R t ?_
    rw [same]
    exact inside
  fits W e on := by
    refine ⟨fits_constant (hVsub := hVsub) _ _ rfl, fun _ _ _ _ _ => ?_, (on e rfl).2⟩
    obtain ⟨R, same⟩ := (on e rfl).1
    change closure (W.member e).ordinary.larger ⊆ E.domain
    rw [← same]
    exact initialChartFittedPlan_closure_chart C E hm hV hVsub R
  initial R := by
    refine ⟨fun _ => 1, fun _ => one_pos, fun Rw alikeW => ?_⟩
    obtain ⟨small, smallS, smallL, inReq⟩ := exists_roomInRequirements R R.ordinary
    let R₁ := R.withRoom small
    let room := (Plan R₁).working.ordinary
    have within := (Plan R₁).refines
    have smaller : room.smaller ⊆ R.ordinary.smaller := within.2.2.2.2.2.2.2.2.2.2.2.1.trans smallS
    have larger : room.larger ⊆ R.ordinary.larger := within.2.2.2.2.2.2.2.2.2.2.2.2.1.trans smallL
    refine ⟨room.larger, room.larger_open, room.closure_inside (subset_closure room.contains_germ),
      max Rw.jetOrder Rw.taylorOrder, (Plan (Rw.withRoom room)).working,
        fun R' words _ => ?_⟩
    have alike : R.SameItems R' := alikeW.trans words.sameItems
    let Q := R'.withRoom room
    have kept : (Plan Q).working.ordinary = room := initialChartFittedPlan_keeps C E hm hV hVsub R₁ Q subset_rfl
    have later : LaterRequestExtension R' Q :=
      later_withRoom R' (alike.ordinary.symm ▸ smaller) (alike.ordinary.symm ▸ larger)
    have req : RoomInRequirements (Plan Q).working := by
      intro U listed near
      have listedR' : U ∈ R'.ordinaryDomainRequirements := listed
      rw [alike.ordinaryDomainRequirements] at listedR'
      rw [kept]
      exact (closure_mono within.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (inReq U listedR' near)
    refine ⟨.common v (Plan Q).working, (Plan Q).working, fun _ _ => ⟨⟨Q, rfl⟩, req⟩, fun _ => rfl,
      fittedPlan_later C hm E hV hVsub later, fittedPlan_joins C hm E hV hVsub Q, kept.symm ▸ subset_rfl, ?_, ?_,
      fittedPlan_before (words.withRoom room)⟩
    · change R'.jetOrder ≤ _
      rw [words.jetOrder]
      exact le_max_left _ _
    · change R'.taylorOrder ≤ _
      rw [words.taylorOrder]
      exact le_max_right _ _
  later W P R some on extension := by
    obtain ⟨W', on', each, joins, room, -, -⟩ := constantLater W P R some on extension
    exact ⟨W', on', each, joins, room⟩
  later_bounded W P some on _ _ T := by
    refine ⟨T, fun R _ _ jetR taylorR extension => ?_⟩
    obtain ⟨W', on', each, joins, room, jet, taylor⟩ := constantLater W P R some on extension
    exact ⟨W', on', each, joins, room, jet.le.trans jetR, taylor.le.trans taylorR⟩
  good _ := GoodSweeps.empty _
  reply W u index on ι A _ _ seed _ _ _ :=
    constant_reply (W.select index) (fun e => (on (index e) (mem_range_self e)).1) A seed

/-- The constant scalar of any chart has the law of a finite list, for every number of repetitions, over every served
chart of its frame which has the room service and is read at its marks. Its germs need no jets.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,1107–1144`. -/
theorem initialChart_finiteListLaw {Z : ServedChart Core} {near : Set (ComplexSpace n)} (service : RoomService Z near)
    (reads : ReadsAtMarks Z.carrier Z.mark Core) (v : ℕ) : FiniteListLaw Z near 0 (fun _ : Fin v => FrameAtom.context Core) where
  service := service
  background_marks l sign ν r t := ⟨t, rfl, rfl, rfl⟩
  marks _ sign ν r t := ⟨t, rfl, rfl, rfl⟩
  reads := ⟨reads, fun _ => reads⟩
  coherent _ := initialChartCore_coherence C hm E hV hVsub
  answered := ⟨_, fun _ _ _ same => requestGrowthBound_sameShape E same, ⟨constantAnswers Z v⟩⟩
  inside _ := subset_rfl
  zero_pruned _ := zeroPrefixPruned_of_branches fun _ _ => Set.mem_singleton 0

#print axioms constantAnswers
#print axioms initialChart_finiteListLaw

end Hilbert16.CleanRoom.JointGrowth
