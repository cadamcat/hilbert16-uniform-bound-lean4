import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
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
import Hilbert16.CleanRoom.Calculus.DispersalListLaw
import Hilbert16.CleanRoom.Calculus.DispersalListReply
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.PlannedRequests
import Hilbert16.CleanRoom.Calculus.PlannedRoomFits
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The plans of a chart dispersal answer its singleton list

The answers of the repetitions of a chart dispersal without bad columns are its plans on rooms which fit them: rooms in
their named requirements, in every domain the plan may use and in the domain of the chart extension. When plans of
requests which agree before the ceiling agree before the ceiling, the orders of a plan are bounded by those of its request
and a constant, and a plan names the domains its request names, one positive ceiling serves every request: the plans of
the requests with the same items and other angles, planned again on one room fitted into their common room, are answers
with one room, one bound of the orders and one plan before the ceiling. A later request whose room fits it is planned on
its own room, which is kept; otherwise its plan is planned again on a fitted room. Every real input is good, and the reply
on every family of a plan is the reply of the dispersal. When the dispersal has prescribed good sweeps, the same
fitting arguments use those sweeps and the reply on their good windows.
Source: `03-separation.tex:91–112,132–147,1107–1115,1146–1162,1211–1254`; `04-calculus.tex:34–77,95–134,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K} {F : FlagSignature m k}
  {b : Space n} {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)}
  {array : PairedArray m n b} {E : FlagChartExtension C}

/-- The list request of the plan of a request: its controls and its one member are the plan's working request. -/
abbrev plannedList (X : ChartDispersal G word array E) (R : PacketRequest m n k b) : ListRequest m n k 1 b :=
  ⟨(X.plan R).working, fun _ => (X.plan R).working⟩

/-- A later extension pays the request it extends. -/
theorem PaysFiniteRequest.ofLater {R W : PacketRequest m n k b} (h : LaterRequestExtension R W) :
    PaysFiniteRequest R W :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- A later request of a fitted plan is answered by a fitted plan: by the plan of the request on its own room when that
room fits it, which then keeps the room, and else by the plan of its plan on a fitted room. The orders of the answer are
bounded by those of the request and a constant. Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:34–77`. -/
theorem plannedList_later (X : ChartDispersal G word array E)
    (requirements : ∀ Q : PacketRequest m n k b,
      (X.plan Q).working.ordinaryDomainRequirements = Q.ordinaryDomainRequirements)
    (c : ℕ) (orders : ∀ R : PacketRequest m n k b,
      (X.plan R).working.jetOrder ≤ max R.jetOrder c ∧ (X.plan R).working.taylorOrder ≤ max R.taylorOrder c)
    (R₀ : PacketRequest m n k b) (on : PlannedFits X (X.plan R₀).working) (P : Set (Fin 1))
    (R : ListRequest m n k 1 b) (zero : (0 : Fin 1) ∈ P)
    (extension : ∀ e ∈ P, LaterRequestExtension ((plannedList X R₀).member e) (R.member e)) :
    ∃ M : PacketRequest m n k b, PlannedFits X (X.plan M).working ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((plannedList X M).member e) ∧
        LaterRequestExtension ((plannedList X R₀).member e) ((plannedList X M).member e)) ∧
      (plannedList X M).controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits X.core (((plannedList X R₀).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (plannedList X M).controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits X.core (((plannedList X R₀).member e).withRoom R.controls.ordinary)
          ((plannedList X M).member e)) ∧
      (X.plan M).working.jetOrder ≤ max (max R.controls.jetOrder c) c ∧
      (X.plan M).working.taylorOrder ≤ max (max R.controls.taylorOrder c) c := by
  classical
  have ext : LaterRequestExtension (X.plan R₀).working (R.member 0) := extension 0 zero
  have inside : R.controls.ordinary.larger ⊆ (X.plan R₀).working.ordinary.larger := by
    have h := laterRequestExtension_room_subset ext
    exact h
  have self : LaterRequestExtension (R.member 0) (R.member 0) := later_withRoom (R.member 0) subset_rfl subset_rfl
  by_cases fits : OrdinaryRoomFits X.core ((X.plan R₀).working.withRoom R.controls.ordinary) (R.member 0)
  · -- the room fits the request: the request is planned on its own room
    have kept := X.plan_keeps R₀ (R.member 0) ext inside fits
    have step := X.plan_fits R₀ (R.member 0) ext inside fits
    refine ⟨R.member 0, ⟨fun U listed near => ?_, ?_, ?_⟩, fun e _ => ?_, X.plan_joins _,
      fun _ => ⟨?_, fun e _ => ?_⟩, (orders _).1.trans (le_max_left _ _), (orders _).2.trans (le_max_left _ _)⟩
    · rw [requirements] at listed
      rw [kept]
      by_cases old : U ∈ (X.plan R₀).working.ordinaryDomainRequirements
      · exact (closure_mono inside).trans (on.named U old near)
      · exact fits.2.1 U listed old
    · rw [kept]
      exact fitDomain_of_fits (fun U hU => (closure_mono inside).trans (on.fit U hU)) step
    · rw [kept]
      exact (closure_mono inside).trans on.chart
    · rw [Subsingleton.elim e 0]
      exact ⟨PaysFiniteRequest.ofLater (X.plan_later _ _ self), X.plan_later _ _ ext⟩
    · intro z here
      change z ∈ (X.plan (R.member 0)).working.ordinary.larger
      rw [kept]
      exact here
    · rw [Subsingleton.elim e 0]
      exact step
  · -- the room does not fit: the plan of the request is planned again on a fitted room
    obtain ⟨O, smaller, larger, fit, named, chart⟩ := exists_refitRoom X (X.plan (R.member 0)).working
    obtain ⟨answered, -, later, joins⟩ := refit_fits X requirements (R.member 0) smaller larger fit named chart
    refine ⟨(X.plan (R.member 0)).working.withRoom O, answered, fun e _ => ?_, joins,
      fun all => absurd (all 0 zero) fits, (orders _).1.trans (max_le_max (orders (R.member 0)).1 le_rfl),
      (orders _).2.trans (max_le_max (orders (R.member 0)).2 le_rfl)⟩
    rw [Subsingleton.elim e 0]
    exact ⟨PaysFiniteRequest.ofLater (later _ self), later _ ext⟩

/-- Planned singleton answers use the selected reply and sweeps on each fitted request.
Source: `03-separation.tex:91–112,149–172,1146–1162`; `04-calculus.tex:95–127`. -/
def plannedSingletonAnswers {X : ChartDispersal G word array E} (V : ServedChart X.core)
    (good : PacketRequest m n k b → GoodSweeps V.chart)
    (reply : ∀ (R : PacketRequest m n k b) {u : ℕ} (ι : Type)
      (A : ControlledPacketTests F b (X.plan R).working ι), A.InAngularRooms →
      ∀ seed : ∀ (e : Fin (u + 1)) i, PacketFlagEvaluation X.core ((A.withItems (X.plan R).working).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReply (⟨(X.plan R).working, fun _ => (X.plan R).working⟩ : ListRequest m n k (u + 1) b)
        A (fun _ => FrameAtom.context X.core) (fun _ => WorkingCuts.ofPlan (X.plan R)) seed
        (fun _ => X.growthBound) (fun _ => (good R).sets δ))
    (before : ∀ R R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
      (X.plan R).working.SameBeforeCeiling (X.plan R').working)
    (c : ℕ) (orders : ∀ R : PacketRequest m n k b,
      (X.plan R).working.jetOrder ≤ max R.jetOrder c ∧ (X.plan R).working.taylorOrder ≤ max R.taylorOrder c)
    (requirements : ∀ Q : PacketRequest m n k b,
      (X.plan Q).working.ordinaryDomainRequirements = Q.ordinaryDomainRequirements)
    (canonical : ∀ (Q : PacketRequest m n k b) t ht, ((X.plan Q).truncation t ht).terms =
      (sourcePrefixTruncation X.core.tree t.sign t.band t.prefixValues t.budget).terms) :
    ListAnswers V (fun _ : Fin 1 => FrameAtom.context X.core) (fun _ => X.growthBound) where
  Answer := PacketRequest m n k b
  working Q := plannedList X Q
  On Q _ := PlannedFits X (X.plan Q).working
  on_subset _ _ _ _ on := on
  cuts Q _ _ := WorkingCuts.ofPlan (X.plan Q)
  cuts_canonical Q _ _ := canonical Q
  ordinary Q _ _ t here := X.ordinary_room Q t here
  fits Q _ on := ⟨ordinaryRoomFits_empty on.fit, backgroundRoomFits_of_chart X on.chart, on.named⟩
  initial R := by
    refine ⟨fun _ => 1, fun _ => one_pos, fun Rw _ => ?_⟩
    obtain ⟨O, smaller, larger, fit, named, chart⟩ := exists_refitRoom X (X.plan Rw).working
    let W₀ := (X.plan ((X.plan Rw).working.withRoom O)).working
    refine ⟨O.larger, O.larger_open, O.closure_inside (subset_closure O.contains_germ), max W₀.jetOrder W₀.taylorOrder,
      W₀, fun R' words _ => ?_⟩
    have h₁ := before Rw R' words
    have room : (X.plan R').working.ordinary = (X.plan Rw).working.ordinary := h₁.ordinary
    have smaller' : O.smaller ⊆ (X.plan R').working.ordinary.smaller := by
      rw [room]
      exact smaller
    have larger' : O.larger ⊆ (X.plan R').working.ordinary.larger := by
      rw [room]
      exact larger
    have fit' : ∀ U, FitDomain X.core (X.plan R').working U → closure O.larger ⊆ U := by
      intro U hU
      rw [fitDomain_congr X.core h₁.labels h₁.domainUses h₁.transitions] at hU
      exact fit U hU
    have named' : ∀ U ∈ (X.plan R').working.ordinaryDomainRequirements, U ∈ nhds (complexify b) →
        closure O.larger ⊆ U := by
      intro U listed near
      rw [h₁.ordinaryDomainRequirements] at listed
      exact named U listed near
    obtain ⟨answered, kept, later, joins⟩ := refit_fits X requirements R' smaller' larger' fit' named' chart
    have h := before _ _ (h₁.withRoom O)
    refine ⟨(X.plan R').working.withRoom O, (X.plan ((X.plan R').working.withRoom O)).working, answered, fun _ => rfl,
      later R' (later_withRoom R' subset_rfl subset_rfl), joins, ?_, ?_, ?_, h⟩
    · intro z here
      rw [kept]
      exact here
    · rw [← h.jetOrder]
      exact le_max_left _ _
    · rw [← h.taylorOrder]
      exact le_max_right _ _
  later R₀ P R nonempty on extension := by
    have zero : (0 : Fin 1) ∈ P := by
      obtain ⟨e, he⟩ := nonempty
      rwa [Subsingleton.elim e 0] at he
    obtain ⟨M, onM, each, joins, room, -, -⟩ := plannedList_later X requirements c orders R₀ on P R zero extension
    exact ⟨M, onM, each, joins, room⟩
  later_bounded R₀ P nonempty on _ _ T := by
    have zero : (0 : Fin 1) ∈ P := by
      obtain ⟨e, he⟩ := nonempty
      rwa [Subsingleton.elim e 0] at he
    refine ⟨max T c, fun R _ _ jet taylor extension => ?_⟩
    obtain ⟨M, onM, each, joins, room, jetM, taylorM⟩ :=
      plannedList_later X requirements c orders R₀ on P R zero extension
    exact ⟨M, onM, each, joins, room, jetM.trans (max_le (max_le_max jet le_rfl) (le_max_right _ _)),
      taylorM.trans (max_le (max_le_max taylor le_rfl) (le_max_right _ _))⟩
  good := good
  reply R _ _ _ ι A angular _ seed lifts δ positive := reply R ι A angular seed lifts δ positive

/-- The plans of a chart dispersal without bad columns, planned again on fitted rooms, answer the lists of its
repetitions, when plans of requests which agree before the ceiling agree before the ceiling, the orders of a plan are
bounded by those of its request and a constant, a plan names the domains its request names, and the truncations of the
plans keep the children of the canonical ones.
Source: `03-separation.tex:91–112,132–147,1107–1115,1146–1162,1211–1254`; `04-calculus.tex:34–77,95–134,494–537`. -/
def plannedListAnswers {X : ChartDispersal G word array E} (safe : EveryColumnSafe X)
    (controlled : EveryColumnControlled X) (V : ServedChart X.core)
    (before : ∀ R R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
      (X.plan R).working.SameBeforeCeiling (X.plan R').working)
    (c : ℕ) (orders : ∀ R : PacketRequest m n k b,
      (X.plan R).working.jetOrder ≤ max R.jetOrder c ∧ (X.plan R).working.taylorOrder ≤ max R.taylorOrder c)
    (requirements : ∀ Q : PacketRequest m n k b,
      (X.plan Q).working.ordinaryDomainRequirements = Q.ordinaryDomainRequirements)
    (canonical : ∀ (Q : PacketRequest m n k b) t ht, ((X.plan Q).truncation t ht).terms =
      (sourcePrefixTruncation X.core.tree t.sign t.band t.prefixValues t.budget).terms) :
    ListAnswers V (fun _ : Fin 1 => FrameAtom.context X.core) (fun _ => X.growthBound) :=
  plannedSingletonAnswers V (fun _ => GoodSweeps.empty _) (fun R {_} _ A angular seed lifts _ _ =>
    safe.listReply controlled R A angular seed lifts) before c orders requirements canonical

#print axioms plannedList_later
#print axioms plannedSingletonAnswers
#print axioms plannedListAnswers

end Hilbert16.CleanRoom.JointGrowth
