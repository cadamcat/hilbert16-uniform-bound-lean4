import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # A packet in a chart frame as one more member of a list

A primitive packet in the chart frame of a chart extension, read as a scalar over a frame with this chart frame, has its
own plans: its planned requests. They keep the selected joins and their angles and add no transition
(`ChartFramePacketOfArguments.plan_joinControls`, `plan_items`); a later request of a plan on a room inside the planned
room which fits it is planned on that room, and its plan fits there (`plan_keeps`, `plan_fits`). The box of the scalar
is the domain of the chart extension over the ordinary ball, where the background coefficients of the frame live. The
growth on every family of controls above the plans is the label growth of the packet (`growth`).
Two named premises carry what the packet does not record: its plans read the angles only by keeping them, keep the named
domains, have closed demands, read only the data before the ceiling and raise the orders at most to a fixed floor
(`ChartPlans`); and on every family in the angular rooms of controls which pay a plan, at the demands of the plan, it has
bounds with the canonical truncations, only cutoff sources, their cross control and every ready column safe, for an
evaluation with the given lift and the backgrounds of the frame on tests in the chart rooms (`PlannedChartBounds`).
The law of a list over the frame passes to the list with the packet appended.
Source: `03-separation.tex:91–112,132–205,1146–1162`; `04-calculus.tex:34–77,90–158,223–241,407–432`;
`07-regular.tex:511–641`; `11-counting.tex:838–871`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)}

/-- The plans of a chart packet read the angles only by keeping them, keep the named domains, have closed demands, read
only the data before the ceiling, and raise the orders at most to fixed floors which every plan reaches. For a layer
jet the plans are source plans on fitted rooms with the Taylor order raised to one.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:34–77,128–158`. -/
structure ChartPlans (U : ChartFramePacket G word E V) : Prop where
  angles : ∀ (R : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j),
    (U.data.plan (R.lowerAngles c positive)).working = (U.data.plan R).working.lowerAngles c positive
  closed : ∀ R, ClosedDemands U.core (U.data.plan R).working
  named : ∀ R, (U.data.plan R).working.ordinaryDomainRequirements = R.ordinaryDomainRequirements
  items : ∀ {R R' : PacketRequest m n k b}, R.SameItems R' →
    (U.data.plan R).working.SameItems (U.data.plan R').working
  listItems : ∀ {R R' : PacketRequest m n k b}, R.SameListItems R' →
    (U.data.plan R).working.SameListItems (U.data.plan R').working
  before : ∀ {R R' : PacketRequest m n k b}, R.SameBeforeCeiling R' →
    (U.data.plan R).working.SameBeforeCeiling (U.data.plan R').working
  floor : ∃ jet taylor : ℕ, ∀ R : PacketRequest m n k b,
    (jet ≤ (U.data.plan R).working.jetOrder ∧ taylor ≤ (U.data.plan R).working.taylorOrder) ∧
    (U.data.plan R).working.jetOrder ≤ max R.jetOrder jet ∧
      (U.data.plan R).working.taylorOrder ≤ max R.taylorOrder taylor

/-- Bounds of a chart packet on every controlled family in the angular rooms of controls which pay a plan, at the
demands of the plan, with tests in the chart rooms: for every seed an evaluation with its lift and the backgrounds of
the frame, and bounds with the canonical truncations, only cutoff sources, their cross control and every ready column
after the common start safe. For a layer jet this is `layer_chartColumnBounds_planned` on the frame overlay of the
plan on these controls at its demands, which is the request itself.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`; `04-calculus.tex:90–158`. -/
def PlannedBoundsAll (E : FlagChartExtension C) (hE : FlagChartRegular E) (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R) : Prop :=
  ∀ (R O : PacketRequest m n k b), (plan R).working.Refines (O.withItems (plan R).working) →
    ∀ {ι : Type} (A : ControlledPacketTests F b O ι), A.InAngularRooms →
    (∀ i, ChartTestRooms E ((A.withItems (plan R).working).test i)) →
    ∀ seed : ∀ i, PacketFlagEvaluation core ((A.withItems (plan R).working).test i),
    ∃ (Ev : ∀ i, PacketEvaluation core ((A.withItems (plan R).working).test i))
      (D : DifferentiatedPacketBounds (A.withItems (plan R).working) Ev),
      (∀ i, (Ev i).lift = (seed i).lift) ∧ (∀ i, ChartFrameBackgroundEvaluation E hE (Ev i)) ∧
      (∀ t ht, (D.transition t ht).truncation =
        sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (core.backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems (plan R).working) D ∧
      ∀ i u, (A.test i).geometry.commonStart < u → D.threshold.Ready (A.test i).path u →
        SafeColumn (Ev i) D.threshold D.constant u

/-- Bounds of a chart packet as in `PlannedBoundsAll`, whose last clause asks a ready column after the common start to be
safe only where the real inputs within the prescribed window, at the collar window constant of the controls,
lie in the good sets of the planned request at the lifts of the seed, band by
band: the column in the set of the column, and the entering window of a band in the set of that band
(`GoodWindows`). The good set is fixed with the request, before the family: the
source chooses the safe columns, it does not ask every column to be safe.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`; `04-calculus.tex:90–158`. -/
def PlannedBoundsWithin (E : FlagChartExtension C) (hE : FlagChartRegular E) (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R)
    (Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k)))
    (width : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R O : PacketRequest m n k b), (plan R).working.Refines (O.withItems (plan R).working) →
    ∀ {ι : Type} (A : ControlledPacketTests F b O ι), A.InAngularRooms →
    (∀ i, ChartTestRooms E ((A.withItems (plan R).working).test i)) →
    ∀ seed : ∀ i, PacketFlagEvaluation core ((A.withItems (plan R).working).test i),
    ∃ (Ev : ∀ i, PacketEvaluation core ((A.withItems (plan R).working).test i))
      (D : DifferentiatedPacketBounds (A.withItems (plan R).working) Ev),
      (∀ i, (Ev i).lift = (seed i).lift) ∧ (∀ i, ChartFrameBackgroundEvaluation E hE (Ev i)) ∧
      (∀ t ht, (D.transition t ht).truncation =
        sourcePrefixTruncation core.tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (core.backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems (plan R).working) D ∧
      ∀ i u, (A.test i).geometry.commonStart < u → D.threshold.Ready (A.test i).path u →
        GoodWindows (A.test i) O.collarWindowConstant
          (Icc (u - width O) (u + width O))
          (packetRealSourcePath (A.test i)) (Good R (seed i).lift) u →
        SafeColumn (Ev i) D.threshold D.constant u

/-- The good-window bounds at the safe interval length of the controls. -/
def PlannedBounds (E : FlagChartExtension C) (hE : FlagChartRegular E) (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R)
    (Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))) : Prop :=
  PlannedBoundsWithin E hE core plan Good PacketRequest.safeIntervalLength

/-- Bounds with every ready column safe are bounds with safe columns on every good set. -/
theorem PlannedBoundsAll.toPlannedBoundsWithin {E : FlagChartExtension C} {hE : FlagChartRegular E}
    {core : PacketCore (FlagLift F) F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
    (h : PlannedBoundsAll E hE core plan)
    (Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k)))
    (width : PacketRequest m n k b → ℝ) :
    PlannedBoundsWithin E hE core plan Good width := by
  intro R O refines ι A angular rooms seed
  obtain ⟨Ev, D, lift, frame, trunc, back, sources, control, safe⟩ := h R O refines A angular rooms seed
  exact ⟨Ev, D, lift, frame, trunc, back, sources, control, fun i u start ready _ => safe i u start ready⟩

/-- Bounds with every ready column safe give good-window bounds at the
safe interval length of the controls. -/
theorem PlannedBoundsAll.toPlannedBounds {E : FlagChartExtension C} {hE : FlagChartRegular E}
    {core : PacketCore (FlagLift F) F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
    (h : PlannedBoundsAll E hE core plan)
    (Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))) :
    PlannedBounds E hE core plan Good :=
  h.toPlannedBoundsWithin Good PacketRequest.safeIntervalLength

/-- On the good set of all inputs the bounds with safe columns on the good set are those with every ready column
safe. -/
theorem plannedBounds_univ_iff {E : FlagChartExtension C} {hE : FlagChartRegular E}
    {core : PacketCore (FlagLift F) F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R} :
    PlannedBounds E hE core plan (fun _ _ _ => univ) ↔ PlannedBoundsAll E hE core plan := by
  refine ⟨fun h => ?_, fun h => h.toPlannedBounds _⟩
  intro R O refines ι A angular rooms seed
  obtain ⟨Ev, D, lift, frame, trunc, back, sources, control, safe⟩ := h R O refines A angular rooms seed
  exact ⟨Ev, D, lift, frame, trunc, back, sources, control,
    fun i u start ready => safe i u start ready ⟨mem_univ _, fun _ _ _ _ _ _ => mem_univ _⟩⟩

/-- The named bounds premise of a chart packet with a good set: `PlannedBounds` at its chart frame, core and plans. -/
abbrev PlannedChartBoundsOn (U : ChartFramePacket G word E V)
    (Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))) : Prop :=
  PlannedBounds E U.regular U.core U.data.plan Good

/-- The named bounds premise of a chart packet on the good set of all inputs: `PlannedBoundsAll` at its chart frame,
core and plans (`plannedBounds_univ_iff`). Layer, stable, charge and additive packets have it. -/
abbrev PlannedChartBounds (U : ChartFramePacket G word E V) : Prop :=
  PlannedBoundsAll E U.regular U.core U.data.plan

/-- A plan of a chart packet is a later request: it keeps the selected joins with their angles, adds only
normalizations which vanish up to them and no transition. -/
theorem chartPlan_later (U : ChartFramePacket G word E V) (R : PacketRequest m n k b) :
    LaterRequestExtension R (U.data.plan R).working := by
  have pays := plannedRequest_pays (U.data.plan R)
  obtain ⟨_, ceilings, normalizations⟩ := U.plan_joinControls R
  exact ⟨pays.refines, fun j held => (ceilings j held).ge, pays.buffers, pays.safe, pays.collar, normalizations,
    fun t ht _ => (U.plan_items R).1 t ht⟩

/-- A zero-prefix background of the chart frame is the background of the chart extension. -/
theorem frameBackground_value {hE : FlagChartRegular E} {l : Fin m} {sign : Bool} {j : Fin m}
    {f : LiftedFunction (FlagLift F) (n + k)} (same : f = (flagFrameBackgroundAtlas E hE l).raw sign ⟨j.castSucc, 0⟩)
    (r : f.Representative) (x : ComplexSpace (n + k)) : f.value r x = E.background (complexOrdinaryPart x) l := by
  subst same
  classical
  exact if_pos rfl

/-- A test in angular rooms with a flag evaluation of a chart packet is in the chart rooms: the backgrounds of its
determinations are those of the chart extension. -/
theorem chartTestRooms_of_frame (U : ChartFramePacket G word E V) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {p : AngularParameters m} (angular : T.InAngularRoomsAt p) (Ev : PacketFlagEvaluation U.core T) :
    ChartTestRooms E T := by
  refine ⟨fun sign j z hz l => ?_, angular.2.2⟩
  rw [← Ev.background_identity sign j l z hz]
  obtain ⟨_, r, -, hzW, -, hrep⟩ := (Ev.background sign j l).locally_represented z hz
  obtain ⟨-, hjet⟩ := hrep z ⟨hzW, hz⟩
  rw [hjet []]
  dsimp only [complexIndependentJet]
  refine (frameBackground_value ((U.core.background_raw_identity sign j l).trans
    (congrArg (fun atlas => (atlas l).raw sign ⟨j.castSucc, 0⟩) U.backgroundAtlas_frame)) r (T.input z)).trans ?_
  exact congrArg (fun w => E.background w l) (funext fun i =>
    Fin.append_left (T.ordinary.value z) (fun j => Complex.exp (T.path.freeLog z j)) i)

/-- The cutoffs of a chart packet have one jet at each point where two evaluations read them. -/
theorem chart_cutoff_jet_eq (U : ChartFramePacket G word E V) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (c : U.core.Cutoff) {S S' : Set ℂ} (f : LiftedEvaluation (U.core.cutoff c) S T.input)
    (f' : LiftedEvaluation (U.core.cutoff c) S' T.input) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (here : z ∈ S) (there : z ∈ S') : f.jet w z = f'.jet w z := by
  obtain ⟨_, r, _, hr, _, readF⟩ := f.locally_represented z here
  obtain ⟨_, r', _, hr', _, readG⟩ := f'.locally_represented z there
  rw [(readF z ⟨hr, here⟩).2 w, (readG z ⟨hr', there⟩).2 w]
  exact congrArg (fun v => complexIndependentJet w v (T.input z)) (U.cutoff_values c r r')

set_option maxHeartbeats 1300000 in
/-- The selected plan on the common controls has its native bounds, with
no all-ready assumption on the columns. -/
theorem ChartFramePacket.replyWithin {U : ChartFramePacket G word E V}
    {Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))}
    {width : PacketRequest m n k b → ℝ}
    (bounds : PlannedBoundsWithin E U.regular U.core U.data.plan Good width)
    (R O : PacketRequest m n k b)
    (J : PacketRequest m n k b) (planned : J = (U.data.plan R).working.lowerAngles O.maximumJoinEpsilon
      O.maximumJoinEpsilon_positive)
    (later : LaterRequestExtension J (O.withItems J))
    {u : ℕ} {ι : Type} (A : ControlledPacketTests F b O ι) (angular : A.InAngularRooms)
    (seed : ∀ (e : Fin (u + 1)) i, PacketFlagEvaluation U.core ((A.withItems J).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift) :
    ∃ (Ev : ∀ i, PacketEvaluation U.core ((A.withItems J).test i))
      (D : DifferentiatedPacketBounds (A.withItems J) Ev),
      (∀ e i, (Ev i).lift = (seed e i).lift) ∧
      (∀ e i c word z, z ∈ (Ev i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
        ((Ev i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
      (∀ t ht, (D.transition t ht).truncation = sourcePrefixTruncation U.core.tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (U.core.backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ Q, Q.Refines (O.withItems J) → PacketLabelGrowth (A.withItems J) Ev Q (U.growthBound Q)) ∧
      (∀ d ∈ D.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems J) D ∧
      ∀ i (x : ℝ), (A.test i).geometry.commonStart < x → D.threshold.Ready (A.test i).path x →
        GoodWindows (A.test i) O.collarWindowConstant (Icc (x - width O) (x + width O))
          (packetRealSourcePath (A.test i)) (Good R (seed 0 i).lift) x →
        SafeColumn (Ev i) D.threshold D.constant x := by
  subst J
  have refines : (U.data.plan R).working.Refines (O.withItems (U.data.plan R).working) := by
    obtain ⟨c, d⟩ := refines_iff.mp later.1
    exact refines_iff.mpr ⟨⟨c.joins, c.side, fun j => (c.angle j).trans (min_le_left _ _), c.jet, c.taylor,
      c.backstep, c.smaller, c.larger⟩, ⟨d.labels, d.words, d.uses, d.transitions, d.normalizations, d.named⟩⟩
  have rooms : ∀ i, ChartTestRooms E ((A.withItems (U.data.plan R).working).test i) := by
    obtain ⟨p, _, inRooms⟩ := angular
    exact fun i => chartTestRooms_of_frame U (inRooms i) (seed 0 i)
  obtain ⟨Ev, D, lift, frame, trunc, back, sources, control, safe⟩ := bounds R O refines A angular rooms (seed 0)
  have c := (refines_iff.mp refines).1
  refine ⟨Ev, D, fun e i => (lift i).trans (lifts 0 e i), fun e i cut word z here there =>
    chart_cutoff_jet_eq U cut ((Ev i).cutoff cut) ((seed e i).cutoff cut) word z here there, trunc, back,
    fun Q small => ?_, D.threshold_expressions, sources, control, safe⟩
  exact U.growth (O.withItems (U.data.plan R).working) ι (A.withItems (U.data.plan R).working) Ev Q
    ((U.growthJetOrder_le_plan R).trans c.jet) ((U.growthSideWeight_le_plan R).trans c.side)
    (c.larger.trans (U.plan_coverageBox R)) rooms frame small.growthDemand
    (.of_full small.growthDemand (.of_bounds D.toUniformPacketBounds))

set_option maxHeartbeats 1600000 in
/-- The fitted requests of the chart packet on its literal ordinary box.
These requests can be used with either ready-column or good-window
bounds for the chart packet.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:34–77,95–158`. -/
theorem ChartPlans.exists_ownPlanRequests {U : ChartFramePacket G word E V} (plans : ChartPlans U)
    {K : PacketCore (FlagLift F) F n b} (Z : FrameAtom K) (hZ : Z.core = U.core) :
    ∃ own : OwnPlanRequests Z, own.plan = (fun R => (U.data.plan R).working) ∧
      own.box = E.domain ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ Metric.ball b E.radius} := by
  obtain ⟨jetF, taylorF, floor⟩ := plans.floor
  cases Z with
  | mk core backgroundAtlas_frame background_frame logarithm_frame realLift_frame freeDomain_frame =>
  change core = U.core at hZ
  subst hZ
  have germ : (fun j => (b j : ℂ)) ∈ E.domain := E.ball_domain b (Metric.mem_ball_self E.radius_positive)
  refine ⟨{
    plan := fun R => (U.data.plan R).working
    plan_later := chartPlan_later U
    plan_closed := plans.closed
    plan_transitions := fun R => (U.plan_items R).1
    plan_joins := fun R => (U.plan_joinControls R).1
    plan_named := plans.named
    plan_items := plans.items
    plan_listItems := plans.listItems
    plan_before := plans.before
    jetFloor := jetF
    taylorFloor := taylorF
    plan_floor := fun R => (floor R).1
    plan_orders := fun R => (floor R).2
    plan_keeps := fun R₀ c positive R₁ later room fit => ?_
    plan_fits := fun R₀ c positive R₁ later room fit => ?_
    box := E.domain ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ Metric.ball b E.radius}
    box_open := E.domain_open.inter (Metric.isOpen_ball.preimage
      (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)))
    box_germ := ⟨germ, by
      show (fun j => ((b j : ℂ)).re) ∈ Metric.ball b E.radius
      simp only [Complex.ofReal_re]
      exact Metric.mem_ball_self E.radius_positive⟩
    box_ordinary := fun t inside => by
      have h := inside.2
      simp only [mem_setOf_eq, Complex.ofReal_re] at h
      show t ∈ U.core.ordinaryDomain
      rw [U.ordinaryDomain_frame]
      exact h
    background_fits := fun O R inside l sign α last _ => by
      show closure O.larger ⊆ ((U.core.backgroundAtlas l).coefficient sign (α.terminalExponent last)).domain
      rw [U.backgroundAtlas_frame]
      exact inside.trans inter_subset_left }, rfl, rfl⟩
  · have later : LaterRequestExtension ((U.data.plan R₀).working.lowerAngles c positive) R₁ := later
    have room : R₁.ordinary.larger ⊆ (U.data.plan R₀).working.ordinary.larger := room
    have fit : OrdinaryRoomFits U.core ((U.data.plan R₀).working.withRoom R₁.ordinary) R₁ := fit
    rw [← plans.angles R₀ c positive] at later
    have room' : R₁.ordinary.larger ⊆ (U.data.plan (R₀.lowerAngles c positive)).working.ordinary.larger := by
      rw [plans.angles R₀ c positive]
      exact room
    have fit' : OrdinaryRoomFits U.core ((U.data.plan (R₀.lowerAngles c positive)).working.withRoom R₁.ordinary) R₁ := by
      rw [plans.angles R₀ c positive]
      exact fits_base fit ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl
    exact U.plan_keeps (R₀.lowerAngles c positive) R₁ later room' fit'
  · have later : LaterRequestExtension ((U.data.plan R₀).working.lowerAngles c positive) R₁ := later
    have room : R₁.ordinary.larger ⊆ (U.data.plan R₀).working.ordinary.larger := room
    have fit : OrdinaryRoomFits U.core ((U.data.plan R₀).working.withRoom R₁.ordinary) R₁ := fit
    rw [← plans.angles R₀ c positive] at later
    have room' : R₁.ordinary.larger ⊆ (U.data.plan (R₀.lowerAngles c positive)).working.ordinary.larger := by
      rw [plans.angles R₀ c positive]
      exact room
    have fit' : OrdinaryRoomFits U.core ((U.data.plan (R₀.lowerAngles c positive)).working.withRoom R₁.ordinary) R₁ := by
      rw [plans.angles R₀ c positive]
      exact fits_base fit ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl
    have h := U.plan_fits (R₀.lowerAngles c positive) R₁ later room' fit'
    rw [plans.angles R₀ c positive] at h
    exact fits_base h ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl

set_option maxHeartbeats 1600000 in
/-- A chart packet over a frame with its chart frame has its own plans over every served chart of the frame: its planned
requests, the domain of the chart extension over the ordinary ball as box, and the bounds of the named premise with the
label growth of the packet.
Source: `03-separation.tex:91–112,132–205,1146–1162`; `04-calculus.tex:34–77,90–158,223–241,407–429`. -/
theorem ChartPlans.ownPlans {U : ChartFramePacket G word E V} (plans : ChartPlans U) (bounds : PlannedChartBounds U)
    {K : PacketCore (FlagLift F) F n b} (W : ServedChart K) (Z : FrameAtom K) (hZ : Z.core = U.core) :
    Nonempty (OwnPlans W Z U.growthBound) := by
  cases Z with
  | mk core backgroundAtlas_frame background_frame logarithm_frame realLift_frame freeDomain_frame =>
  change core = U.core at hZ
  subst hZ
  obtain ⟨own, plan, _⟩ :=
    plans.exists_ownPlanRequests ⟨U.core, backgroundAtlas_frame, background_frame, logarithm_frame,
      realLift_frame, freeDomain_frame⟩ rfl
  refine ⟨{ toOwnPlanRequests := own, reply := ?_ }⟩
  intro O J closed planned later _ _ u ι A angular _ _ seed lifts
  rw [plan] at planned
  obtain ⟨R₀, chosen⟩ := planned
  obtain ⟨Ev, D, lift, cutoff, trunc, back, grows, names, sources, control, safe⟩ :=
    ChartFramePacket.replyWithin (bounds.toPlannedBoundsWithin (fun _ _ _ => univ) (fun _ => 0))
      R₀ O J chosen later A angular seed lifts
  exact ⟨Ev, D, lift, cutoff, trunc, back, grows, names, sources, control,
    fun i x after ready => safe i x after ready ⟨mem_univ _, fun _ _ _ _ _ _ => mem_univ _⟩⟩

/-- The law of a list over a frame passes to the list with a packet of its chart frame appended, given the two named
premises of the packet, its marks and reads, the coherence of its plans, its real room in that of the frame and its
zero prefixes pruned.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,407–432`;
`11-counting.tex:838–894`. -/
theorem ListedLaw.appendChart {K : PacketCore (FlagLift F) F n b} {v : ℕ} {Y : Fin v → FrameAtom K}
    (law : ListedLaw K Y) (U : ChartFramePacket G word E V) (plans : ChartPlans U) (bounds : PlannedChartBounds U)
    (Z : FrameAtom K) (hZ : Z.core = U.core) (marks : TerminalMarksFree Z.core.toPacketAtlas)
    (reads : ∀ W : ServedChart K, ReadsAtMarks W.carrier W.mark Z.core)
    (coherent : ∀ (order : ℕ) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Z.core R),
      PacketCoherence Z.core order plan)
    (inside : Z.core.realDomain ⊆ K.realDomain) (pruned : ZeroPrefixPruned Z.core) :
    ListedLaw K (Fin.snoc (α := fun _ => FrameAtom K) Y Z) :=
  law.appendOwn Z marks reads coherent
    (fun W => ⟨U.growthBound, U.growthBound_sameShape, plans.ownPlans bounds W Z hZ⟩) inside pruned

#print axioms PlannedBoundsAll.toPlannedBoundsWithin
#print axioms PlannedBoundsAll.toPlannedBounds
#print axioms plannedBounds_univ_iff
#print axioms chartPlan_later
#print axioms chart_cutoff_jet_eq
#print axioms chartTestRooms_of_frame
#print axioms ChartFramePacket.replyWithin
#print axioms ChartPlans.exists_ownPlanRequests
#print axioms ChartPlans.ownPlans
#print axioms ListedLaw.appendChart

end Hilbert16.CleanRoom.JointGrowth
