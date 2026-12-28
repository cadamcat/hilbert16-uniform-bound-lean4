import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.SourceFactorTransport
import Hilbert16.IndependentDerivatives.SourceControls.SourceWeightTransport
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PreparedSourceFactors.Data
import Hilbert16.RequestRooms.AngularRooms
/-!
# Planned estimates of the derivative core

Source: 03-separation.tex:91–105; 04-calculus.tex:46–77,108–122,228–231,245–313,356–402.
-/

noncomputable section

set_option maxHeartbeats 1600000

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

universe u

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-! ## Elementary transports -/

/-- Reading a lifted evaluation in a function equal to its own. -/
private def liftedEvaluationCast {N : ℕ} {g g' : LiftedFunction Tag N} {D : Set ℂ}
    {input : ℂ → ComplexSpace N} (h : g = g') (e : LiftedEvaluation g D input) :
    LiftedEvaluation g' D input where
  lift := e.lift
  jet := e.jet
  locally_represented := by cases h; exact e.locally_represented

/-- A transported lifted evaluation keeps its jets. -/
@[simp] private theorem liftedEvaluationCast_jet {N : ℕ} {g g' : LiftedFunction Tag N}
    {D : Set ℂ} {input : ℂ → ComplexSpace N} (h : g = g')
    (e : LiftedEvaluation g D input) (word : List (ComplexDerivativeSlot N)) (z : ℂ) :
    (liftedEvaluationCast h e).jet word z = e.jet word z := rfl

/-- A transported lifted evaluation keeps its lift. -/
@[simp] private theorem liftedEvaluationCast_lift {N : ℕ} {g g' : LiftedFunction Tag N}
    {D : Set ℂ} {input : ℂ → ComplexSpace N} (h : g = g')
    (e : LiftedEvaluation g D input) : (liftedEvaluationCast h e).lift = e.lift := rfl

/-- Casting a type element down and back up returns it. -/
private theorem cast_symm_cast {α β : Sort u} (h : α = β) (a : α) :
    cast h.symm (cast h a) = a := by
  cases h
  rfl

/-- Casting a type element up and back down returns it. -/
private theorem cast_cast_symm {α β : Sort u} (h : α = β) (c : β) :
    cast h (cast h.symm c) = c := by
  cases h
  rfl

/-- Two prefix truncations of one tree at one depth that share their cutoff are equal. -/
private theorem prefixTruncation_ext {T : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} {P Q : PrefixTruncation T sign j α M}
    (h : P.cutoff = Q.cutoff) : P = Q := by
  obtain ⟨cp, dp, tp, ep⟩ := P
  obtain ⟨cq, dq, tq, eq⟩ := Q
  simp only at h
  subst h
  have ht : tp = tq := by
    refine Finset.ext fun a => ?_
    rw [ep a, eq a]
  subst ht
  rfl

/-- The derivative core has the packet's first band. -/
private theorem derivCore_firstBand (K : DerivativeConstruction C S slot) :
    K.core.firstBand = C.firstBand :=
  Fin.ext (by rw [K.core.firstBand_zero, C.firstBand_zero])

/-- The initial source plan of a request is a growth extension of it: it adds finite
labels, uses and transitions and narrows the ordinary room, and keeps every numerical
control. -/
private theorem derivControlPlan_growthExtension (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    R.GrowthExtension (derivControlPlan K R).working :=
  ⟨(derivControlPlan K R).refines, (buildInitialSourcePlan_joins K.core R).symm,
    Set.Subset.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A packet test read at the base request of an overlay: the overlay keeps the
base request's numerical controls and ordinary room, and a test reads only those
together with its own path, geometry and ordinary value. -/
private def derivTestRetype {S' Q' : PacketRequest m n k b}
    (T : PacketTest F n b (S'.overlay Q')) : PacketTest F n b Q' where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := T.full_ordinary_range
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

/-- A controlled test family read at the base request of an overlay. -/
private def derivTestsRetype {S' Q' : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (S'.overlay Q') ι) :
    ControlledPacketTests F b Q' ι where
  test := fun i => derivTestRetype (A.test i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules := A.free_rules
  cap_control := A.cap_control
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := fun i e he => A.comparisons_diverge i e he
  ordinary_jet_bound := fun i j a ha u hu => A.ordinary_jet_bound i j a ha u hu
  positive_jet_small := fun i j a ha0 ha u hu => A.positive_jet_small i j a ha0 ha u hu
  backgroundControl := fun i sign j l => A.backgroundControl i sign j l
  background_domain := fun i sign j l => A.background_domain i sign j l
  background_value := fun i sign j l => A.background_value i sign j l
  background_reference := fun i sign j l u => A.background_reference i sign j l u
  background_bound := fun i sign j l => A.background_bound i sign j l
  geometry_bound := fun i => A.geometry_bound i
  geometry_error := A.geometry_error
  geometry_error_bound := fun i u => A.geometry_error_bound i u
  individual_return := fun W hW hb i => A.individual_return W hW hb i
  ordinary_derivative_taylor := A.ordinary_derivative_taylor
  ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth; ⟨K, fun i => hK i⟩
  ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift; ⟨C, fun i => hC i⟩

/-- A flag evaluation of the derivative core read as a flag evaluation of the
packet: the derivative core keeps the packet's backgrounds, logarithms, background
atlases, cutoffs (up to their type transport) and first band. -/
private def derivFlagToBase (K : DerivativeConstruction C S slot)
    {S' Q' : PacketRequest m n k b} {T : PacketTest F n b (S'.overlay Q')}
    (E : PacketFlagEvaluation K.core T) :
    PacketFlagEvaluation C (derivTestRetype (S' := S') (Q' := Q') T) where
  lift := E.lift
  root_lifts := by
    have h := derivCore_firstBand K
    rw [← h]
    exact E.root_lifts
  background := fun sign j l =>
    liftedEvaluationCast (congrFun (congrFun (congrFun K.restriction.background sign) j) l)
      (E.background sign j l)
  logarithm := fun sign j l =>
    liftedEvaluationCast (congrFun (congrFun (congrFun K.restriction.logarithm sign) j) l)
      (E.logarithm sign j l)
  background_lift := fun sign j l => E.background_lift sign j l
  logarithm_lift := fun sign j l => E.logarithm_lift sign j l
  background_identity := fun sign j l z hz => E.background_identity sign j l z hz
  logarithm_identity := fun sign j l z hz => E.logarithm_identity sign j l z hz
  cutoffDomain := fun c => E.cutoffDomain (cast K.cutoffType.symm c)
  cutoff := fun c =>
    liftedEvaluationCast
      ((K.cutoff_eq (cast K.cutoffType.symm c)).trans
        (congrArg C.cutoff (cast_cast_symm K.cutoffType c)))
      (E.cutoff (cast K.cutoffType.symm c))

/-- The rooms the derivative data asks of a family on a derivative plan: the packet's rooms of
the family retyped to the base request's plan (the family the derivative hands to the packet's
planned response). Source: 03-separation.tex:91–105; 04-calculus.tex:46–52. -/
def derivFamilyRooms (D : PacketData C) (K : DerivativeConstruction C S slot) :
    ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (derivPlan D K R).working ι → Prop :=
  fun R ι A => D.familyRooms (derivBaseRequest D K R) ι
    (derivTestsRetype (S' := (derivControlPlan K R).working)
      (Q' := (D.plan (derivBaseRequest D K R)).working) A)

/-- A choice of differentiated bounds on the same prepared evaluation. -/
abbrev DerivBoundsSelection (K : DerivativeConstruction C S slot) :=
  ∀ (ι : Type) (R O : PacketRequest m n k b)
    (hPO : (K.evaluationMap.prepare R).Refines O)
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (κ : ℝ) (B : DifferentiatedPacketBounds A E),
    PacketLabelGrowth A E (K.evaluationMap.prepare R) κ →
    K.evaluationMap.sideNeed R κ ≤ R.minimumSideWeight →
    DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines R).trans hPO)) rfl)
      (fun i => K.evaluationMap.evaluateOverlay hPO (E i))

/-- The numerical output and both transition clauses for the selected bounds. -/
def DerivBoundsSelectionSpec (K : DerivativeConstruction C S slot)
    (select : DerivBoundsSelection K) : Prop :=
  ∀ ι R O hPO A E κ B hG hside,
    let B' := select ι R O hPO A E κ B hG hside
    PreparedBoundsOutput B B' ∧
      (∀ t (ht : t ∈ R.transitions), (B'.transition t ht).truncation =
        sourcePrefixTruncation K.core.tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0),
        (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
          (B.background_transition l sign j t
            (((K.evaluationMap.refines R).trans hPO).2.2.2.2.2.2.1 t ht) matchAt).truncation.cutoff)

/-- The raised derivative demand, fixed before the family and its evaluations. -/
def derivRaisedRequest (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  let W := (derivControlPlan K R).working
  W.raiseSideWeight (K.evaluationMap.sideNeed W
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare W)))

/-- The original family read at the packet's base plan. -/
def derivPlannedBaseFamily (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (derivPlan D K R).working ι) :
    ControlledPacketTests F b (D.plan (derivBaseRequest D K R)).working ι :=
  derivTestsRetype A

/-- Read both the earlier derivative family and its literal cut on the base plan. -/
theorem derivPlannedBaseAdmission (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) {ι : Type}
    {A : ControlledPacketTests F b (derivPlan D K R).working ι}
    (admission : FamilyAdmittedAt D.carrier A (D.familyReserve (derivBaseRequest D K R))) :
    D.Admits (derivBaseRequest D K R) (derivPlannedBaseFamily D K R A) := by
  obtain ⟨angular, carried, nonnegative, ⟨earlier⟩⟩ := admission
  let base := (D.plan (derivBaseRequest D K R)).working
  let long := base.familyAdmission (D.familyReserve (derivBaseRequest D K R)) nonnegative
  let B := derivTestsRetype (S' := (derivControlPlan K R).working) (Q' := long) earlier.reference
  have held := earlier.admitted.2
  refine ⟨angular, ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩,
    nonnegative, ⟨⟨B, ⟨earlier.admitted.1, ⟨held.tuned, held.side_power, held.references, held.taylor⟩⟩, ?_⟩⟩⟩
  intro i
  exact congrArg (derivTestRetype (S' := (derivControlPlan K R).working) (Q' := base)) (earlier.reads i)

#print axioms derivPlannedBaseAdmission

/-- The same flag evaluations read on the packet's backgrounds and cutoffs. -/
def derivPlannedBaseEvaluation (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (derivPlan D K R).working ι)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    ∀ i, PacketFlagEvaluation C ((derivPlannedBaseFamily D K R A).test i) :=
  fun i => derivFlagToBase K (E i)

/-- The derivative plan asks its responses on every family in the angular rooms of its request
that the derivative core evaluates: the base datum asks them on the same tests.
Source: `04-calculus.tex:34–52`; `03-separation.tex:91–99`. -/
theorem derivFamilyRooms_angular (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivPlan D K R).working ι)
    (admission : FamilyAdmittedAt D.carrier A (D.familyReserve (derivBaseRequest D K R)))
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) : derivFamilyRooms D K R ι A :=
  D.familyRooms_angular (derivBaseRequest D K R) ι (derivPlannedBaseFamily D K R A)
    (derivPlannedBaseAdmission D K R admission) (derivPlannedBaseEvaluation D K R A E)

/-- The actual base response whose bounds supply the differentiated response. -/
def derivPlannedBaseResponse (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivPlan D K R).working ι)
    (h : A.Covers (derivPlan D K R).comparisons) (hr : derivFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    FlagPacketResponse (derivPlannedBaseFamily D K R A)
      (derivPlannedBaseEvaluation D K R A E) :=
  D.planned_response (derivBaseRequest D K R) ι
    (derivPlannedBaseFamily D K R A) h hr (derivPlannedBaseEvaluation D K R A E)

/-- Responses on every family of the fixed derivative plan. -/
abbrev DerivResponse (D : PacketData C) (K : DerivativeConstruction C S slot) :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivPlan D K R).working ι),
    A.Covers (derivPlan D K R).comparisons → derivFamilyRooms D K R ι A →
    ∀ E : ∀ i, PacketFlagEvaluation K.core (A.test i), FlagPacketResponse A E

/-- The plan's two exact truncations and all smaller-demand growth estimates. -/
def DerivResponseEstimates (D : PacketData C) (K : DerivativeConstruction C S slot)
    (response : DerivResponse D K) : Prop :=
  (∀ R ι A h hr E t ht, ((response R ι A h hr E).bounds.transition t ht).truncation =
    (derivPlan D K R).truncation t ht) ∧
  (∀ R ι A h hr E l sign j t ht matchAt,
    ((response R ι A h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
      (derivPlan D K R).backgroundTruncation l sign j t ht matchAt) ∧
  (∀ R ι A h hr E (L : PacketRequest m n k b), L.GrowthExtension R →
    PacketLabelGrowth (response R ι A h hr E).family (response R ι A h hr E).evaluation L
      (derivGrowthBound D K L))

/-- Full source factors on the selected response, relative to the same actual
base response. The factor depends on the fixed raised demand before the family. -/
def DerivResponseSourceControls (D : PacketData C) (K : DerivativeConstruction C S slot)
    (theta : PacketRequest m n k b → ℝ) (response : DerivResponse D K) : Prop :=
  ∀ R ι A h hr E,
    let base := derivPlannedBaseResponse D K R ι A h hr E
    let output := response R ι A h hr E
    Hilbert16.PreparedSourceFactors.SourceFactorOutput base.bounds output.bounds
      (theta (derivRaisedRequest D K R)) ∧
    DerivativeUniformSourceFactors base.bounds K.core K.cutoffType
      output.bounds.toUniformPacketBounds (theta (derivRaisedRequest D K R)) ∧
    output.bounds.joinPrecision = base.bounds.joinPrecision ∧
    base.bounds.joinReserve ≤ output.bounds.joinReserve

/-- Retain the parent response's join weight and whole geometry on the same
selected derivative response. Whole geometry includes each room's start,
collar width, contour profiles and the constant used by the join bound.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
def DerivResponseSourceRetention (D : PacketData C) (K : DerivativeConstruction C S slot)
    (response : DerivResponse D K) : Prop :=
  ∀ R ι A h hr E,
    let base := derivPlannedBaseResponse D K R ι A h hr E
    let output := response R ι A h hr E
    output.bounds.joinWeight = base.bounds.joinWeight ∧
      ∀ i, (output.family.test i).path = (base.family.test i).path ∧
        HEq (output.family.test i).geometry (base.family.test i).geometry

/-- The derivative overlay keeps the geometry when it retains the working backstep. -/
theorem derivativeOverlay_geometry {R Q : PacketRequest m n k b}
    (T : PacketTest F n b Q) (h : R.Refines Q) (hb : R.backstep = Q.backstep) :
    (T.weaken h).geometry = T.geometry := by
  have eq (G : AngularGeometry T.path) (s : ℝ) (hs : G.commonStart ≤ s)
      (e : s = G.commonStart) : G.restrictStart s hs = G := by
    have hr : restrictedRoom G s hs = G.room := by
      funext sign j
      exact restrictBandRoom_eq_self _ _ _ (by rw [G.common_start, e])
    cases G
    unfold AngularGeometry.restrictStart restrictAngularGeometry
    congr 1 <;> first | exact hr | exact e
  exact eq T.geometry _ (T.commonStart_le_weakenCut h)
    (by rw [hb, T.geometry_backstep])

/-- The planned response of the derivative core, built from the packet's planned
response at the prepared request with the side weight raised to the derivative's
side need. At the seed anchor the evaluation transports coverage directly,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
private def derivPlannedResponseWithBounds (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType)
    (select : DerivBoundsSelection K) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (derivPlan D K R).working ι),
      A.Covers (derivPlan D K R).comparisons → derivFamilyRooms D K R ι A →
      ∀ E : ∀ i, PacketFlagEvaluation K.core (A.test i), FlagPacketResponse A E :=
  fun R ι A h hr E => by
    classical
    let M := K.evaluationMap
    let W : PacketRequest m n k b := (derivControlPlan K R).working
    let κ : ℝ := D.uniform_forward_anchors.growthBound (M.prepare W)
    let R'' : PacketRequest m n k b := W.raiseSideWeight (M.sideNeed W κ)
    let base : PacketRequest m n k b := derivBaseRequest D K R
    have hPrep : M.prepare R'' = base := by
      show M.prepare (W.raiseSideWeight (M.sideNeed W κ)) =
        (M.prepare W).raiseSideWeight (M.sideNeed W κ)
      exact M.prepare_raiseSideWeight W (M.sideNeed W κ)
    let Q : PacketRequest m n k b := (D.plan base).working
    have hPO : (M.prepare R'').Refines Q := hPrep.symm ▸ (D.plan base).refines
    let A₀ : ControlledPacketTests F b Q ι := derivTestsRetype (S' := W) (Q' := Q) A
    have h₀ : A₀.Covers (D.plan base).comparisons := h
    let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
      fun i => derivFlagToBase (S' := W) (Q' := Q) K (E i)
    let Rsp : FlagPacketResponse A₀ E₀ := D.planned_response base ι A₀ h₀ hr E₀
    have hWQ : (R''.overlay Q).Refines Q :=
      PacketRequest.overlay_refines_right ((M.refines R'').trans hPO)
    have hWR : W.GrowthExtension R'' :=
      PacketRequest.growthExtension_raiseSideWeight W (M.sideNeed W κ)
    have hSR : R.GrowthExtension R'' :=
      (derivControlPlan_growthExtension K R).trans hWR
    have hprepW : (M.prepare W).GrowthExtension base := by
      have h := M.prepare_growthExtension W R'' hWR
      rwa [hPrep] at h
    have hG : PacketLabelGrowth Rsp.family Rsp.evaluation (M.prepare R'') κ := by
      rw [hPrep]
      exact PacketLabelGrowth.raiseSideWeight
        (D.planned_growth base ι A₀ h₀ hr E₀ (M.prepare W) hprepW)
    have hside : M.sideNeed R'' κ ≤ R''.minimumSideWeight := by
      change M.sideNeed (W.raiseSideWeight (M.sideNeed W κ)) κ ≤
        (W.raiseSideWeight (M.sideNeed W κ)).minimumSideWeight
      rw [M.sideNeed_raiseSideWeight]
      exact le_max_right _ _
    let B' : DifferentiatedPacketBounds (Rsp.family.weaken hWQ rfl)
        (fun i => M.evaluateOverlay hPO (Rsp.evaluation i)) :=
      select ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside
    exact
      { family := Rsp.family.weaken hWQ rfl
        evaluation := fun i => M.evaluateOverlay hPO (Rsp.evaluation i)
        bounds := B'
        same_inputs := fun i => Rsp.same_inputs i
        domain_subset := fun i sign j _ hz => Rsp.domain_subset i sign j
          ((Rsp.family.test i).weaken_domain_subset hWQ hz)
        side_weight := fun i => Rsp.side_weight i
        side_power := fun i => Rsp.side_power i
        epsilon := fun i j => Rsp.epsilon i j
        contours := fun i sign j u hu hu' => Rsp.contours i sign j u
          (by rw [(Rsp.family.test i).geometry.common_start]; exact
            ((Rsp.family.test i).commonStart_le_weakenCut hWQ).trans_lt hu) hu'
        side_defining := fun i sign j z hz => Rsp.side_defining i sign j z
          ((Rsp.family.test i).weaken_domain_subset hWQ hz)
        cutoff_overlap := fun i c word z hz hz' => by
          have hcut := cutoffs R'' _ hPO (Rsp.family.test i) (Rsp.evaluation i) c
          have hz1 : z ∈ (Rsp.evaluation i).cutoffDomain (cast K.cutoffType c) := by
            have h0 : z ∈ (M.evaluateOn R'' _ hPO (Rsp.family.test i) (Rsp.evaluation i)).cutoffDomain c := hz
            rw [hcut.1] at h0
            exact h0
          have hz2 : z ∈ (E₀ i).cutoffDomain (cast K.cutoffType c) := by
            have h0 : z ∈ (E i).cutoffDomain (cast K.cutoffType.symm (cast K.cutoffType c)) := by
              rw [cast_symm_cast K.cutoffType c]
              exact hz'
            exact h0
          have hmain := Rsp.cutoff_overlap i (cast K.cutoffType c) word z hz1 hz2
          have hgoal : ((Rsp.evaluation i).cutoff (cast K.cutoffType c)).jet word z =
              ((E i).cutoff c).jet word z := by
            have h1 : ((E₀ i).cutoff (cast K.cutoffType c)).jet word z =
                ((E i).cutoff (cast K.cutoffType.symm (cast K.cutoffType c))).jet word z := rfl
            rw [h1, cast_symm_cast K.cutoffType c] at hmain
            exact hmain
          have h2 : ((M.evaluateOn R'' _ hPO (Rsp.family.test i) (Rsp.evaluation i)).cutoff c).jet word z =
              ((Rsp.evaluation i).cutoff (cast K.cutoffType c)).jet word z := hcut.2 word z hz
          exact h2.trans hgoal
        threshold := Rsp.threshold
        seed_coverage := fun i z time => coverAt_preparedOverlayEvaluation hcover hPO
          (Rsp.evaluation i) (Rsp.seed_coverage i z time)
        threshold_expressions := Rsp.threshold_expressions
        retained_threshold_expressions := Rsp.retained_threshold_expressions
        family_threshold_expressions := Rsp.family_threshold_expressions
        family_ready := Rsp.family_ready
        family_logarithm := fun i sign j z hz => Rsp.family_logarithm i sign j z
          ((Rsp.family.test i).weaken_domain_subset hWQ hz)
        full_forward_ray := fun i u hu hr sign => by
          rw [derivCore_firstBand K]
          exact (Rsp.family.test i).mem_weaken_domain_of_backstep hWQ rfl
            (Rsp.full_forward_ray i u hu hr sign)
        lifts := fun i sign j =>
          (congrFun (congrFun (M.evaluateOverlay_lift hPO (Rsp.evaluation i)) sign) j).trans
            ((Rsp.lifts i sign j).trans
              (congrFun (congrFun (show (E₀ i).lift = (E i).lift from rfl) sign) j)) }

/-- The qualitative response uses the original source-bounds choice. -/
private def derivPlannedResponse (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType) :
    DerivResponse D K :=
  derivPlannedResponseWithBounds D K hcover cutoffs
    (fun ι R O hPO A E κ B hG hside =>
      Classical.choose (K.source_bounds ι R O hPO A E κ B hG hside))

private theorem derivPlannedResponseWithBounds_spec
    (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType)
    (select : DerivBoundsSelection K) (hselect : DerivBoundsSelectionSpec K select) :
    DerivResponseEstimates D K (derivPlannedResponseWithBounds D K hcover cutoffs select) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro R ι A h hr E t ht
    let M := K.evaluationMap
    let W : PacketRequest m n k b := (derivControlPlan K R).working
    let κ : ℝ := D.uniform_forward_anchors.growthBound (M.prepare W)
    let R'' : PacketRequest m n k b := W.raiseSideWeight (M.sideNeed W κ)
    let base : PacketRequest m n k b := derivBaseRequest D K R
    have hPrep : M.prepare R'' = base := by
      show M.prepare (W.raiseSideWeight (M.sideNeed W κ)) =
        (M.prepare W).raiseSideWeight (M.sideNeed W κ)
      exact M.prepare_raiseSideWeight W (M.sideNeed W κ)
    let Q : PacketRequest m n k b := (D.plan base).working
    have hPO : (M.prepare R'').Refines Q := hPrep.symm ▸ (D.plan base).refines
    let A₀ : ControlledPacketTests F b Q ι := derivTestsRetype (S' := W) (Q' := Q) A
    have h₀ : A₀.Covers (D.plan base).comparisons := h
    let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
      fun i => derivFlagToBase (S' := W) (Q' := Q) K (E i)
    let Rsp : FlagPacketResponse A₀ E₀ := D.planned_response base ι A₀ h₀ hr E₀
    have hWQ : (R''.overlay Q).Refines Q :=
      PacketRequest.overlay_refines_right ((M.refines R'').trans hPO)
    have hWR : W.GrowthExtension R'' :=
      PacketRequest.growthExtension_raiseSideWeight W (M.sideNeed W κ)
    have hSR : R.GrowthExtension R'' :=
      (derivControlPlan_growthExtension K R).trans hWR
    have hprepW : (M.prepare W).GrowthExtension base := by
      have h := M.prepare_growthExtension W R'' hWR
      rwa [hPrep] at h
    have hG : PacketLabelGrowth Rsp.family Rsp.evaluation (M.prepare R'') κ := by
      rw [hPrep]
      exact PacketLabelGrowth.raiseSideWeight
        (D.planned_growth base ι A₀ h₀ hr E₀ (M.prepare W) hprepW)
    have hside : M.sideNeed R'' κ ≤ R''.minimumSideWeight := by
      change M.sideNeed (W.raiseSideWeight (M.sideNeed W κ)) κ ≤
        (W.raiseSideWeight (M.sideNeed W κ)).minimumSideWeight
      rw [M.sideNeed_raiseSideWeight]
      exact le_max_right _ _
    let B' : DifferentiatedPacketBounds (Rsp.family.weaken hWQ rfl)
        (fun i => M.evaluateOverlay hPO (Rsp.evaluation i)) :=
      select ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside
    have hB' := hselect ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside
    dsimp only [derivPlannedResponseWithBounds]
    change (B'.transition t ht).truncation = (derivPlan D K R).truncation t ht
    exact hB'.2.1 t ht
  · intro R ι A h hr E l sign j t ht matchAt
    let M := K.evaluationMap
    let W : PacketRequest m n k b := (derivControlPlan K R).working
    let κ : ℝ := D.uniform_forward_anchors.growthBound (M.prepare W)
    let R'' : PacketRequest m n k b := W.raiseSideWeight (M.sideNeed W κ)
    let base : PacketRequest m n k b := derivBaseRequest D K R
    have hPrep : M.prepare R'' = base := by
      show M.prepare (W.raiseSideWeight (M.sideNeed W κ)) =
        (M.prepare W).raiseSideWeight (M.sideNeed W κ)
      exact M.prepare_raiseSideWeight W (M.sideNeed W κ)
    let Q : PacketRequest m n k b := (D.plan base).working
    have hPO : (M.prepare R'').Refines Q := hPrep.symm ▸ (D.plan base).refines
    let A₀ : ControlledPacketTests F b Q ι := derivTestsRetype (S' := W) (Q' := Q) A
    have h₀ : A₀.Covers (D.plan base).comparisons := h
    let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
      fun i => derivFlagToBase (S' := W) (Q' := Q) K (E i)
    let Rsp : FlagPacketResponse A₀ E₀ := D.planned_response base ι A₀ h₀ hr E₀
    have hWQ : (R''.overlay Q).Refines Q :=
      PacketRequest.overlay_refines_right ((M.refines R'').trans hPO)
    have hWR : W.GrowthExtension R'' :=
      PacketRequest.growthExtension_raiseSideWeight W (M.sideNeed W κ)
    have hSR : R.GrowthExtension R'' :=
      (derivControlPlan_growthExtension K R).trans hWR
    have hprepW : (M.prepare W).GrowthExtension base := by
      have h := M.prepare_growthExtension W R'' hWR
      rwa [hPrep] at h
    have hG : PacketLabelGrowth Rsp.family Rsp.evaluation (M.prepare R'') κ := by
      rw [hPrep]
      exact PacketLabelGrowth.raiseSideWeight
        (D.planned_growth base ι A₀ h₀ hr E₀ (M.prepare W) hprepW)
    have hside : M.sideNeed R'' κ ≤ R''.minimumSideWeight := by
      change M.sideNeed (W.raiseSideWeight (M.sideNeed W κ)) κ ≤
        (W.raiseSideWeight (M.sideNeed W κ)).minimumSideWeight
      rw [M.sideNeed_raiseSideWeight]
      exact le_max_right _ _
    let B' : DifferentiatedPacketBounds (Rsp.family.weaken hWQ rfl)
        (fun i => M.evaluateOverlay hPO (Rsp.evaluation i)) :=
      select ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside
    have hB' := hselect ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside
    dsimp only [derivPlannedResponseWithBounds]
    change (B'.background_transition l sign j t ht matchAt).truncation =
      (derivPlan D K R).backgroundTruncation l sign j t ht matchAt
    have hcut : (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
        ((D.plan base).backgroundTruncation l sign j t
          ((derivBase_refines D K R).2.2.2.2.2.2.1 t ht) matchAt).cutoff := by
      refine (hB'.2.2 l sign j t ht matchAt).trans ?_
      rw [D.planned_background base ι A₀ h₀ hr E₀ l sign j t
        (((M.refines R'').trans hPO).2.2.2.2.2.2.1 t ht) matchAt]
    exact prefixTruncation_ext hcut
  · intro R ι A h hr E L hL
    let M := K.evaluationMap
    let W : PacketRequest m n k b := (derivControlPlan K R).working
    let κ : ℝ := D.uniform_forward_anchors.growthBound (M.prepare W)
    let R'' : PacketRequest m n k b := W.raiseSideWeight (M.sideNeed W κ)
    let base : PacketRequest m n k b := derivBaseRequest D K R
    have hPrep : M.prepare R'' = base := by
      show M.prepare (W.raiseSideWeight (M.sideNeed W κ)) =
        (M.prepare W).raiseSideWeight (M.sideNeed W κ)
      exact M.prepare_raiseSideWeight W (M.sideNeed W κ)
    let Q : PacketRequest m n k b := (D.plan base).working
    have hPO : (M.prepare R'').Refines Q := hPrep.symm ▸ (D.plan base).refines
    let A₀ : ControlledPacketTests F b Q ι := derivTestsRetype (S' := W) (Q' := Q) A
    have h₀ : A₀.Covers (D.plan base).comparisons := h
    let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
      fun i => derivFlagToBase (S' := W) (Q' := Q) K (E i)
    let Rsp : FlagPacketResponse A₀ E₀ := D.planned_response base ι A₀ h₀ hr E₀
    have hWQ : (R''.overlay Q).Refines Q :=
      PacketRequest.overlay_refines_right ((M.refines R'').trans hPO)
    have hWR : W.GrowthExtension R'' :=
      PacketRequest.growthExtension_raiseSideWeight W (M.sideNeed W κ)
    have hSR : R.GrowthExtension R'' :=
      (derivControlPlan_growthExtension K R).trans hWR
    have hLR : L.GrowthExtension R'' := hL.trans hSR
    have hprep : (M.prepare L).GrowthExtension base := by
      have h := M.prepare_growthExtension L R'' hLR
      rwa [hPrep] at h
    dsimp only [derivPlannedResponseWithBounds]
    change PacketLabelGrowth (Rsp.family.weaken hWQ rfl)
      (fun i => M.evaluateOverlay hPO (Rsp.evaluation i)) L
      (M.growthTransport L (D.uniform_forward_anchors.growthBound (M.prepare L)))
    exact M.growthOfBase ι R'' Q hPO Rsp.family Rsp.evaluation L
      (D.uniform_forward_anchors.growthBound (M.prepare L)) hLR
      (D.planned_growth base ι A₀ h₀ hr E₀ (M.prepare L) hprep)

/- Proof sketch (exactly as `polyPlannedEstimates_exists`,
PacketCalculus/Pending/PolyPlannedEstimates.lean:98–258, with one input). Write `M := K.evaluationMap`,
`W := (derivControlPlan K R).working`, `κ := D.uniform_forward_anchors.growthBound (M.prepare W)`,
`R'' := W.raiseSideWeight (M.sideNeed W κ)`; `M.prepare R'' = derivBaseRequest D K R`
(`M.prepare_raiseSideWeight`), `Q := (D.plan (derivBaseRequest D K R)).working`, and
`(derivPlan D K R).working = W.overlay Q = R''.overlay Q` (overlay reads only demands of the left).
Family: retype `A` to `Q` (tests read no demands; copy `polyTestsRetype`); seeds: `E i` read for `C`
(backgrounds/logarithms along `K.restriction.background/logarithm`, cutoffs along `K.cutoffType`,
`K.cutoff_eq`, root lifts with `K.core.firstBand = C.firstBand` by `Fin.ext` and `firstBand_zero`).
`Rsp := D.planned_response _ ι A₀ h E₀`; growth `hG` of `M.prepare R''` at `κ` from `D.planned_growth`
(`PacketRequest.growthExtension_raiseSideWeight`, `PacketLabelGrowth.raiseSideWeight`); side need
by `M.sideNeed_raiseSideWeight` and `le_max_right`. Bounds `B'` from
`K.source_bounds ι R'' Q (D.plan _).refines Rsp.family Rsp.evaluation κ Rsp.bounds hG hside`; response
`family := Rsp.family.weaken _ rfl`, `evaluation := preparedOverlayEvaluation …`, all geometry and
threshold fields from `Rsp`, `cutoff_overlap` from the retained cutoff jets and `Rsp.cutoff_overlap`,
`lifts` from `M.lifts` and `Rsp.lifts`. Transitions: `B'`'s are `sourcePrefixTruncation K.core.tree …`,
the source plan's truncation (`rfl`). Background: `B'`'s cutoff is `Rsp.bounds`'s, which is
`D.plan`'s by `D.planned_background`; two truncations of one tree with equal cutoffs are equal
(`exact_terms`, `Finset.ext`). Growth: `L.GrowthExtension R → R.GrowthExtension W` (the source plan
keeps the controls) `→ W.GrowthExtension R''`; `M.growthOfBase ι R'' Q _ Rsp.family Rsp.evaluation L
(D.uniform_forward_anchors.growthBound (M.prepare L))` with `D.planned_growth` at `M.prepare L`
(`M.prepare_growthExtension`). -/
/-- Planned estimates of the derivative: on a family of a derivative plan, the packet's planned
response on the base request, evaluated along the derivative's evaluation map, with the source
bounds (`K.source_bounds`): transitions at the source truncations, the packet's planned
background transitions, and growth at the derivative growth bound.
Source: 03-separation.tex:91–105; 04-calculus.tex:108–122,245–313,356–402. -/
theorem derivPlannedEstimates (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType) :
    ∃ response : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (derivPlan D K R).working ι),
      A.Covers (derivPlan D K R).comparisons → derivFamilyRooms D K R ι A →
      ∀ E : ∀ i, PacketFlagEvaluation K.core (A.test i), FlagPacketResponse A E,
      (∀ R ι A h hr E t ht, ((response R ι A h hr E).bounds.transition t ht).truncation =
        (derivPlan D K R).truncation t ht) ∧
      (∀ R ι A h hr E l sign j t ht matchAt,
        ((response R ι A h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
          (derivPlan D K R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ R ι A h hr E (L : PacketRequest m n k b), L.GrowthExtension R →
        PacketLabelGrowth (response R ι A h hr E).family (response R ι A h hr E).evaluation L
          (derivGrowthBound D K L)) := by
  exact ⟨derivPlannedResponse D K hcover cutoffs,
    derivPlannedResponseWithBounds_spec D K hcover cutoffs _
      (fun ι R O hPO A E κ B hG hside =>
        Classical.choose_spec (K.source_bounds ι R O hPO A E κ B hG hside))⟩

/-- Select bounds with their full source controls before assembling the response.
The original base response, both exact plan truncations and growth estimates
are retained with the quantitative certificate.
Source: 03-separation.tex:91–105,174–204; 04-calculus.tex:245–313,356–452. -/
theorem derivPlannedEstimates_with_source_controls
    (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType)
    (theta : PacketRequest m n k b → ℝ)
    (hsource : SourceFactorBoundsTransport K.cutoffType K.evaluationMap.prepare
      K.evaluationMap.refines K.evaluationMap.evaluateOn K.evaluationMap.sideNeed theta) :
    ∃ response : DerivResponse D K,
      DerivResponseEstimates D K response ∧
      DerivResponseSourceControls D K theta response := by
  classical
  let select : DerivBoundsSelection K := fun ι R O hPO A E κ B hG hside =>
    Classical.choose (hsource ι R O hPO A E κ B hG hside)
  have hselect : DerivBoundsSelectionSpec K select := by
    intro ι R O hPO A E κ B hG hside
    have h := Classical.choose_spec (hsource ι R O hPO A E κ B hG hside)
    exact ⟨h.1.toPreparedBoundsOutput, h.2.2.2.2.1, h.2.2.2.2.2⟩
  refine ⟨derivPlannedResponseWithBounds D K hcover cutoffs select,
    derivPlannedResponseWithBounds_spec D K hcover cutoffs select hselect, ?_⟩
  intro R ι A h hr E
  let M := K.evaluationMap
  let W : PacketRequest m n k b := (derivControlPlan K R).working
  let κ : ℝ := D.uniform_forward_anchors.growthBound (M.prepare W)
  let R'' : PacketRequest m n k b := W.raiseSideWeight (M.sideNeed W κ)
  let base : PacketRequest m n k b := derivBaseRequest D K R
  have hPrep : M.prepare R'' = base := by
    show M.prepare (W.raiseSideWeight (M.sideNeed W κ)) =
      (M.prepare W).raiseSideWeight (M.sideNeed W κ)
    exact M.prepare_raiseSideWeight W (M.sideNeed W κ)
  let Q : PacketRequest m n k b := (D.plan base).working
  have hPO : (M.prepare R'').Refines Q := hPrep.symm ▸ (D.plan base).refines
  let A₀ : ControlledPacketTests F b Q ι := derivTestsRetype (S' := W) (Q' := Q) A
  have h₀ : A₀.Covers (D.plan base).comparisons := h
  let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
    fun i => derivFlagToBase (S' := W) (Q' := Q) K (E i)
  let Rsp : FlagPacketResponse A₀ E₀ := D.planned_response base ι A₀ h₀ hr E₀
  have hWR : W.GrowthExtension R'' :=
    PacketRequest.growthExtension_raiseSideWeight W (M.sideNeed W κ)
  have hprepW : (M.prepare W).GrowthExtension base := by
    have h := M.prepare_growthExtension W R'' hWR
    rwa [hPrep] at h
  have hG : PacketLabelGrowth Rsp.family Rsp.evaluation (M.prepare R'') κ := by
    rw [hPrep]
    exact PacketLabelGrowth.raiseSideWeight
      (D.planned_growth base ι A₀ h₀ hr E₀ (M.prepare W) hprepW)
  have hside : M.sideNeed R'' κ ≤ R''.minimumSideWeight := by
    change M.sideNeed (W.raiseSideWeight (M.sideNeed W κ)) κ ≤
      (W.raiseSideWeight (M.sideNeed W κ)).minimumSideWeight
    rw [M.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  have hout := Classical.choose_spec
    (hsource ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside)
  exact ⟨hout.1, hout.2.1, hout.2.2.1, hout.2.2.2.1⟩

/-- Choose the full source certificate and the original join weight before
assembling the same response. The output keeps the base response's whole
geometry, so its collar data are not inferred from contour identities.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
theorem derivPlannedEstimates_with_retained_controls
    (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType)
    (theta : PacketRequest m n k b → ℝ)
    (hsource : SourceWeightBoundsTransport K.cutoffType K.evaluationMap.prepare
      K.evaluationMap.refines K.evaluationMap.evaluateOn K.evaluationMap.sideNeed theta) :
    ∃ response : DerivResponse D K,
      DerivResponseEstimates D K response ∧
      DerivResponseSourceControls D K theta response ∧
      DerivResponseSourceRetention D K response := by
  classical
  let select : DerivBoundsSelection K := fun ι R O hPO A E κ B hG hside =>
    Classical.choose (hsource ι R O hPO A E κ B hG hside)
  have hselect : DerivBoundsSelectionSpec K select := by
    intro ι R O hPO A E κ B hG hside
    have h := (Classical.choose_spec (hsource ι R O hPO A E κ B hG hside)).1
    exact ⟨h.1.toPreparedBoundsOutput, h.2.2.2.2.1, h.2.2.2.2.2⟩
  refine ⟨derivPlannedResponseWithBounds D K hcover cutoffs select,
    derivPlannedResponseWithBounds_spec D K hcover cutoffs select hselect, ?_, ?_⟩
  · intro R ι A h hr E
    let M := K.evaluationMap
    let W : PacketRequest m n k b := (derivControlPlan K R).working
    let κ : ℝ := D.uniform_forward_anchors.growthBound (M.prepare W)
    let R'' : PacketRequest m n k b := W.raiseSideWeight (M.sideNeed W κ)
    let base : PacketRequest m n k b := derivBaseRequest D K R
    have hPrep : M.prepare R'' = base := by
      show M.prepare (W.raiseSideWeight (M.sideNeed W κ)) =
        (M.prepare W).raiseSideWeight (M.sideNeed W κ)
      exact M.prepare_raiseSideWeight W (M.sideNeed W κ)
    let Q : PacketRequest m n k b := (D.plan base).working
    have hPO : (M.prepare R'').Refines Q := hPrep.symm ▸ (D.plan base).refines
    let A₀ : ControlledPacketTests F b Q ι := derivTestsRetype (S' := W) (Q' := Q) A
    have h₀ : A₀.Covers (D.plan base).comparisons := h
    let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
      fun i => derivFlagToBase (S' := W) (Q' := Q) K (E i)
    let Rsp : FlagPacketResponse A₀ E₀ := D.planned_response base ι A₀ h₀ hr E₀
    have hWR : W.GrowthExtension R'' :=
      PacketRequest.growthExtension_raiseSideWeight W (M.sideNeed W κ)
    have hprepW : (M.prepare W).GrowthExtension base := by
      have h := M.prepare_growthExtension W R'' hWR
      rwa [hPrep] at h
    have hG : PacketLabelGrowth Rsp.family Rsp.evaluation (M.prepare R'') κ := by
      rw [hPrep]
      exact PacketLabelGrowth.raiseSideWeight
        (D.planned_growth base ι A₀ h₀ hr E₀ (M.prepare W) hprepW)
    have hside : M.sideNeed R'' κ ≤ R''.minimumSideWeight := by
      change M.sideNeed (W.raiseSideWeight (M.sideNeed W κ)) κ ≤
        (W.raiseSideWeight (M.sideNeed W κ)).minimumSideWeight
      rw [M.sideNeed_raiseSideWeight]
      exact le_max_right _ _
    have hout := Classical.choose_spec
      (hsource ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside)
    exact ⟨hout.1.1, hout.1.2.1, hout.1.2.2.1, hout.1.2.2.2.1⟩
  · intro R ι A h hr E
    let M := K.evaluationMap
    let W : PacketRequest m n k b := (derivControlPlan K R).working
    let κ : ℝ := D.uniform_forward_anchors.growthBound (M.prepare W)
    let R'' : PacketRequest m n k b := W.raiseSideWeight (M.sideNeed W κ)
    let base : PacketRequest m n k b := derivBaseRequest D K R
    have hPrep : M.prepare R'' = base := by
      show M.prepare (W.raiseSideWeight (M.sideNeed W κ)) =
        (M.prepare W).raiseSideWeight (M.sideNeed W κ)
      exact M.prepare_raiseSideWeight W (M.sideNeed W κ)
    let Q : PacketRequest m n k b := (D.plan base).working
    have hPO : (M.prepare R'').Refines Q := hPrep.symm ▸ (D.plan base).refines
    let A₀ : ControlledPacketTests F b Q ι := derivTestsRetype (S' := W) (Q' := Q) A
    have h₀ : A₀.Covers (D.plan base).comparisons := h
    let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
      fun i => derivFlagToBase (S' := W) (Q' := Q) K (E i)
    let Rsp : FlagPacketResponse A₀ E₀ := D.planned_response base ι A₀ h₀ hr E₀
    have hWR : W.GrowthExtension R'' :=
      PacketRequest.growthExtension_raiseSideWeight W (M.sideNeed W κ)
    have hprepW : (M.prepare W).GrowthExtension base := by
      have h := M.prepare_growthExtension W R'' hWR
      rwa [hPrep] at h
    have hG : PacketLabelGrowth Rsp.family Rsp.evaluation (M.prepare R'') κ := by
      rw [hPrep]
      exact PacketLabelGrowth.raiseSideWeight
        (D.planned_growth base ι A₀ h₀ hr E₀ (M.prepare W) hprepW)
    have hside : M.sideNeed R'' κ ≤ R''.minimumSideWeight := by
      change M.sideNeed (W.raiseSideWeight (M.sideNeed W κ)) κ ≤
        (W.raiseSideWeight (M.sideNeed W κ)).minimumSideWeight
      rw [M.sideNeed_raiseSideWeight]
      exact le_max_right _ _
    have hout := Classical.choose_spec
      (hsource ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside)
    exact ⟨hout.2, fun i => ⟨rfl, heq_of_eq
      (derivativeOverlay_geometry (Rsp.family.test i)
        (PacketRequest.overlay_refines_right ((M.refines R'').trans hPO)) rfl)⟩⟩

end Hilbert16.IndependentDerivatives
