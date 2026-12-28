import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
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
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySideNeedRaise
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyBounds
import Hilbert16.PacketCalculus.PolyOutputBounds
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.RequestRooms.AngularRooms
/-!
# Planned estimates of the polynomial packet

Every controlled family of a polynomial plan, seeded by retained determinations,
has a narrowed response with polynomial bounds at the plan truncations and the
polynomial request-level growth.
-/

noncomputable section

set_option maxHeartbeats 1600000

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- A packet test read at the base request of an overlay: the overlay keeps the
base request's numerical guards and ordinary room, and a test reads only those
together with its own path, geometry and ordinary value. -/
private def polyTestRetype {S Q : PacketRequest m n k b}
    (T : PacketTest F n b (S.overlay Q)) : PacketTest F n b Q where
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
def polyTestsRetype {S Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (S.overlay Q) ι) :
    ControlledPacketTests F b Q ι where
  test := fun i => polyTestRetype (A.test i)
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

/-- The base request keeps the earlier and reading backsteps of the overlay. -/
theorem polyTestsRetype_admitted {S Q : PacketRequest m n k b} {ι : Type}
    (carrier : FamilyCarrier C) {reserve : ℝ}
    {A : ControlledPacketTests F b (S.overlay Q) ι}
    (admission : FamilyAdmittedAt carrier A reserve) :
    FamilyAdmittedAt carrier (polyTestsRetype A) reserve := by
  obtain ⟨angular, carried, nonnegative, ⟨earlier⟩⟩ := admission
  let long := Q.familyAdmission reserve nonnegative
  let B := polyTestsRetype (S := S) (Q := long) earlier.reference
  have held := earlier.admitted.2
  refine ⟨angular, ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩,
    nonnegative, ⟨⟨B, ⟨earlier.admitted.1, ⟨held.tuned, held.side_power, held.references, held.taylor⟩⟩, ?_⟩⟩⟩
  intro i
  exact congrArg (polyTestRetype (S := S) (Q := Q)) (earlier.reads i)

#print axioms polyTestsRetype_admitted

/-- A flag evaluation of the polynomial core read as a flag evaluation of the
base core: the polynomial core keeps the base backgrounds, logarithms,
background atlases, cutoffs and first band. -/
private def polyFlagToBase {A : PacketTuple C s} {p : PacketPolynomial s}
    {S Q : PacketRequest m n k b} {T : PacketTest F n b (S.overlay Q)}
    (E : PacketFlagEvaluation (polyOrdinaryTerminalCore A p) T) :
    PacketFlagEvaluation C (polyTestRetype (S := S) (Q := Q) T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background := fun sign j l => E.background sign j l
  logarithm := fun sign j l => E.logarithm sign j l
  background_lift := fun sign j l => E.background_lift sign j l
  logarithm_lift := fun sign j l => E.logarithm_lift sign j l
  background_identity := fun sign j l z hz => E.background_identity sign j l z hz
  logarithm_identity := fun sign j l z hz => E.logarithm_identity sign j l z hz
  cutoffDomain := fun c => E.cutoffDomain c
  cutoff := fun c => E.cutoff c

section Plan

variable (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (D : PacketData C)


/-- The families of a polynomial plan on which planned responses are asked: those whose base
family (the same tests on the context plan of the base request) the context data asks.
Source: 04-calculus.tex:46–52. -/
def polyFamilyRooms (R : PacketRequest m n k b) (ι : Type)
    (A' : ControlledPacketTests F b (polyPreparedPlan A evalMap p D R).working ι) : Prop :=
  D.familyRooms (polyBaseRequest A evalMap p D R) ι (polyTestsRetype A')

/-- The planned response of the polynomial packet, built from the base planned
response at the raised base request. The bound on working anchors is an
extra hypothesis of this helper. The family convention in 04-calculus.tex:46–77
does not impose it. Only the unused polynomial estimates theorem calls this
construction. Source: 03-separation.tex:91–147 and 04-calculus.tex:245–313. -/
private def polyPlannedResponse
    (anchor : ∀ (R : PacketRequest m n k b) (ι : Type)
        (A' : ControlledPacketTests F b (polyPreparedPlan A evalMap p D R).working ι)
        (h : A'.Covers (polyPreparedPlan A evalMap p D R).comparisons)
        (hr : polyFamilyRooms A evalMap p D R ι A')
        (E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i)) (i : ι),
      let base := polyBaseRequest A evalMap p D R
      let Q := (D.plan base).working
      let A₀ : ControlledPacketTests F b Q ι := polyTestsRetype A'
      let E₀ : ∀ a, PacketFlagEvaluation C (A₀.test a) :=
        fun a => polyFlagToBase (S := polySrc A p D R) (Q := Q) (T := A'.test a) (E a)
      ((D.planned_response base ι A₀ h hr E₀).family.test i).workingAnchor ≤
        (A₀.test i).workingAnchor) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (A' : ControlledPacketTests F b (polyPreparedPlan A evalMap p D R).working ι),
      A'.Covers (polyPreparedPlan A evalMap p D R).comparisons →
      polyFamilyRooms A evalMap p D R ι A' →
      ∀ E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i),
        FlagPacketResponse A' E :=
  fun R ι A' h hr E =>
    let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
    let base := polyBaseRequest A evalMap p D R
    let Q := (D.plan base).working
    let A₀ : ControlledPacketTests F b Q ι := polyTestsRetype A'
    let h₀ : A₀.Covers (D.plan base).comparisons := h
    let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
      fun i => polyFlagToBase (S := polySrc A p D R) (Q := Q) (T := A'.test i) (E i)
    let Rsp := D.planned_response base ι A₀ h₀ hr E₀
    let A₂ := Rsp.family
    let E₂ := Rsp.evaluation
    let B₂ := Rsp.bounds
    let hPO : (polyOrdinaryFullMap (polySourceTuple A evalMap) p).prepare
        (polyRaised A evalMap p D R) |>.Refines Q := by
      rw [polyRaisedPrep_eq]
      exact (D.plan base).refines
    let hWQ : ((polyRaised A evalMap p D R).overlay Q).Refines Q :=
      PacketRequest.overlay_refines_right
        ((polyOrdinaryFullMap (polySourceTuple A evalMap) p).refines _ |>.trans hPO)
    let K : ℝ := D.uniform_forward_anchors.growthBound (polyPrep A evalMap p D R)
    let hG : PacketLabelGrowth A₂ E₂
        ((polyOrdinaryFullMap (polySourceTuple A evalMap) p).prepare
          (polyRaised A evalMap p D R)) K := by
      rw [polyRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight
        (D.planned_growth base ι A₀ h₀ hr E₀ (polyPrep A evalMap p D R)
          (polyPrepared_growthExtension_base A evalMap p D R))
    let hside : (polyOrdinaryFullMap (polySourceTuple A evalMap) p).sideNeed
        (polyRaised A evalMap p D R) K ≤ (polyRaised A evalMap p D R).minimumSideWeight := by
      change polySideNeed (polySourceTuple A evalMap) p
        ((polySrc A p D R).raiseSideWeight (polyRaise A evalMap p D R)) K ≤
        ((polySrc A p D R).raiseSideWeight (polyRaise A evalMap p D R)).minimumSideWeight
      rw [polySideNeed_raiseSideWeight]
      exact le_max_right _ _
    let H := Classical.choice
      (polyRawInput_exists (polySourceTuple A evalMap) p hPO ι A₂ E₂ B₂ K hG hside)
    let B_out := polyDifferentiatedBoundsOfBase A evalMap p hPO ι A₂ E₂ B₂ H
    { family := A₂.weaken hWQ rfl
      evaluation := fun i =>
        (polyOrdinaryFullMap (polySourceTuple A evalMap) p).evaluateOverlay hPO (E₂ i)
      bounds := B_out
      same_inputs := fun i => Rsp.same_inputs i
      domain_subset := fun i sign j _ hz => Rsp.domain_subset i sign j
        ((A₂.test i).weaken_domain_subset hWQ hz)
      side_weight := fun i => Rsp.side_weight i
      side_power := fun i => Rsp.side_power i
      epsilon := fun i j => Rsp.epsilon i j
      contours := fun i sign j u hu hu' => Rsp.contours i sign j u
        (by rw [(A₂.test i).geometry.common_start]; exact
          ((A₂.test i).commonStart_le_weakenCut hWQ).trans_lt hu) hu'
      side_defining := fun i sign j z hz => Rsp.side_defining i sign j z
        ((A₂.test i).weaken_domain_subset hWQ hz)
      cutoff_overlap := fun i c word z hz hz' =>
        Rsp.cutoff_overlap i c word z hz (show z ∈ (E₀ i).cutoffDomain c from hz')
      threshold := ⟨Rsp.threshold.comparisons ++ B_out.threshold.comparisons⟩
      threshold_expressions := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact Rsp.threshold_expressions e he
        · obtain ⟨f, hf, ef⟩ := B_out.threshold_expressions e he
          obtain ⟨g, hg, fg⟩ := Rsp.family_threshold_expressions f hf
          exact ⟨g, hg, ef.trans fg⟩
      seed_coverage := by
        intro i z hz
        apply B_out.coverage
        refine ⟨le_trans (sub_le_sub_right (anchor R ι A' h hr E i) _) hz.1, ?_⟩
        have eq := Rsp.same_inputs i
        exact RateThreshold.ready_congr eq.2.1 eq.2.2.2.2.1
          (fun e he => hz.2 e (List.mem_append_right _ he))
      retained_threshold_expressions := Rsp.retained_threshold_expressions
      family_threshold_expressions := Rsp.family_threshold_expressions
      family_ready := Rsp.family_ready
      family_logarithm := fun i sign j z hz => Rsp.family_logarithm i sign j z
        ((A₂.test i).weaken_domain_subset hWQ hz)
      full_forward_ray := fun i u hu hr sign =>
        (A₂.test i).mem_weaken_domain_of_backstep hWQ rfl ( Rsp.full_forward_ray i u hu
        (fun e he => hr e (List.mem_append_left _ he)) sign)
      lifts := fun i sign j =>
        (congrFun (congrFun
          ((polyOrdinaryFullMap (polySourceTuple A evalMap) p).evaluateOverlay_lift hPO (E₂ i))
          sign) j).trans
          ((Rsp.lifts i sign j).trans
            (congrFun (congrFun (show (E₀ i).lift = (E i).lift from rfl) sign) j)) }

/-- The polynomial estimates on the retained seed window, assuming the
selected base response starts no later than its seed. This theorem has no
reader. The anchor bound is an additional hypothesis here, beyond the
family convention of 04-calculus.tex:46–77. Source: 03-separation.tex:91–147
and 04-calculus.tex:95–109,228–231,245–313. -/
theorem polyPlannedEstimates_exists (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (anchor : ∀ (R : PacketRequest m n k b) (ι : Type)
        (A' : ControlledPacketTests F b (polyPreparedPlan A evalMap p D R).working ι)
        (h : A'.Covers (polyPreparedPlan A evalMap p D R).comparisons)
        (hr : polyFamilyRooms A evalMap p D R ι A')
        (E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i)) (i : ι),
      let base := polyBaseRequest A evalMap p D R
      let Q := (D.plan base).working
      let A₀ : ControlledPacketTests F b Q ι := polyTestsRetype A'
      let E₀ : ∀ a, PacketFlagEvaluation C (A₀.test a) :=
        fun a => polyFlagToBase (S := polySrc A p D R) (Q := Q) (T := A'.test a) (E a)
      ((D.planned_response base ι A₀ h hr E₀).family.test i).workingAnchor ≤
        (A₀.test i).workingAnchor) :
    ∃ resp : ∀ (R : PacketRequest m n k b) (ι : Type)
        (A' : ControlledPacketTests F b (polyPreparedPlan A evalMap p D R).working ι),
        A'.Covers (polyPreparedPlan A evalMap p D R).comparisons →
        polyFamilyRooms A evalMap p D R ι A' →
        ∀ E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i),
          FlagPacketResponse A' E,
      (∀ R ι A' h hr E t ht, ((resp R ι A' h hr E).bounds.transition t ht).truncation =
        (polyPreparedPlan A evalMap p D R).truncation t ht) ∧
      (∀ R ι A' h hr E l sign j t ht matchAt,
        ((resp R ι A' h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
          (polyPreparedPlan A evalMap p D R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ R ι A' h hr E (L : PacketRequest m n k b), L.GrowthExtension R →
        PacketLabelGrowth (resp R ι A' h hr E).family (resp R ι A' h hr E).evaluation L
          (polyGrowthTransport (polySourceTuple A evalMap) p L
            (D.uniform_forward_anchors.growthBound
              ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare L)))) := by
  classical
  refine ⟨polyPlannedResponse A evalMap p D anchor, ?_, ?_, ?_⟩
  · intro R ι A' h hr E t ht
    rfl
  · intro R ι A' h hr E l sign j t ht matchAt
    let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
    let base := polyBaseRequest A evalMap p D R
    let Q := (D.plan base).working
    let A₀ : ControlledPacketTests F b Q ι := polyTestsRetype A'
    let h₀ : A₀.Covers (D.plan base).comparisons := h
    let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
      fun i => polyFlagToBase (S := polySrc A p D R) (Q := Q) (T := A'.test i) (E i)
    let Rsp := D.planned_response base ι A₀ h₀ hr E₀
    let hPO : M.prepare (polyRaised A evalMap p D R) |>.Refines Q := by
      rw [polyRaisedPrep_eq]
      exact (D.plan base).refines
    let hWQ : ((polyRaised A evalMap p D R).overlay Q).Refines Q :=
      PacketRequest.overlay_refines_right ((M.refines _).trans hPO)
    let K : ℝ := D.uniform_forward_anchors.growthBound (polyPrep A evalMap p D R)
    let hG : PacketLabelGrowth Rsp.family Rsp.evaluation
        (M.prepare (polyRaised A evalMap p D R)) K := by
      rw [polyRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight
        (D.planned_growth base ι A₀ h₀ hr E₀ (polyPrep A evalMap p D R)
          (polyPrepared_growthExtension_base A evalMap p D R))
    let hside : M.sideNeed (polyRaised A evalMap p D R) K ≤
        (polyRaised A evalMap p D R).minimumSideWeight := by
      change polySideNeed (polySourceTuple A evalMap) p
        ((polySrc A p D R).raiseSideWeight (polyRaise A evalMap p D R)) K ≤
        ((polySrc A p D R).raiseSideWeight (polyRaise A evalMap p D R)).minimumSideWeight
      rw [polySideNeed_raiseSideWeight]
      exact le_max_right _ _
    let H := Classical.choice
      (polyRawInput_exists (polySourceTuple A evalMap) p hPO ι Rsp.family Rsp.evaluation
        Rsp.bounds K hG hside)
    let B_out := polyDifferentiatedBoundsOfBase A evalMap p hPO ι Rsp.family Rsp.evaluation
      Rsp.bounds H
    dsimp only [polyPlannedResponse]
    change (B_out.background_transition l sign j t ht matchAt).truncation =
      (polyPreparedPlan A evalMap p D R).backgroundTruncation l sign j t ht matchAt
    have h1 : (B_out.background_transition l sign j t ht matchAt).truncation =
        (Rsp.bounds.background_transition l sign j t (hWQ.2.2.2.2.2.2.1 t ht) matchAt).truncation := rfl
    rw [h1, D.planned_background base ι A₀ h₀ hr E₀ l sign j t (hWQ.2.2.2.2.2.2.1 t ht) matchAt]
    exact congrArg (fun hh => (D.plan base).backgroundTruncation l sign j t hh matchAt)
      (Subsingleton.elim _ _)
  · intro R ι A' h hr E L hL
    let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
    let base := polyBaseRequest A evalMap p D R
    let Q := (D.plan base).working
    let A₀ : ControlledPacketTests F b Q ι := polyTestsRetype A'
    let h₀ : A₀.Covers (D.plan base).comparisons := h
    let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
      fun i => polyFlagToBase (S := polySrc A p D R) (Q := Q) (T := A'.test i) (E i)
    let Rsp := D.planned_response base ι A₀ h₀ hr E₀
    let hPO : M.prepare (polyRaised A evalMap p D R) |>.Refines Q := by
      rw [polyRaisedPrep_eq]
      exact (D.plan base).refines
    have hLR : L.GrowthExtension (polyRaised A evalMap p D R) :=
      hL.trans (polyRaised_growthExtension (A := A) (evalMap := evalMap) (p := p) (D := D) R)
    have hprep : (M.prepare L).GrowthExtension base := by
      have h := M.prepare_growthExtension L (polyRaised A evalMap p D R) hLR
      rw [polyRaisedPrep_eq] at h
      exact h
    exact M.growthOfBase ι (polyRaised A evalMap p D R) Q hPO Rsp.family Rsp.evaluation L
      (D.uniform_forward_anchors.growthBound (M.prepare L)) hLR
      (D.planned_growth base ι A₀ h₀ hr E₀ (M.prepare L) hprep)

end Plan

end Hilbert16.PacketCalculus
