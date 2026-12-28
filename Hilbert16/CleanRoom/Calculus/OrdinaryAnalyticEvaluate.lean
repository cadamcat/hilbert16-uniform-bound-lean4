import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PacketCalculus.OutputEstimatesPendingRooms
/-! # Forward evaluation of an analytic function of the ordinary coordinates

A request is prepared as for an ordinary coordinate, with its ordinary room cut to the ball of the radius of the
function (`OrdinaryAnalytic.Datum.prepare`), so that every room of a prepared test has its ordinary values in the
domain of the function. An evaluation of the frame along a test gives the evaluation of the function with the same
lifts, backgrounds, logarithms, background raws and cutoffs; the raw domains are cut to the rooms of the test, and the
raw jets are those of the function of the ordinary part (`OrdinaryAnalytic.Datum.evaluation`).
Source: `04-calculus.tex:46–77,93–127,210–285`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Requests

theorem refines_ordinary' {L R : PacketRequest m n k b} (h : L.Refines R) :
    R.ordinary.smaller ⊆ L.ordinary.smaller ∧ R.ordinary.larger ⊆ L.ordinary.larger := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hsmall, hlarge, _⟩
  exact ⟨hsmall, hlarge⟩

end Requests

namespace Datum

variable (L : Datum n b)

/-- The prepared request: the request with the transition uses of the constant tree, on the ordinary room cut to the
ball of the radius of the function. -/
def prepare (R : PacketRequest m n k b) : PacketRequest m n k b :=
  requestWithRoom (coordinateSource R) (ballRoom R.ordinary L.radius L.radius_pos)

theorem prepare_refines (R : PacketRequest m n k b) : R.Refines (L.prepare R) :=
  refines_requestWithRoom (coordinateSource_refines R) R.ordinary (ballRoom R.ordinary L.radius L.radius_pos)
    Set.inter_subset_left Set.inter_subset_left

theorem prepare_mono {R S : PacketRequest m n k b} (h : R.Refines S) : (L.prepare R).Refines (L.prepare S) :=
  refines_requestWithRoom (coordinateSource_mono h) (ballRoom R.ordinary L.radius L.radius_pos)
    (ballRoom S.ordinary L.radius L.radius_pos)
    (fun _ hz => ⟨(refines_ordinary' h).1 hz.1, hz.2⟩) (fun _ hz => ⟨(refines_ordinary' h).2 hz.1, hz.2⟩)

theorem prepare_controlsSame (R : PacketRequest m n k b) : (L.prepare R).ControlsSame R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prepare_growthExtension (R S : PacketRequest m n k b) (h : R.GrowthExtension S) :
    (L.prepare R).GrowthExtension (L.prepare S) :=
  ⟨L.prepare_mono h.refines, h.retainedJoins, h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder,
    h.taylorOrder, h.backstep, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant⟩

theorem prepare_raiseSideWeight (R : PacketRequest m n k b) (W : ℝ) :
    L.prepare (R.raiseSideWeight W) = (L.prepare R).raiseSideWeight W := rfl

/-- The larger room of a prepared request lies in the domain of the function. -/
theorem prepare_larger (R : PacketRequest m n k b) : (L.prepare R).ordinary.larger ⊆ L.domain :=
  fun _ hz => L.ball (Metric.ball_subset_closedBall hz.2)

/-- The larger room of a request refined by a prepared request lies in the domain of the function. -/
theorem prepare_larger_of_refines {R O : PacketRequest m n k b} (hPO : (L.prepare R).Refines O) :
    O.ordinary.larger ⊆ L.domain :=
  (refines_ordinary' hPO).2.trans (L.prepare_larger R)

end Datum

/-- The union of the rooms of a test. -/
def rooms {O : PacketRequest m n k b} (T : PacketTest F n b O) : Set ℂ :=
  ⋃ sign, ⋃ j, (T.geometry.room sign j).domain

theorem rooms_open {O : PacketRequest m n k b} (T : PacketTest F n b O) : IsOpen (rooms T) :=
  isOpen_iUnion fun sign => isOpen_iUnion fun j => (T.geometry.room sign j).domain_open

theorem mem_rooms {O : PacketRequest m n k b} {T : PacketTest F n b O} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) : z ∈ rooms T :=
  mem_iUnion₂.mpr ⟨sign, j, hz⟩

theorem mem_rooms_of_weaken {R O : PacketRequest m n k b} {T : PacketTest F n b O} (h : R.Refines O) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ ((T.weaken h).geometry.room sign j).domain) : z ∈ rooms T :=
  mem_rooms (T.weaken_domain_subset h hz)

theorem mainDemand_mem_rooms {R O S : PacketRequest m n k b} {T : PacketTest F n b O} (h : R.Refines O) {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (hd : (T.weaken h).MainDemandAt S sign α z) : z ∈ rooms T := by
  rcases hd with ⟨j, p, -, -, hz⟩ | ⟨v, -, -, -, -, -, hz⟩
  · exact mem_rooms_of_weaken h ((T.weaken h).ownerRegion_subset_domain _ _ _ hz)
  · exact mem_rooms_of_weaken h ((T.weaken h).ownerRegion_subset_domain _ _ _ hz)

theorem ordinaryMap_input {O : PacketRequest m n k b} (T : PacketTest F n b O) (z : ℂ) :
    ordinaryMap n k (T.input z) = T.ordinary.value z := by
  funext i
  simp only [ordinaryMap_apply, PacketTest.input, Fin.append_left]

namespace Datum

variable (L : Datum n b)

/-- On the rooms of a test of a request whose larger room lies in the domain, the input has its ordinary part in the
domain. -/
theorem input_mem_cut {O : PacketRequest m n k b} (hroom : O.ordinary.larger ⊆ L.domain) (T : PacketTest F n b O)
    {z : ℂ} (hz : z ∈ rooms T) : T.input z ∈ L.cut k := by
  obtain ⟨sign, j, hz⟩ := mem_iUnion₂.mp hz
  show ordinaryMap n k (T.input z) ∈ L.domain
  rw [ordinaryMap_input]
  exact hroom (T.room_ordinary_range hz).2

variable (K : PacketCore Tag F n b)

/-- The raw evaluation of the function on the representatives of a raw evaluation of `K`, cut to an open set where
the input has its ordinary part in the domain. -/
def rawEvaluation {sign : Bool} {α : PacketLabel m} {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)} (S : Set ℂ)
    (hS : IsOpen S) (hin : ∀ z ∈ S, input z ∈ L.cut k) (V : LiftedEvaluation (K.raw sign α) D input) :
    LiftedEvaluation (L.raw K sign α) (D ∩ S) input where
  lift := V.lift
  jet := fun word z => complexIndependentJet word (L.leafValue k α) (input z)
  locally_represented := fun z hz => by
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := V.locally_represented z hz.1
    exact ⟨W ∩ S, r, hW.inter hS, ⟨hzW, hz.2⟩, htag,
      fun w hw => ⟨⟨(hrep w ⟨hw.1.1, hw.2.1⟩).1, hin w hw.1.2⟩, fun _ => rfl⟩⟩

variable (inside : ∀ x ∈ K.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain)

/-- The evaluation of the function from an evaluation of `K` along a test of a request whose larger room lies in the
domain: every field of the weakened evaluation except the raws, whose domains are cut to the rooms of the test and
whose jets are those of the function. -/
def evaluation {R O : PacketRequest m n k b} (h : R.Refines O) (hroom : O.ordinary.larger ⊆ L.domain)
    {T : PacketTest F n b O} (E : PacketEvaluation K T) : PacketEvaluation (L.core K inside) (T.weaken h) :=
  let E' := E.weaken h
  { domain := fun sign α => E'.domain sign α ∩ rooms T
    domain_open := fun sign α => (E'.domain_open sign α).inter (rooms_open T)
    raw := fun sign α => L.rawEvaluation K (rooms T) (rooms_open T) (fun z hz => L.input_mem_cut hroom T hz)
      (E'.raw sign α)
    coverageThreshold := E'.coverageThreshold
    coverage_ready := E'.coverage_ready
    requested_band := fun sign j α hl z hz =>
      ⟨E'.requested_band sign j α hl hz,
        mem_rooms_of_weaken h ((T.weaken h).admittedRegion_subset_domain _ _ _ _ hz)⟩
    lift := E'.lift
    root_lifts := E'.root_lifts
    raw_lift := E'.raw_lift
    background := E'.background
    logarithm := E'.logarithm
    background_lift := E'.background_lift
    logarithm_lift := E'.logarithm_lift
    background_identity := E'.background_identity
    logarithm_identity := E'.logarithm_identity
    backgroundRawDomain := E'.backgroundRawDomain
    backgroundRawDomain_open := E'.backgroundRawDomain_open
    backgroundRaw := E'.backgroundRaw
    backgroundRaw_lift := E'.backgroundRaw_lift
    terminalLift := E'.terminalLift
    raw_terminal_lift := E'.raw_terminal_lift
    backgroundRaw_terminal_lift := E'.backgroundRaw_terminal_lift
    background_zero_prefix := E'.background_zero_prefix
    background_zero_value := E'.background_zero_value
    requested_domains := by
      intro u hu hown
      have hE := E'.requested_domains u hu hown
      cases hb : u.backgroundNode with
      | none =>
        rw [hb] at hE
        dsimp only at hE ⊢
        exact fun z hz => ⟨hE hz, mem_rooms_of_weaken h ((T.weaken h).admittedRegion_subset_domain _ _ _ _ hz)⟩
      | some l =>
        rw [hb] at hE
        dsimp only at hE ⊢
        exact hE
    cutoffDomain := E'.cutoffDomain
    cutoff := E'.cutoff }

/-- The evaluation of the function covers what the evaluation of `K` covers. -/
theorem evaluation_coverAt {R O : PacketRequest m n k b} (h : R.Refines O) (hroom : O.ordinary.larger ⊆ L.domain)
    {T : PacketTest F n b O} (E : PacketEvaluation K T) {z : ℂ} (covered : T.CoverAt E.domain E.backgroundRawDomain z) :
    (T.weaken h).CoverAt (L.evaluation K inside h hroom E).domain
      (L.evaluation K inside h hroom E).backgroundRawDomain z := by
  have weak := covered.weaken h
  exact ⟨fun sign α hd => ⟨weak.1 sign α hd, mainDemand_mem_rooms h hd⟩, weak.2⟩

/-- The forward evaluation of the function on tests of requests refined by the preparation. -/
def overlayEvaluate : PreparedOverlayEvaluate K (L.core K inside) L.prepare L.prepare_refines :=
  fun R _ hPO _ E => L.evaluation K inside (PacketRequest.overlay_refines_right ((L.prepare_refines R).trans hPO))
    (L.prepare_larger_of_refines hPO) E

theorem overlayEvaluate_coverage :
    PreparedCoverageTransport (C := K) (Q := L.core K inside) L.prepare L.prepare_refines
      (L.overlayEvaluate K inside) :=
  fun _ _ hPO _ E _ covered => L.evaluation_coverAt K inside _ (L.prepare_larger_of_refines hPO) E covered

/-- The forward evaluation of the function on prepared tests. -/
def evaluate (R : PacketRequest m n k b) (T : PacketTest F n b (L.prepare R)) (E : PacketEvaluation K T) :
    PacketEvaluation (L.core K inside) (T.weaken (L.prepare_refines R)) :=
  L.evaluation K inside (L.prepare_refines R) (L.prepare_larger R) E

end Datum

#print axioms Datum.prepare_growthExtension
#print axioms Datum.evaluation
#print axioms Datum.overlayEvaluate_coverage

end Hilbert16.CleanRoom.OrdinaryAnalytic
