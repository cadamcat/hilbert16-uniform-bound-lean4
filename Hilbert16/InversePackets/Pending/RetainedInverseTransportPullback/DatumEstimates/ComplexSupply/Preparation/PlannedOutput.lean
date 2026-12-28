import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.InterpolationReady
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Finite input preparation for the planned output angular controls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The input pays the actual fixed output plan's numerical controls of an
angular geometry, including unretained join bounds, orders and the backstep
(`PlannedOutputControls`). Ordinary coefficient domains are prepared separately.
Source: 03-separation.tex:91–112,147–148; 04-calculus.tex:223–231,695–731. -/
abbrev plannedOutputAngularControls {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q : PacketRequest m n k b) : Prop :=
  PlannedOutputControls D R Q

/-- Readiness for interpolation in the angular rooms of the fixed output plan.
Source: 04-calculus.tex:223–231,695–731,773–786. -/
def plannedComplexInterpolationReady {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q : PacketRequest m n k b) : Prop :=
  complexInterpolationReady D R Q ∧ plannedOutputAngularControls D R Q

/-- The input of a fixed output: the request with the numerical controls of its plan, and orders raised to those of the
plan, the coherence order and a given number. Source: 03-separation.tex:91–112; 04-calculus.tex:223–231,695–731. -/
def plannedInterpolationRequest {C : PacketCore Tag F n b} (D : PacketData C) (R : PacketRequest m n k b) (N : ℕ) :
    PacketRequest m n k b :=
  let P := (D.plan R).working
  { R with
    minimumSideWeight := P.minimumSideWeight
    minimumSideWeight_positive := P.minimumSideWeight_positive
    maximumJoinEpsilon := P.maximumJoinEpsilon
    maximumJoinEpsilon_positive := P.maximumJoinEpsilon_positive
    angularBufferPowers := P.angularBufferPowers
    safeIntervalLength := P.safeIntervalLength
    safeIntervalLength_positive := P.safeIntervalLength_positive
    collarWindowConstant := P.collarWindowConstant
    collarWindowConstant_positive := P.collarWindowConstant_positive
    backstep := P.backstep
    backstep_positive := P.backstep_positive
    jetOrder := max (max R.jetOrder P.jetOrder) (max D.coherenceOrder N)
    taylorOrder := max (max R.taylorOrder P.taylorOrder)
      (max (max D.coherenceOrder 1 + 2) (N + 2)) }

/-- The input of a fixed output is ready for interpolation in the angular rooms of its plan, with the given orders, the
room and the requirements of the output. Source: 03-separation.tex:91–112; 04-calculus.tex:223–231,695–731. -/
theorem plannedInterpolationRequest_ready {C : PacketCore Tag F n b}
    (D : PacketData C) (R : PacketRequest m n k b) (N : ℕ) :
    plannedComplexInterpolationReady D R (plannedInterpolationRequest D R N) ∧
      N ≤ (plannedInterpolationRequest D R N).jetOrder ∧ N + 2 ≤ (plannedInterpolationRequest D R N).taylorOrder ∧
      (plannedInterpolationRequest D R N).ordinary = R.ordinary ∧
      (plannedInterpolationRequest D R N).ordinaryDomainRequirements = R.ordinaryDomainRequirements := by
  let Q : PacketRequest m n k b := plannedInterpolationRequest D R N
  have href : R.Refines Q :=
    ⟨subset_rfl, subset_rfl, subset_rfl, (fun _ h => h),
      (D.plan R).refines.2.2.2.2.1, (D.plan R).refines.2.2.2.2.2.1,
      (fun _ h => h), subset_rfl, (Nat.le_max_left _ _).trans (Nat.le_max_left _ _),
      (Nat.le_max_left _ _).trans (Nat.le_max_left _ _),
      (D.plan R).refines.2.2.2.2.2.2.2.2.2.2.1, subset_rfl, subset_rfl, (fun _ h => h)⟩
  have hready : complexInterpolationReady D R Q := by
    refine ⟨⟨href, rfl, (D.plan R).buffer_requests, (D.plan R).safe_interval,
      (D.plan R).collar_window, ?_⟩, ?_⟩
    · exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
    · exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  exact ⟨⟨hready, le_rfl, (fun _ => le_rfl), (fun _ h => h), le_rfl, le_rfl,
      (Nat.le_max_right _ _).trans (Nat.le_max_left _ _),
      (Nat.le_max_right _ _).trans (Nat.le_max_left _ _), le_rfl⟩,
    (Nat.le_max_right _ _).trans (Nat.le_max_right _ _),
    (Nat.le_max_right _ _).trans (Nat.le_max_right _ _), rfl, rfl⟩

/-- The fixed output plan supplies its numerical angular controls before the
input family. Paying them adds no ordinary domain requirement.
Source: 03-separation.tex:91–112; 04-calculus.tex:223–231,695–731. -/
theorem plannedComplexInterpolationReady_exists {C : PacketCore Tag F n b}
    (D : PacketData C) (R : PacketRequest m n k b) (N : ℕ) :
    ∃ Q : PacketRequest m n k b, plannedComplexInterpolationReady D R Q ∧
      N ≤ Q.jetOrder ∧ N + 2 ≤ Q.taylorOrder ∧
      Q.ordinary = R.ordinary ∧
      Q.ordinaryDomainRequirements = R.ordinaryDomainRequirements :=
  ⟨_, plannedInterpolationRequest_ready D R N⟩

/-- The input of the working request of a fixed output's plan is ready for interpolation in the angular rooms of the
plan and retains every item of it. Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,223–231. -/
theorem plannedInterpolationRequest_retaining {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) (N : ℕ) :
    plannedComplexInterpolationReady D R (plannedInterpolationRequest D (D.plan R).working N) ∧
      (D.plan R).working.Refines (plannedInterpolationRequest D (D.plan R).working N) ∧
      N ≤ (plannedInterpolationRequest D (D.plan R).working N).jetOrder ∧
      N + 2 ≤ (plannedInterpolationRequest D (D.plan R).working N).taylorOrder := by
  let W := (D.plan R).working
  let Q := plannedInterpolationRequest D W N
  obtain ⟨hQ, hjet, htaylor, _, _⟩ := plannedInterpolationRequest_ready D W N
  obtain ⟨⟨⟨refines, joins, buffers, safe, collar, order⟩, taylor⟩, _⟩ := hQ
  have hR : complexSupplyReady D R Q :=
    ⟨(D.plan R).refines.trans refines, joins.trans (D.availability.initial_joins R),
      fun p hp => buffers p ((D.plan R).buffer_requests p hp),
      safe.trans (D.plan R).safe_interval, (D.plan R).collar_window.trans collar, order⟩
  have angular : plannedOutputAngularControls D R Q := by
    obtain ⟨_, _, _, _, weight, epsilon, _, _, jets, taylors, backstep, _, _, _⟩ := refines
    exact ⟨weight, epsilon, buffers, safe, collar, jets, taylors, backstep⟩
  exact ⟨⟨⟨hR, taylor⟩, angular⟩, refines, hjet, htaylor⟩

/-- The input preparation can retain all items in the fixed output plan.
Preparing from its working request includes its coefficient domains and
ordinary room as well as its angular and Taylor controls.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,223–231. -/
theorem plannedComplexInterpolationReady_retaining_output_exists
    {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) (N : ℕ) :
    ∃ Q : PacketRequest m n k b, plannedComplexInterpolationReady D R Q ∧
      (D.plan R).working.Refines Q ∧
      N ≤ Q.jetOrder ∧ N + 2 ≤ Q.taylorOrder :=
  ⟨_, plannedInterpolationRequest_retaining D R N⟩

#print axioms plannedInterpolationRequest_ready
#print axioms plannedInterpolationRequest_retaining
#print axioms plannedComplexInterpolationReady_retaining_output_exists

/-- The input plan retains every item in the fixed output plan.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,223–231. -/
theorem plannedComplexInterpolationReady_refining_output_exists
    {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) (N : ℕ) :
    ∃ Q : PacketRequest m n k b, plannedComplexInterpolationReady D R Q ∧
      (D.plan R).working.Refines (D.plan Q).working ∧
      N ≤ Q.jetOrder ∧ N + 2 ≤ Q.taylorOrder := by
  obtain ⟨Q, ready, refines, jets, taylor⟩ :=
    plannedComplexInterpolationReady_retaining_output_exists D R N
  exact ⟨Q, ready, refines.trans (D.plan Q).refines, jets, taylor⟩

#print axioms plannedComplexInterpolationReady_refining_output_exists

/-- Further input preparation preserves the comparison with the fixed output.
Source: 03-separation.tex:106–112; 04-calculus.tex:227–231. -/
theorem plannedComplexInterpolationReady_enlarge {C : PacketCore Tag F n b}
    (D : PacketData C) (R Q Q' : PacketRequest m n k b)
    (h : plannedComplexInterpolationReady D R Q) (href : Q.Refines Q')
    (hjoins : Q'.retainedJoins = Q.retainedJoins)
    (hbuffers : ∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers)
    (hsafe : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (hcollar : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    plannedComplexInterpolationReady D R Q' := by
  rcases h with ⟨hready, hside, heps, hbuf, hsafe', hcollar', hjet, htaylor, hback⟩
  exact ⟨complexInterpolationReady_enlarge D R Q Q' hready href hjoins hbuffers hsafe hcollar,
    hside.trans href.2.2.2.2.1, fun j => (href.2.2.2.2.2.1 j).trans (heps j),
    fun p hp => hbuffers p (hbuf p hp), hsafe.trans hsafe', hcollar'.trans hcollar,
    hjet.trans href.2.2.2.2.2.2.2.2.1, htaylor.trans href.2.2.2.2.2.2.2.2.2.1,
    hback.trans href.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Ordinary room narrowing is compatible with the already paid planned
angular controls. All choices precede the controlled family.
Source: 03-separation.tex:91–112; 04-calculus.tex:223–231,695–731. -/
theorem plannedComplexInterpolationReady_request_inside_room {C : PacketCore Tag F n b}
    (D : PacketData C) (R : PacketRequest m n k b) (O : OrdinaryRoom n b) (N : ℕ) :
    ∃ Q : PacketRequest m n k b, plannedComplexInterpolationReady D R Q ∧
      N ≤ Q.jetOrder ∧ N + 2 ≤ Q.taylorOrder ∧
      Q.ordinaryDomainRequirements = R.ordinaryDomainRequirements ∧
      Q.ordinary.larger ⊆ O.smaller := by
  obtain ⟨Q, hQ, hjet, htaylor, _, hrequirements⟩ :=
    plannedComplexInterpolationReady_exists D R N
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp O.smaller_open _ O.contains_germ
  let Q' := requestWithRoom Q (ballRoom Q.ordinary (ε / 3) (by positivity))
  have href : Q.Refines Q' :=
    ⟨subset_rfl, subset_rfl, subset_rfl, (fun _ h => h), le_rfl, (fun _ => le_rfl),
      (fun _ h => h), subset_rfl, le_rfl, le_rfl, le_rfl,
      (fun _ h => h.1), (fun _ h => h.1), (fun _ h => h)⟩
  refine ⟨Q', plannedComplexInterpolationReady_enlarge D R Q Q' hQ href rfl
    (fun _ h => h) le_rfl le_rfl, hjet, htaylor, hrequirements, ?_⟩
  intro x hx
  exact hball (Metric.ball_subset_ball (by linarith : 2 * (ε / 3) ≤ ε) hx.2)

/-- Ordinary room narrowing is compatible with the already paid planned
angular controls. All choices precede the controlled family.
Source: 03-separation.tex:91–112; 04-calculus.tex:223–231,695–731. -/
theorem plannedComplexInterpolationReady_inside_room {C : PacketCore Tag F n b}
    (D : PacketData C) (R : PacketRequest m n k b) (O : OrdinaryRoom n b) (N : ℕ) :
    ∃ Q : PacketRequest m n k b, plannedComplexInterpolationReady D R Q ∧
      N ≤ Q.jetOrder ∧ N + 2 ≤ Q.taylorOrder ∧
      Q.ordinaryDomainRequirements = R.ordinaryDomainRequirements ∧
      (D.plan Q).working.ordinary.larger ⊆ O.smaller := by
  obtain ⟨Q, hQ, hjet, htaylor, hrequirements, hroom⟩ :=
    plannedComplexInterpolationReady_request_inside_room D R O N
  exact ⟨Q, hQ, hjet, htaylor, hrequirements,
    Subset.trans (D.plan Q).refines.2.2.2.2.2.2.2.2.2.2.2.2.1 hroom⟩

/-- An input request pays the output's full working plan before applying
its own plan. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,223–231. -/
def plannedComplexRetargetingReady {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q : PacketRequest m n k b) : Prop :=
  plannedComplexInterpolationReady D R Q ∧ (D.plan R).working.Refines Q

/-- The fixed output's complete working plan can be paid before testing.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,223–231. -/
theorem plannedComplexRetargetingReady_exists {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) :
    ∃ Q : PacketRequest m n k b, plannedComplexRetargetingReady D R Q := by
  obtain ⟨Q, ready, refines, _⟩ := plannedComplexInterpolationReady_retaining_output_exists D R 0
  exact ⟨Q, ready, refines⟩

/-- Additional input requirements preserve the paid working plan.
Source: 03-separation.tex:106–112; 04-calculus.tex:227–231. -/
theorem plannedComplexRetargetingReady_enlarge {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q Q' : PacketRequest m n k b)
    (h : plannedComplexRetargetingReady D R Q) (refines : Q.Refines Q')
    (joins : Q'.retainedJoins = Q.retainedJoins)
    (buffers : ∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers)
    (safe : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (collar : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    plannedComplexRetargetingReady D R Q' :=
  ⟨plannedComplexInterpolationReady_enlarge D R Q Q' h.1 refines joins buffers safe collar,
    h.2.trans refines⟩

/-- The original finite tests can be weakened to the output working
request. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,223–231. -/
theorem plannedComplexRetargetingReady_working_refines {C : PacketCore Tag F n b}
    (D : PacketData C) {R Q : PacketRequest m n k b}
    (h : plannedComplexRetargetingReady D R Q) :
    (D.plan R).working.Refines (D.plan Q).working :=
  h.2.trans (D.plan Q).refines

/-- An original input test already satisfies the fixed planned output's
side-weight and join bounds, including every unretained join.
Source: 04-calculus.tex:223–231,695–731. -/
theorem plannedComplexInterpolationReady_input_guards {C : PacketCore Tag F n b}
    (D : PacketData C) (R Q : PacketRequest m n k b)
    (h : plannedComplexInterpolationReady D R Q)
    (T : PacketTest F n b (D.plan Q).working) :
    (D.plan R).working.minimumSideWeight ≤ T.geometry.sideWeight ∧
      ∀ j, T.geometry.epsilon j ≤ (D.plan R).working.maximumJoinEpsilon j := by
  exact ⟨(h.2.1.trans (D.plan Q).refines.2.2.2.2.1).trans T.side_weight_guard,
    fun j => ((T.join_epsilon_guard j).trans
      ((D.plan Q).refines.2.2.2.2.2.1 j)).trans (h.2.2.1 j)⟩

/-- Fixed jet and Taylor floors suffice after paying the actual planned
output angular controls. The planned controls remain a separate requirement;
finite orders alone do not impose bounds at unretained joins.
Source: 04-calculus.tex:223–231,695–731. -/
theorem plannedComplexInterpolationReady_finite_orders {C : PacketCore Tag F n b}
    (D : PacketData C) :
    ∃ jet taylor : ℕ, ∀ R Q : PacketRequest m n k b,
      R.Refines Q → Q.retainedJoins = R.retainedJoins →
      (∀ p ∈ R.angularBufferPowers, p ∈ Q.angularBufferPowers) →
      Q.safeIntervalLength ≤ R.safeIntervalLength →
      R.collarWindowConstant ≤ Q.collarWindowConstant →
      plannedOutputAngularControls D R Q →
      jet ≤ Q.jetOrder → taylor ≤ Q.taylorOrder →
      plannedComplexInterpolationReady D R Q := by
  exact ⟨D.coherenceOrder, max D.coherenceOrder 1 + 2,
    fun _ _ href hjoins hbuffers hsafe hcollar hplanned hjet htaylor =>
      ⟨⟨⟨href, hjoins, hbuffers, hsafe, hcollar, hjet⟩, htaylor⟩, hplanned⟩⟩

end Hilbert16.InversePackets.DatumEstimates
