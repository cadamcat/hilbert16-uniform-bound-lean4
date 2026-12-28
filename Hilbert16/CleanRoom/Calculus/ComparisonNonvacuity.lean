import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CalculusControls
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
/-!
# The comparison clauses have targets on every member

For every controlled family of a request and every common far threshold, the chart targets
fill a final segment of each member's real ray: the family's and the common rate and gap
inequalities hold eventually, the prescribed backstep is passed, and the member returns
individually to the request's ordinary box. Hence on every admitted family a serving of
the comparison graph puts each member's real ray, from some time on, in the graph room with
the real first-band determination.
Source: `04-calculus.tex:46–77,675–687,847–849`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}

/-- Each member's real ordinary reference lies in the request's box from some time on. -/
theorem ControlledPacketTests.eventually_box {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (i : ι) :
    ∀ᶠ t : ℝ in atTop,
      (fun l => ((A.test i).ordinary.real_reference t l : ℂ)) ∈ W.ordinary.larger := by
  let U : Set (Space n) := {x | (fun l => (x l : ℂ)) ∈ W.ordinary.larger}
  have open_U : IsOpen U := W.ordinary.larger_open.preimage (by fun_prop)
  have germ : b ∈ U := W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ)
  obtain ⟨start, late⟩ := A.individual_return U open_U germ i
  exact eventually_atTop.mpr ⟨start, late⟩

/-- On each member's real ray, the old-room samples eventually meet the chart target tests. -/
theorem ChartTarget.eventually_real {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {far : RateThreshold m} (h : CommonFar A far) (i : ι)
    (oldFree : Set (Space k)) :
    ∀ᶠ t : ℝ in atTop, packetFreeInput (packetRealSourcePath (A.test i) t) ∈ oldFree →
      ChartTarget oldFree A far i (t : ℂ) := by
  filter_upwards [ForwardTarget.eventually_real h i, ControlledPacketTests.eventually_box A i]
    with t target inside old
  exact ⟨target, by simpa using inside, by simpa using old⟩

/-- A serving puts the sufficiently far old-room samples of every real ray in the
graph's real room with the real first-band mark.
Source: `04-calculus.tex:675–687,847–849`. -/
theorem ComparisonFamilyServed.real_eventually {graph : LiftedImplicitGraph system room branch}
    {broadOrder N r : ℕ} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {far : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift}
    {terminal : ι → Bool → graph.Lift} {broadRadius C c : ℝ} {small : ℝ → VanishingModulus}
    (common : CommonFar A far)
    (h : ComparisonFamilyServed graph broadOrder N r A far marks terminal broadRadius C c small)
    (i : ι) (sign : Bool) :
    ∀ᶠ t : ℝ in atTop,
      packetFreeInput (packetRealSourcePath (A.test i) t) ∈ system.context.freeDomain →
      packetRealSourcePath (A.test i) t ∈ graph.realDomain ∧
      marks i sign system.context.firstBand = graph.realLift (packetRealSourcePath (A.test i) t) := by
  filter_upwards [ChartTarget.eventually_real common i system.context.freeDomain] with t target old
  exact ⟨(h.1 i sign t (target old)).1, (h.1 i sign t (target old)).2.1⟩

/-- Each finite demand with its words below a bound and its angles below the ceiling of the accuracy, the order and the
bound has a preparation that serves the sufficiently far old-room samples of its admitted members, with the first-band
mark.
-/
theorem ComparisonGraphWith.real_eventually {graph : LiftedImplicitGraph system room branch}
    {previous broadOrder identify : ℕ} (h : ComparisonGraphWith graph previous broadOrder identify) :
    ∀ accuracy r T : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
    (∀ word ∈ demand.derivatives, word.length ≤ T) → (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
    ∃ (W : PacketRequest m n k b) (N : ℕ),
      ComparisonRequestPrepared graph identify demand W accuracy N r ∧
      ∀ {ι : Type} (A : ControlledPacketTests F b W ι), AdmittedFamily branch A →
        ∃ marks : ι → Bool → Fin m → graph.Lift, ∀ i sign,
          ∀ᶠ t : ℝ in atTop,
            packetFreeInput (packetRealSourcePath (A.test i) t) ∈ system.context.freeDomain →
            packetRealSourcePath (A.test i) t ∈ graph.realDomain ∧
            marks i sign system.context.firstBand =
              graph.realLift (packetRealSourcePath (A.test i) t) := by
  intro accuracy r T
  obtain ⟨marking, marked⟩ := h
  obtain ⟨ceiling, positive, serves⟩ := marked.2.2.2.2.1 accuracy r T
  refine ⟨ceiling, positive, fun demand domains lengths below => ?_⟩
  obtain ⟨W, N, prepared, serve⟩ := serves demand domains lengths below
  refine ⟨W, N, prepared, fun A admitted => ?_⟩
  obtain ⟨far, broadRadius, C, c, small, B, common, _, _, _, served⟩ := serve _ A admitted
  refine ⟨fun i => marking.band (A.test i), fun i sign => ?_⟩
  filter_upwards [served.real_eventually (A := B.actual) common i sign,
    eventually_ge_atTop ((B.actual.test i).workingAnchor - W.backstep)] with t real late
  rw [← B.real_input_eq i late]
  exact real

/-- Positive: every datum supplies, for every request, a nonempty family of its working
request covering its plan (`ℕ`-indexed, from its forward anchor production). -/
theorem PacketData.exists_family {Tag' : Type} {m' n' k' : ℕ} {F' : FlagSignature m' k'}
    {b' : Space n'} {C' : PacketCore Tag' F' n' b'} (D : PacketData C')
    (R : PacketRequest m' n' k' b') :
    ∃ A : ControlledPacketTests F' b' (D.plan R).working ℕ, A.Covers (D.plan R).comparisons := by
  obtain ⟨T⟩ := D.uniform_forward_anchors.targets R
  obtain ⟨I, _⟩ := D.uniform_forward_anchors.produce R T
  exact ⟨I.family, I.comparisons⟩

#print axioms ControlledPacketTests.eventually_box
#print axioms PacketData.exists_family
#print axioms ChartTarget.eventually_real
#print axioms ComparisonFamilyServed.real_eventually
#print axioms ComparisonGraphWith.real_eventually

end Hilbert16.CleanRoom
