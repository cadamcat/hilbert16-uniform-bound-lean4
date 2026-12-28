import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeAtRoot
import Hilbert16.CleanRoom.Calculus.WindowWorkingSeed
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingResponse
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
/-! # The value of one negative raw on the original working family

The selected starting answer, all donor choices, and the numerical
lead are fixed before the carried family. The lift and the donor
estimates refer to the same original values and marks.
Source: 03-separation.tex:91–112,1211–1299,1335–1392;
04-calculus.tex:46–77,93–122,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 6500000 in
/-- Read the actual raw at an earlier label of a first-negative prefix.
The width of the point lift pays the whole finite advance from the
original working cut to the donor estimate. -/
theorem exists_window_working_negative_values_paired (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (a : P.answers.Answer) (joinless : (P.answers.working a).retainedJoins = ∅)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (p : Fin m) (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (O : OrdinaryRoom n b) (liftFits : O.larger ⊆ near) (side width : ℝ)
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (rootReady : P.answers.PreciseLaterAt a
      (firstLeafRootRequest F (P.answers.working a) (exponentCoordinates m ν))
      (P.answers.working a).maximumJoinEpsilon cap)
    (prepare : ∀ (answer : P.answers.Answer) (j : Fin m), j ≤ p →
      (∀ l ∈ (P.answers.working answer).retainedJoins, l < j) →
      (P.answers.working answer).ordinary.larger ⊆ (P.answers.working a).ordinary.larger →
      ∀ t, t = exponentCoordinates m ν j ∨
        t ∈ earlierChildSet C j (exponentCoordinates m ν) (exponentCoordinates m ν j) →
      ∀ (eps : Fin m → ℝ), (∀ l, 0 < eps l) →
        (∀ l ∈ (P.answers.working answer).retainedJoins, eps l ≤ (P.answers.working answer).maximumJoinEpsilon l) →
      ∀ ε : ℝ, 0 < ε → P.answers.PreciseLaterAt answer
        (childRequestAt C (P.answers.working answer) j (exponentCoordinates m ν) t 1 one_pos)
        eps (fun l => min (cap l) ε))
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    ∃ (lead angle weight decay : ℝ), 0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
        (marks : ι → Bool → Fin m → Tag),
        WindowTrackedPointsAtWithGeometry P O.larger a A marks side width →
      ∀ {W' : PacketRequest m n k b} (B : ControlledPacketTests F b W' ι)
        (E : ∀ i, PacketEvaluation C (B.test i)),
        (∀ i, (A.test i).SameInputs (B.test i)) → (∀ i, marks i = (E i).lift) →
      ∀ (far : RateThreshold m) (sign : Bool),
        (∀ i, ((B.test i).geometry.room sign p).domain ⊆ ((A.test i).geometry.room sign p).domain) →
        (∀ i u, ((B.test i).geometry.room sign p).start < u → ((A.test i).geometry.room sign p).start < u →
          ((B.test i).geometry.room sign p).side u = ((A.test i).geometry.room sign p).side u) →
        (∀ i, (B.test i).admittedRegion far sign p .fringe ⊆
          (E i).domain sign (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)) →
        ∃ (q : ℕ), LabelValueDecayInnerPastPowerFrom B E sign p
          (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)
          angle weight V.power decay ((q : ℝ) + 1) (leafThreshold far q)
          (fun i => (A.test i).workingAnchor - W.backstep) lead := by
  let D := (H).datum regime later targets probes order coherence
  let R := P.answers.working a
  let Seed (S : ControlledHistoryFamily D R) := D.uniform_forward_anchors.certified R S ∧
    ClockValuesAtMost S.family.threshold 0 ∧
    (∀ q, (S.family.test q).geometry.epsilon = R.maximumJoinEpsilon ∧
      (S.family.test q).geometry.sideWeight ≤ side ∧ V.power ≤ (S.family.test q).geometry.sidePower) ∧
    ∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
      WindowTrackedPath V near S.family strip box ∧ box ⊆ O.larger
  obtain ⟨L, θ, weight, decay, θ0, decay0, chosen⟩ :=
    exists_window_working_negative_on_answer_atPower (within := within) later targets probes order coherence
      a joinless positive ν negative p hp c hc O side cap cap0 V.power V.room le_rfl
      rootReady prepare windowService backgrounds
  let reserve := R.backstep + L
  let lead := max 0 (width + 2 * max reserve 0)
  refine ⟨lead, θ, weight, decay, le_max_left _ _, θ0, decay0, ?_⟩
  intro W ι A marks lift W' B E same lifts far sign domains sides covers
  refine labelValueDecayInnerPastPower_of_workingCut_paired Seed A marks B E same lifts far sign p
    (exponentCoordinates m ν) c hp lead L θ weight V.power decay V.room.le domains sides ?_ ?_ covers
  · intro i z room height below past levels
    have sufficient : ∀ᶠ q in atTop,
        (A.test (i q)).workingAnchor - W.backstep + (width + 2 * max reserve 0) ≤ (z q).re :=
      past.mono fun _ h => by dsimp [lead] at h; linarith [le_max_right 0 (width + 2 * max reserve 0)]
    obtain ⟨ψ, S, mono, cert, clock, shape, box, buffer, behind, read⟩ := exists_window_working_seed
      (within := within) later targets probes order coherence a A marks side width liftFits lift
      reserve sign p i z room height below sufficient levels
    exact ⟨ψ, S, mono, ⟨cert, clock, shape, box⟩, buffer, fun q => by
      have h := behind q
      dsimp [reserve] at h ⊢
      linarith, read⟩
  · intro S seed
    refine chosen Seed (fun T tracked => ?_) S seed.1 seed
    obtain ⟨_, _, held⟩ := tracked.1
    obtain ⟨strip, box, trackedPath, fits⟩ := tracked.2.2.2
    exact ⟨tracked.2.1, tracked.2.2.1, strip, box, trackedPath, fits⟩

set_option maxHeartbeats 6500000 in
/-- Read the actual raw at an earlier label of a first-negative prefix.
The width of the point lift pays the whole finite advance from the
original working cut to the donor estimate. -/
theorem exists_window_working_negative_values (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (a : P.answers.Answer) (joinless : (P.answers.working a).retainedJoins = ∅)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (p : Fin m) (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (O : OrdinaryRoom n b) (liftFits : O.larger ⊆ near) (side width : ℝ)
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (rootReady : P.answers.PreciseLaterAt a
      (firstLeafRootRequest F (P.answers.working a) (exponentCoordinates m ν))
      (P.answers.working a).maximumJoinEpsilon cap)
    (prepare : ∀ (answer : P.answers.Answer) (j : Fin m), j ≤ p →
      (∀ l ∈ (P.answers.working answer).retainedJoins, l < j) →
      (P.answers.working answer).ordinary.larger ⊆ (P.answers.working a).ordinary.larger →
      ∀ t, t = exponentCoordinates m ν j ∨
        t ∈ earlierChildSet C j (exponentCoordinates m ν) (exponentCoordinates m ν j) →
      ∀ (eps : Fin m → ℝ), (∀ l, 0 < eps l) →
        (∀ l ∈ (P.answers.working answer).retainedJoins, eps l ≤ (P.answers.working answer).maximumJoinEpsilon l) →
      ∀ ε : ℝ, 0 < ε → P.answers.PreciseLaterAt answer
        (childRequestAt C (P.answers.working answer) j (exponentCoordinates m ν) t 1 one_pos)
        eps (fun l => min (cap l) ε))
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    ∃ (lead angle weight decay : ℝ), 0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
        (E : ∀ i, PacketEvaluation C (A.test i)),
        WindowTrackedPointsAtWithGeometry P O.larger a A (fun i => (E i).lift) side width →
      ∀ (far : RateThreshold m) (sign : Bool),
        (∀ i, (A.test i).admittedRegion far sign p .fringe ⊆
          (E i).domain sign (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)) →
        ∃ (q : ℕ), LabelValueDecayInnerPastPower A E sign p
          (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)
          angle weight V.power decay ((q : ℝ) + 1) (leafThreshold far q) lead := by
  obtain ⟨lead, angle, weight, decay, lead0, angle0, decay0, serve⟩ :=
    exists_window_working_negative_values_paired (within := within) later targets probes order coherence a joinless
      positive ν negative p hp c hc O liftFits side width cap cap0 rootReady prepare windowService backgrounds
  refine ⟨lead, angle, weight, decay, lead0, angle0, decay0, ?_⟩
  intro W ι A E lift far sign covers
  exact serve A (fun i => (E i).lift) lift A E (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ => rfl) far sign (fun _ => Set.Subset.rfl) (fun _ _ _ _ => rfl) covers

#print axioms exists_window_working_negative_values_paired
#print axioms exists_window_working_negative_values

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
