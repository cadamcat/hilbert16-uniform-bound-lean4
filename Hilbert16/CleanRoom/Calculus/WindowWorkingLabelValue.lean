import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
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
/-! # The value of one negative raw on the original working family

The selected starting answer, all donor choices, and the numerical
lead are fixed before the carried family. The lift and the donor
estimates refer to the same original values and marks.
Source: 03-separation.tex:91–112,1211–1299,1335–1392;
04-calculus.tex:46–77,93–122,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Read one fixed raw on any family within the chosen room and controls. -/
def WindowNegativeLabelValues (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
    (lead angle weight power decay : ℝ) (sign : Bool) (p : Fin m) (α : Space (p.val + 1))
    (carrier : FamilyCarrier C) : Prop :=
  ∀ (W : PacketRequest m n k b), jets ≤ W.jetOrder → jets ≤ W.taylorOrder →
    side ≤ W.minimumSideWeight → (∀ j, W.maximumJoinEpsilon j ≤ ceil j) → W.ordinary.larger ⊆ U →
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (controls : FamilyControls m), A.WithinWindowControls controls → carrier.Carries A →
    (∀ i, (E i).lift = mark (A.test i).path.freeLog) → ∀ far : RateThreshold m,
    (∀ i, (A.test i).admittedRegion far sign p .fringe ⊆
      (E i).domain sign ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩) →
    ∃ q : ℕ, LabelValueDecayInnerPastPower A E sign p ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩
      angle weight power decay ((q : ℝ) + 1) (leafThreshold far q) lead

/-- Read the raw on the response at points past the seed's physical cut. -/
def WindowNegativeLabelValuesFromWhere (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
    (lead angle weight power decay : ℝ) (sign : Bool) (p : Fin m) (α : Space (p.val + 1))
    (admission : ∀ {W : PacketRequest m n k b} {ι : Type},
      ControlledPacketTests F b W ι → (ι → Bool → Fin m → Tag) → Prop) : Prop :=
  ∀ (W : PacketRequest m n k b), jets ≤ W.jetOrder → jets ≤ W.taylorOrder →
    side ≤ W.minimumSideWeight → (∀ j, W.maximumJoinEpsilon j ≤ ceil j) → W.ordinary.larger ⊆ U →
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (controls : FamilyControls m), A.WithinWindowControls controls → admission A marks →
    (∀ i, marks i = mark (A.test i).path.freeLog) →
  ∀ {W' : PacketRequest m n k b} (B : ControlledPacketTests F b W' ι)
    (E : ∀ i, PacketEvaluation C (B.test i)),
    (∀ i, (A.test i).SameInputs (B.test i)) → (∀ i, marks i = (E i).lift) →
    (∀ i, ((B.test i).geometry.room sign p).domain ⊆ ((A.test i).geometry.room sign p).domain) →
    (∀ i u, ((B.test i).geometry.room sign p).start < u → ((A.test i).geometry.room sign p).start < u →
      ((B.test i).geometry.room sign p).side u = ((A.test i).geometry.room sign p).side u) →
    ∀ far : RateThreshold m,
    (∀ i, (B.test i).admittedRegion far sign p .fringe ⊆
      (E i).domain sign ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩) →
    ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom B E sign p ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩
      angle weight power decay ((q : ℝ) + 1) (leafThreshold far q) (fun i => (A.test i).workingAnchor - W.backstep) lead

/-- Read the raw on the response at points past the seed's physical cut. -/
def WindowNegativeLabelValuesFrom (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
    (lead angle weight power decay : ℝ) (sign : Bool) (p : Fin m) (α : Space (p.val + 1))
    (carrier : FamilyCarrier C) : Prop :=
  WindowNegativeLabelValuesFromWhere mark U jets side ceil lead angle weight power decay sign p α
    (C := C) (fun {_ _} A _ => carrier.Carries A)

end Hilbert16.CleanRoom.Cleanup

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
theorem exists_window_working_label_values (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (a : P.answers.Answer) (joinless : (P.answers.working a).retainedJoins = ∅)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (coefficients : prefixCoefficients (exponentCoordinates m ν) p = Fin.init α)
    (hc : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (O : OrdinaryRoom n b) (liftFits : O.larger ⊆ near)
    (liftThrough : WindowTrackedLiftThroughWithGeometry P O.larger a)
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
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      WindowNegativeLabelValues V.mark U jets side ceil lead angle weight V.power decay sign p α V.carrier := by
  obtain ⟨jets, side, ceil, width, ceil0, lift⟩ := liftThrough
  obtain ⟨lead, angle, weight, decay, lead0, angle0, decay0, serve⟩ :=
    exists_window_working_negative_values (within := within) later targets probes order coherence a joinless
      positive ν negative p hp (α (Fin.last p.val)) hc O liftFits side width cap cap0 rootReady prepare windowService backgrounds
  let U := (P.answers.working a).ordinary.smaller
  refine ⟨U, jets, side, ceil, lead, angle, weight, decay,
    (P.answers.working a).ordinary.smaller_open, (P.answers.working a).ordinary.contains_germ, ceil0,
    lead0, angle0, decay0, ?_⟩
  intro W jet taylor wside angles fits ι A E controls admitted carried marks far covers
  have pointLift := lift W jet taylor wside angles fits ι A (fun i => (E i).lift) controls admitted carried marks
  simpa only [coefficients, child_init_last] using serve A E pointLift far sign (by rwa [coefficients, child_init_last])

set_option maxHeartbeats 6500000 in
/-- Read the actual raw at an earlier label of a first-negative prefix.
The width of the point lift pays the whole finite advance from the
original working cut to the donor estimate. -/
theorem exists_window_working_label_values_from (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (a : P.answers.Answer) (joinless : (P.answers.working a).retainedJoins = ∅)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (coefficients : prefixCoefficients (exponentCoordinates m ν) p = Fin.init α)
    (hc : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (O : OrdinaryRoom n b) (liftFits : O.larger ⊆ near)
    (liftThrough : WindowTrackedLiftThroughWithGeometry P O.larger a)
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
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      WindowNegativeLabelValuesFrom V.mark U jets side ceil lead angle weight V.power decay sign p α V.carrier := by
  obtain ⟨jets, side, ceil, width, ceil0, lift⟩ := liftThrough
  obtain ⟨lead, angle, weight, decay, lead0, angle0, decay0, serve⟩ :=
    exists_window_working_negative_values_paired (within := within) later targets probes order coherence a joinless
      positive ν negative p hp (α (Fin.last p.val)) hc O liftFits side width cap cap0 rootReady prepare windowService backgrounds
  let U := (P.answers.working a).ordinary.smaller
  refine ⟨U, jets, side, ceil, lead, angle, weight, decay,
    (P.answers.working a).ordinary.smaller_open, (P.answers.working a).ordinary.contains_germ, ceil0,
    lead0, angle0, decay0, ?_⟩
  intro W jet taylor wside angles fits ι A marks controls admitted carried marked W' B E same lifts domains sides far covers
  have pointLift := lift W jet taylor wside angles fits ι A marks controls admitted carried marked
  simpa only [coefficients, child_init_last] using
    serve A marks pointLift B E same lifts far sign domains sides (by rwa [coefficients, child_init_last])

#print axioms exists_window_working_label_values
#print axioms exists_window_working_label_values_from

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
