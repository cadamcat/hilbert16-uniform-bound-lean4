import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Requests
/-! # Selected families for a finite coupled calculation

The calculation fixes its finite demands. A packet may use larger working
orders, narrower rooms, and later starts to answer them. Earlier joins
belong to the selected paths.
Source: `03-separation.tex:91–112,191–204,1211–1218,1335–1354`;
`04-calculus.tex:34–77,223–231`.
-/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The root and each later demand of one calculation. A sibling can use
the same parent as an earlier sibling. The demands include the numerical
controls of the calculation. Source: `02-flags.tex:282–291,581–619`;
`03-separation.tex:1065–1115,1288–1300,1335–1354`. -/
structure FiniteCalculation (m n k : ℕ) (b : Space n) where
  steps : ℕ
  asked : Fin (steps + 1) → PacketRequest m n k b
  parent : Fin steps → Fin (steps + 1)
  precedes : ∀ i, parent i < i.succ
  later : ∀ i, LaterRequestExtension (asked (parent i)) (asked i.succ)
  wordsKept : ∀ i, (asked (parent i)).retainedJoins.Nonempty →
    (asked i.succ).derivatives = (asked (parent i)).derivatives

/-- Each stipulated request has ordinary slack for the finite items it
reads. The producer chooses any further narrowing required by its answer.
Source: `03-separation.tex:91–112,1337–1343`; `04-calculus.tex:46–77`. -/
def FiniteCalculation.RoomAdmissible (calculation : FiniteCalculation m n k b)
    (C : PacketCore Tag F n b) : Prop :=
  ∀ i, ∃ O : OrdinaryRoom n b, O.smaller ⊆ (calculation.asked i).ordinary.smaller ∧
    O.larger ⊆ (calculation.asked i).ordinary.larger ∧
    OrdinaryRoomFits C (PacketRequest.empty O) (calculation.asked i)

variable {P : ∀ R, PlannedPacketRequest C R}
  {V : PacketAvailability C P} {rate : ℝ}

/-- The common continuation to one working request retains the old path,
lifts and joined contours. The shift pays the additional backstep.
Source: `03-separation.tex:91–112,1065–1115,1335–1354`. -/
structure CalculationStep {R W : PacketRequest m n k b}
    (old : SelectedHistoryFamily V rate R) (next : SelectedHistoryFamily V rate W) : Prop where
  later : LaterRequestExtension R W
  exactStates : next.Exact
  floor : next.StartFloor
  expressions : ExpressionsKept old.family next.family
  clock : ∃ t ∈ next.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor
  phase : UniformHorizontalPhase next.family
  moves : ∃ shift : ℝ, 0 ≤ shift ∧ W.backstep ≤ R.backstep + shift ∧ old.Successor shift next

/-- All the answers use the seed paths. Each node pays the fixed demand at
that node and can carry its own working orders and numerical cut.
Source: `03-separation.tex:91–112,1211–1218,1335–1354`;
`04-calculus.tex:46–77,223–231,540–558`. -/
structure CalculationFamilies (V : PacketAvailability C P) (rate : ℝ)
    (growth : PacketRequest m n k b → ℝ)
    (certified : ∀ R, SelectedHistoryFamily V rate R → Prop)
    (calculation : FiniteCalculation m n k b) where
  working : Fin (calculation.steps + 1) → PacketRequest m n k b
  family : ∀ i, SelectedHistoryFamily V rate (working i)
  pays : ∀ i, PaysFiniteRequest (calculation.asked i) (working i)
  joins : ∀ i, (working i).retainedJoins = (calculation.asked i).retainedJoins
  estimates : ∀ i, (family i).GrowthAt (calculation.asked i) growth
  certifiedFamily : ∀ i, certified (working i) (family i)
  step : ∀ i, CalculationStep (family (calculation.parent i)) (family i.succ)

/-- Read the calculation from an already selected seed. Source:
`03-separation.tex:106–112,1211–1218,1335–1354`. -/
def CalculationRunsFrom (growth : PacketRequest m n k b → ℝ)
    (certified : ∀ R, SelectedHistoryFamily V rate R → Prop)
    (calculation : FiniteCalculation m n k b) {R : PacketRequest m n k b}
    (seed : SelectedHistoryFamily V rate R) : Prop :=
  ∃ run : CalculationFamilies V rate growth certified calculation,
    run.working 0 = R ∧ HEq (run.family 0) seed

/-- An independent ordinary probe through a fixed real value. Source:
`03-separation.tex:78–112,1131–1166`. -/
def CalculationProbeAt (A : PacketRegimeWitness C) {R : PacketRequest m n k b}
    (family : SelectedHistoryFamily V rate R) (t : Space n) : Prop :=
  ∃ (targets : PacketTargets C R) (lead : ℕ → ℝ),
    (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
    (∀ q, (family.family.test q).path.anchor = (family.family.test q).workingAnchor) ∧
    (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
    (∀ q, (family.family.test q).input (((family.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
      fun j => (targets.point q j : ℂ)) ∧
    (∀ q, (family.evaluation q).lift true C.firstBand = targets.lift q) ∧
    (∀ r ε : ℝ, 0 < r → 0 < ε → ∀ᶠ q in atTop, ∀ z : ℂ,
      |z.re - ((family.family.test q).workingAnchor + lead q)| ≤ r → |z.im| ≤ r →
      ‖(family.family.test q).ordinary.value z - (fun j => (t j : ℂ))‖ < ε) ∧
    family.ValueOffsetProfile (fun _ => t) (fun q => (family.family.test q).workingAnchor + lead q) ∧
    ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ q,
      (fun j => targets.point q (Fin.natAdd n j)) = fun j => A.point (index q) (Fin.natAdd n j)

/-- An aimed family passes through a subsequence of targets, in the same
ordinary affine subspace. Source: `03-separation.tex:1131–1166,1288–1300`;
`04-calculus.tex:704–790`. -/
def CalculationAimAt {R : PacketRequest m n k b} (family : SelectedHistoryFamily V rate R)
    (targets : PacketTargets C R) : Prop :=
  ∃ (index : ℕ → ℕ) (lead : ℕ → ℝ), StrictMono index ∧
    (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
    (∀ q, (family.family.test q).path.anchor = (family.family.test q).workingAnchor) ∧
    (∀ q, (family.family.test q).input (((family.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
      fun j => (targets.point (index q) j : ℂ)) ∧
    (∀ q, (family.evaluation q).lift true C.firstBand = targets.lift (index q)) ∧
    family.SlowStrips ∧
    family.SlowValueOffsetProfile (fun q i => targets.point (index q) (Fin.castAdd k i))
      (fun q => (family.family.test q).workingAnchor + lead q)

/-- The probe and aimed supplies carry continuations of their selected
families through the calculation. The compact set is fixed before the
producer chooses its smaller real probe range or the working aimed
request. Source: `03-separation.tex:78–112,1131–1166,1203–1208,1335–1354`;
`04-calculus.tex:34–77,540–558`. -/
structure FiniteCalculationSupply (V : PacketAvailability C P) (rate : ℝ)
    (growth : PacketRequest m n k b → ℝ)
    (certified : ∀ R, SelectedHistoryFamily V rate R → Prop) : Prop where
  probes : ∀ (calculation : FiniteCalculation m n k b),
    calculation.RoomAdmissible C →
    (calculation.asked 0).retainedJoins = ∅ →
    ∀ (A : PacketRegimeWitness C) (d : ℕ) (M : Fin d → Fin n → ℝ)
      (K : Set (ComplexSpace n)), IsCompact K → K ∈ 𝓝 (fun j => (b j : ℂ)) →
    ∃ room : Set (Space n), IsOpen room ∧ b ∈ room ∧
      ∀ t ∈ room, OrdinaryConstraint b M (fun j => (t j : ℂ)) →
      ∃ run : CalculationFamilies V rate growth certified calculation,
        (run.working 0).ordinary.larger ⊆ K ∧ (fun j => (t j : ℂ)) ∈ (run.working 0).ordinary.smaller ∧
        CalculationProbeAt A (run.family 0) t ∧
        (∀ q z, OrdinaryConstraint b M (((run.family 0).family.test q).ordinary.value z))
  aims : ∀ (calculation : FiniteCalculation m n k b),
    calculation.RoomAdmissible C →
    (calculation.asked 0).retainedJoins = ∅ →
    ∀ (d : ℕ) (M : Fin d → Fin n → ℝ) (K : Set (ComplexSpace n)),
    IsCompact K → K ∈ 𝓝 (fun j => (b j : ℂ)) →
    ∃ W : PacketRequest m n k b, PaysFiniteRequest (calculation.asked 0) W ∧
      W.retainedJoins = ∅ ∧ W.ordinary.larger ⊆ K ∧
      ∀ targets : PacketTargets C W,
      (∀ q, OrdinaryConstraint b M (fun j => (targets.point q (Fin.castAdd k j) : ℂ))) →
      ∃ seed : SelectedHistoryFamily V rate W, CalculationAimAt seed targets ∧
        (∀ q z, OrdinaryConstraint b M ((seed.family.test q).ordinary.value z)) ∧
        CalculationRunsFrom growth certified calculation seed

#print axioms FiniteCalculationSupply

end Hilbert16.CleanRoom
