import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedZeroPrefixFamily
import Hilbert16.Blueprint.FlagCalculus.Cleanup.PositiveZeroPrefixDerivatives
import Hilbert16.Blueprint.FlagCalculus.Cleanup.RawZeroFringeEstimate
import Hilbert16.Blueprint.FlagCalculus.Cleanup.RawZeroFringeEstimateOn
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketPlan
import Hilbert16.Blueprint.FlagCalculus.Positive.RealOrdinaryPacketLimit
import Hilbert16.Blueprint.FlagCalculus.Positive.UniformPositivePacketBounds
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Separation, cleanup and positive estimates of a packet datum

The angular zero-subtree and leading conclusions, the cleaned transitions
and the positive bounds are estimates of a packet on controlled families.
Below each is asked on the families of the planned requests of the packet
data, in the rooms those data ask, with common Taylor-error bounds at the
working Taylor order: the families on which the data give their own planned
responses, as controlled families are in the source. The complex-point
continuation is asked on such families at every ready request and returns its
interpolation families in the planned rooms of the chosen output request.
The derivative packets of a datum carry data whose rooms are those of the
datum. The plan is that of the data, so the families that
cover its comparisons are the ones the data are used on.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,494–605,663–794.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A special case where the datum decides room membership test by test.
Source: `04-calculus.tex:46–52,128–133`. -/
structure TestwiseRooms (C : PacketCore Tag F n b) (D : PacketData C) where
  room : ∀ R : PacketRequest m n k b, PacketTest F n b (D.plan R).working → Prop
  family_iff : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan R).working ι),
    D.familyRooms R ι A ↔ ∀ i, room R (A.test i)

/-- The angular rooms used by a complex continuation belong to the
entire indexed family of tests. The side parameter can be common to that
family without being common to two different families.
Source: `03-separation.tex:91–112,132–147`, `04-calculus.tex:46–77,663–673`. -/
structure SupplyRooms (C : PacketCore Tag F n b) (D : PacketData C) where
  /-- Joint room conditions on the tests of one working request.
  Source: `04-calculus.tex:34–52,128–133`. -/
  holds : ∀ (R : PacketRequest m n k b) (ι : Type),
    (ι → PacketTest F n b (D.plan R).working) → Prop
  /-- A continuation uses the datum's planned responses on the same family.
  Source: `03-separation.tex:91–100`, `04-calculus.tex:46–77`. -/
  family_of : ∀ R ι (A : ControlledPacketTests F b (D.plan R).working ι),
    holds R ι A.test → D.familyRooms R ι A
  /-- An evaluated family with the datum's earlier admission is in the complex
  continuation rooms, with its own common side.
  Source: `02-flags.tex:305–336,597–617`; `04-calculus.tex:46–77,663–673,780–786`. -/
  selected_angular : ∀ R ι (A : ControlledPacketTests F b (D.plan R).working ι),
    D.Admits R A → (∀ i, PacketFlagEvaluation C (A.test i)) → holds R ι A.test

/-- Room admission reads the tests of one controlled family.
Source: `04-calculus.tex:46–77,128–133`. -/
abbrev SupplyRooms.familyRoom {C : PacketCore Tag F n b} {D : PacketData C}
    (W : SupplyRooms C D) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan R).working ι) : Prop :=
  W.holds R ι A.test

/-- Recover room admission after transporting a family and identifying
each resulting test with the corresponding source test.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,223–241`. -/
theorem SupplyRooms.holds_of_eq {C : PacketCore Tag F n b} {D : PacketData C}
    (W : SupplyRooms C D) {R : PacketRequest m n k b} {ι : Type}
    {T U : ι → PacketTest F n b (D.plan R).working}
    (h : W.holds R ι T) (eq : ∀ i, U i = T i) : W.holds R ι U :=
  (congrArg (W.holds R ι) (funext eq)).mpr h

/-- The responses used for complex continuation have the same plan,
availability, cuts and growth constants. The supply chooses the families
on which continuation is required, including every evaluated angular family.
Source: `03-separation.tex:91–112,132–147`, `04-calculus.tex:46–77,108–122,663–673`. -/
def SupplyRooms.datum {C : PacketCore Tag F n b} {D : PacketData C}
    (W : SupplyRooms C D) : PacketData C :=
  { D with
    familyRooms := W.familyRoom
    planned_response := fun R ι A h hr => D.planned_response R ι A h (W.family_of R ι A hr)
    planned_transition := fun R ι A h hr => D.planned_transition R ι A h (W.family_of R ι A hr)
    planned_background := fun R ι A h hr => D.planned_background R ι A h (W.family_of R ι A hr)
    planned_growth := fun R ι A h hr => D.planned_growth R ι A h (W.family_of R ι A hr)
    familyRooms_angular := W.selected_angular }

/-- A testwise datum admits a whole family exactly when it admits
each member. Source: `04-calculus.tex:46–77,128–133`. -/
def TestwiseRooms.toSupplyRooms {C : PacketCore Tag F n b} {D : PacketData C}
    (W : TestwiseRooms C D) : SupplyRooms C D where
  holds R _ tests := ∀ i, W.room R (tests i)
  family_of R ι A h := (W.family_iff R ι A).mpr h
  selected_angular R ι A admitted E :=
    (W.family_iff R ι A).mp (D.familyRooms_angular R ι A admitted E)

/-- An input request pays the numerical controls that the actual plan of a
fixed output request asks of an angular geometry: the side weight, the join
bound at every join (retained or not), the polynomial buffers, the safe
interval and collar window, the jet and Taylor orders and the backstep.
An input test of such a request then keeps its own angular rooms as rooms of
the planned output: the fixed angular rooms of one finite request, in which
the interpolation is made (04-calculus.tex:46–52,695–713). The output is fixed
first; these are finitely many numbers paid before any family is chosen.
Source: 03-separation.tex:91–112,147–148; 04-calculus.tex:46–52,223–231,695–731. -/
def PlannedOutputControls {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q : PacketRequest m n k b) : Prop :=
  (D.plan R).working.minimumSideWeight ≤ Q.minimumSideWeight ∧
    (∀ j, Q.maximumJoinEpsilon j ≤ (D.plan R).working.maximumJoinEpsilon j) ∧
    (∀ p ∈ (D.plan R).working.angularBufferPowers, p ∈ Q.angularBufferPowers) ∧
    Q.safeIntervalLength ≤ (D.plan R).working.safeIntervalLength ∧
    (D.plan R).working.collarWindowConstant ≤ Q.collarWindowConstant ∧
    (D.plan R).working.jetOrder ≤ Q.jetOrder ∧
    (D.plan R).working.taylorOrder ≤ Q.taylorOrder ∧
    (D.plan R).working.backstep ≤ Q.backstep

/-- Admission of full evaluations by a datum. The predicate can retain a
source evaluation used by a forward construction (a polynomial of packets is
evaluated from a full evaluation of its base), together with what the source
continuation asks of that source (its rooms). Which responses are admitted is
said by the continuation record (`RoomComplexPathSupply.controlled_response`).
Source: 03-separation.tex:78–112; 04-calculus.tex:93–122,223–241,245–313. -/
structure DatumEvaluationRooms (C : PacketCore Tag F n b) (D : PacketData C) where
  accepts : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan R).working ι),
    (∀ i, PacketEvaluation C (A.test i)) → Prop

/-- The same response, with other differentiated bounds on its own narrowed
family and evaluations. Admission, rooms and Taylor control read only the family
and the evaluations, so they are unchanged.
Source: 03-separation.tex:78–105; 04-calculus.tex:108–122. -/
def responseWithBounds {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (B : DifferentiatedPacketBounds O.family O.evaluation) :
    FlagPacketResponse A seed :=
  { O with bounds := B }

/-- The planned response of a datum keeps both planned cut lists of its request.
Source: 03-separation.tex:132–147; 04-calculus.tex:46–77. -/
theorem PacketData.planned_response_cuts {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b (D.plan R).working ι)
    (hcov : A.Covers (D.plan R).comparisons) (hr : D.familyRooms R ι A)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) :
    PlannedCuts (D.plan R) (D.planned_response R ι A hcov hr seed) :=
  ⟨D.planned_transition R ι A hcov hr seed, D.planned_background R ι A hcov hr seed⟩

/-- The continued prefix belongs to the actual paths returned by interpolation.
Source: `03-separation.tex:91–112,1211–1218`, `04-calculus.tex:46–77,795–817`. -/
structure LiftedPrefix {C : PacketCore Tag F n b} {D : PacketData C}
    {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (D.plan Q).working ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {atoms : List (PacketAtom C)}
    {points : ι → ℂ} {K : ComplexPathLiftControl}
    (L : ComplexPacketLiftFamily (D := D) (R := Q) A E atoms points K) : Prop where
  /-- Every continued history has the growth bound for its finite demand.
  Source: `03-separation.tex:91–112,1211–1218`, `04-calculus.tex:46–77,288–310`. -/
  growth : AvailabilityLabelGrowth L.supply D.uniform_forward_anchors.growthBound
  /-- Each sample stays in each incident band of its own test, including
  both domains used at a join. The angular margin is chosen before sampling.
  Source: `04-calculus.tex:128–133,223–241,795–817,847–869`. -/
  bands : ∀ i sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
    points i ∈ ((L.family.test i).geometry.room sign j).domain

/-- A raw label is read in its own signed band or on the prescribed
owning fringe of its predecessor. Terminal coefficients use the ordinary
input independently of the band. Source: `04-calculus.tex:95–109,128–133,
147–153,291–310,689–711,795–817`. -/
def _root_.Hilbert16.Blueprint.PacketTest.RawSampleOccurrence {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (sign : Bool) (level : Fin (m + 1)) (z : ℂ) : Prop :=
  level.val = m ∨ ∃ j : Fin m,
    (j.val = level.val ∧ z ∈ (T.geometry.room sign j).domain) ∨
    (j.val + 1 = level.val ∧ z ∈ T.ownerRegion sign j .fringe)

/-- Main and background raw atoms keep their signed level at a sample.
The other atoms are read on their evaluation domains.
Source: `04-calculus.tex:95–109,141–158,223–241`. -/
def _root_.Hilbert16.Blueprint.PacketAtom.OccursAt {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (a : PacketAtom C) (T : PacketTest F n b R) (z : ℂ) : Prop :=
  match a with
  | .raw sign α | .backgroundRaw _ sign α => T.RawSampleOccurrence sign α.1 z
  | _ => True

/-- The selected occurrence in a narrowed room is also an occurrence
in the original room. Source: `03-separation.tex:91–112,142–147`. -/
theorem _root_.Hilbert16.Blueprint.PacketTest.RawSampleOccurrence.of_weaken
    {R O : PacketRequest m n k b} {T : PacketTest F n b O} (h : R.Refines O)
    {sign : Bool} {level : Fin (m + 1)} {z : ℂ}
    (occurrence : (T.weaken h).RawSampleOccurrence sign level z) :
    T.RawSampleOccurrence sign level z := by
  rcases occurrence with terminal | ⟨j, own | entering⟩
  · exact Or.inl terminal
  · exact Or.inr ⟨j, Or.inl ⟨own.1, T.weaken_domain_subset h own.2⟩⟩
  · exact Or.inr ⟨j, Or.inr ⟨entering.1, T.weaken_fringe_subset h entering.2⟩⟩

/-- Complex-point continuation of the independent-test requirement of a
datum, on the Taylor-controlled families admitted to the continuation.

A request `Q` is ready for `R` when the plan of the datum at `Q` serves `R`;
a ready input is selected for each finite output request before its controlled
family. Its finite orders, coefficient-domain requirements and ordinary room
may depend on that request. Further finite demands can be combined with this
selected input by refinement while retaining the angular controls. No common
order floor over every request, or preservation of an empty coefficient-domain
list, is imposed. A ready input pays the output
plan's controls at every join, retained or not, so each angular room of an
input test is a room of the planned output: the interpolation is made in the
fixed angular rooms of one finite request (04-calculus.tex:46–52,695–713), and
the samples, which lie in those rooms, are admitted by the output. Readiness also survives every
enlargement that keeps the retained joins, the
angular buffers, the safe interval and the collar window, because every finite
request can use a larger working Taylor order and farther or narrower working
domains (04-calculus.tex:227–229; 03-separation.tex:92–95). The output request
is fixed before its ready input preparation and the family. The lifted family is returned at that same output request, with enough
identifying jets. The input preparation can be narrowed into the output's
ordinary room before the family is chosen. Readiness is relative to this
output request; an arbitrary later tightening of its angular controls is not
required to admit the original samples. Each sampled real reference must lie in
the smaller output room; individual return times to smaller rooms are not
assumed uniform. The lifts are asked for the full evaluations the datum
admits (`DatumEvaluationRooms`): for a datum evaluated from another, these keep
the source evaluation its forward map is applied to. Every family in the rooms
with common Taylor control at a ready input has, for every retained
determination, an admitted response in the same rooms with the same Taylor
control (`controlled_response`), so the estimates asked on responses of such
families can use the continuation of the response family. The returned evaluations are again
admitted, and each listed atom keeps its local germ. Interpolation changes the
ordinary input (04-calculus.tex:692–705). Tests on the same free path with the
same complex ordinary target and enough common real jets give the same local
sheet, with agreement local to those lifted determinations
(04-calculus.tex:225–227,239–241). The original family has
common Taylor-error bounds at the working Taylor order (03-separation.tex:
87–89,97–99) and the samples are nonreal points of its angular rooms, the
hypotheses of the interpolation (`original_trial_interpolants_complete`,
04-calculus.tex:694–713). The interpolation is made one scalar component at a
time with the same scalar interpolation matrix (04-calculus.tex:715–745).
Thus the same returned interpolants preserve every real affine constraint
through the ordinary germ, as well as every identically zero coordinate, in
both their complex values and their total real references. The real references
are the restrictions of the selected full-strip interpolants to the real axis.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–52,223–241,663–794.
Uniformity: readiness depends on the request only; the lift control and the
threshold are chosen after the family, its atoms and the returned request,
before the complex points. -/
structure RoomComplexPathSupply (C : PacketCore Tag F n b) (D : PacketData C) where
  /-- The continuation is asked on whole families in the angular rooms.
  Source: `04-calculus.tex:46–77,663–673,780–786`. -/
  rooms : SupplyRooms C D
  evaluations : DatumEvaluationRooms C D
  ready : PacketRequest m n k b → PacketRequest m n k b → Prop
  ready_exists : ∀ R, ∃ Q, ready R Q
  ready_enlarge : ∀ R Q Q', ready R Q → Q.Refines Q' →
    Q'.retainedJoins = Q.retainedJoins →
    (∀ p, p ∈ Q.angularBufferPowers → p ∈ Q'.angularBufferPowers) →
    Q'.safeIntervalLength ≤ Q.safeIntervalLength →
    Q.collarWindowConstant ≤ Q'.collarWindowConstant → ready R Q'
  refines : ∀ R Q, ready R Q → R.Refines (D.plan Q).working
  retained_joins : ∀ R Q, ready R Q → (D.plan Q).working.retainedJoins = R.retainedJoins
  buffer_requests : ∀ R Q, ready R Q → ∀ p, p ∈ R.angularBufferPowers →
    p ∈ (D.plan Q).working.angularBufferPowers
  safe_interval : ∀ R Q, ready R Q →
    (D.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength
  collar_window : ∀ R Q, ready R Q →
    R.collarWindowConstant ≤ (D.plan Q).working.collarWindowConstant
  order : ∀ R Q, ready R Q → D.coherenceOrder ≤ (D.plan Q).working.jetOrder
  planned : ∀ R Q, ready R Q → PlannedOutputControls D R Q
  /-- At a ready input, a family in the rooms with common Taylor control has,
  for every retained determination, a response in the same rooms with the same
  Taylor control whose full evaluation is admitted: the continuation is asked
  on the narrowed family of that response. The whole ordinary test is retained,
  and each working anchor is no earlier than its input anchor. Narrowing domains
  and taking starts farther keeps the family controlled in the same fixed rooms.
  The response keeps the planned receipt of its request, as the datum's own
  planned responses do: the transitions and background transitions use the
  planned truncations, which the request fixes for each budget before the
  family (03-separation.tex:132–147), and the labels grow at the datum's
  request-level constants on every growth extension, which are common to the
  controlled families of the request (03-separation.tex:93–100;
  04-calculus.tex:228–231). The response selects no join of its own: it keeps
  the angles and the good contours of the family at every join, since new
  contour choices do not alter the inner joins already selected
  (03-separation.tex:146–147).
  Source: 03-separation.tex:91–100,132–147; 04-calculus.tex:46–77,108–122,228–231,780–786. -/
  controlled_response : ∀ R Q, ready R Q → ∀ (ι : Type)
    (A : ControlledPacketTests F b (D.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
    A.Covers (D.plan Q).comparisons → rooms.familyRoom Q ι A →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    ∃ response : FlagPacketResponse A seed,
      evaluations.accepts Q ι response.family response.evaluation ∧
      rooms.familyRoom Q ι response.family ∧
      Nonempty (OrdinaryTaylorControl response.family (D.plan Q).working.taylorOrder) ∧
      (∀ i, (response.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (response.family.test i).workingAnchor) ∧
      PlannedCuts (D.plan Q) response ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension Q →
        PacketLabelGrowth response.family response.evaluation L
          (D.uniform_forward_anchors.growthBound L)) ∧
      response.KeepsJoins
  /-- Given a common modulus for positive jets at the samples, choose controls
  before the sample points. Interpolation retains prefix growth on the paths
  and all bands incident at each chosen point.
  Source: `03-separation.tex:91–112,1211–1218`,
  `04-calculus.tex:46–77,288–310,695–713,751–817,847–869`. -/
  lifts : ∀ (R Q : PacketRequest m n k b), ready R Q → ∀ (ι : Type)
    (A : ControlledPacketTests F b (D.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)),
    evaluations.accepts Q ι A E →
    A.Covers (D.plan Q).comparisons → rooms.familyRoom Q ι A →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    ∀ atoms : List (PacketAtom C),
      D.coherenceOrder ≤ (D.plan R).working.jetOrder →
      ∀ μ : VanishingModulus, ∃ K : ComplexPathLiftControl, ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ points : ι → ℂ,
          (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
          (∀ i j a, 0 < a → a ≤ (D.plan Q).working.taylorOrder →
            ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ))
              (points i).re‖ ≤ μ.value (points i).re) →
          (∀ i, H.Ready (A.test i).path (points i).re) →
          (∀ i, points i ∈ (A.test i).ordinary.domain ∧ points i ∈ (A.test i).path.domain) →
          (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
          (∀ i a, a ∈ atoms → a.OccursAt (A.test i) (points i)) →
          (∀ i, (points i).im ≠ 0) →
          (∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain) →
          (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈
            (D.plan R).working.ordinary.smaller) →
            ∃ L : ComplexPacketLiftFamily A E atoms points K,
              L.request = R ∧ rooms.familyRoom L.request ι L.family ∧
              evaluations.accepts L.request ι L.family L.evaluation ∧
              LiftedPrefix L ∧
              (∀ i (j : Fin n), (∀ z, (A.test i).ordinary.value z j = 0) →
                (∀ z, (L.family.test i).ordinary.value z j = 0) ∧
                  (∀ u, (L.family.test i).ordinary.real_reference u j = 0)) ∧
              ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
                (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
                  (∀ z, OrdinaryConstraint b M ((L.family.test i).ordinary.value z)) ∧
                  (∀ u, OrdinaryConstraint b M
                    (fun j => ((L.family.test i).ordinary.real_reference u j : ℂ)))

/-- Read one admitted response, together with its room and Taylor witnesses,
from a continuation at a ready input request. The full seed contributes its
retained flag evaluation to the response.
Source: 03-separation.tex:91–100; 04-calculus.tex:46–77,108–122. -/
def RoomComplexPathSupply.admittedResponse {C : PacketCore Tag F n b} {D : PacketData C}
    (V : RoomComplexPathSupply C D) (R Q : PacketRequest m n k b) (hQ : V.ready R Q)
    (ι : Type) (A : ControlledPacketTests F b (D.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (hcov : A.Covers (D.plan Q).comparisons)
    (hroom : V.rooms.familyRoom Q ι A)
    (hTaylor : OrdinaryTaylorControl A (D.plan Q).working.taylorOrder) :
    { response : PacketResponse A E //
      V.evaluations.accepts Q ι response.family response.evaluation ∧
      V.rooms.familyRoom Q ι response.family ∧
      Nonempty (OrdinaryTaylorControl response.family (D.plan Q).working.taylorOrder) } :=
  let h := V.controlled_response R Q hQ ι A (fun i => (E i).flag) hcov hroom hTaylor
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩

/-- A response that a continuation admits at a request: its full evaluations
are admitted, its family lies in the rooms of the datum, and it keeps common
Taylor control at the working order. These are the properties of the responses
that the continuation supplies (`RoomComplexPathSupply.controlled_response`).
The estimates of a datum are asked on every such response, so that the one
response a continuation supplies carries all of them together with its own
bounds.
Source: 03-separation.tex:91–100; 04-calculus.tex:46–77,108–122. -/
def RoomComplexPathSupply.Admitted {C : PacketCore Tag F n b} {D : PacketData C}
    (V : RoomComplexPathSupply C D) (Q : PacketRequest m n k b) {ι : Type}
    {A : ControlledPacketTests F b (D.plan Q).working ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (response : PacketResponse A E) : Prop :=
  V.evaluations.accepts Q ι response.family response.evaluation ∧
    V.rooms.familyRoom Q ι response.family ∧
    Nonempty (OrdinaryTaylorControl response.family (D.plan Q).working.taylorOrder)

/-- The datum-level consumer uses the continuation's actual readiness,
acceptance, room and Taylor predicates. -/
abbrev DatumPreparedPrefixSeparation {C : PacketCore Tag F n b} {D : PacketData C}
    (V : RoomComplexPathSupply C D) :=
  PreparedPrefixSeparation V.rooms.datum V.ready (fun Q _ _ _ response => V.Admitted Q response)

/-- The angular zero-subtree conclusion of a datum, on every response that its
continuation admits to a controlled family in its rooms. Its constants, the
precision among them, are uniform for that family with its common bounds and
may depend on the request; they are not asserted uniform over the families of
a request. The estimates hold at every request finer than the prepared one, so
that finitely many such conclusions apply on a common refinement.
Source: 03-separation.tex:93–103,1335–1407; 04-calculus.tex:46–52,504–531. -/
structure DatumPrefixZeroSeparation (C : PacketCore Tag F n b) (D : PacketData C)
    (V : RoomComplexPathSupply C D) where
  prepare : PacketRequest m n k b → PacketRequest m n k b
  refines : ∀ R : PacketRequest m n k b, R.Refines (D.plan (prepare R)).working
  estimates : ∀ (R Q : PacketRequest m n k b), (prepare R).Refines Q → ∀ (ι : Type)
    (A : ControlledPacketTests F b (D.plan Q).working ι),
    A.Covers (D.plan Q).comparisons → D.familyRooms Q ι A →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    ∀ (E : ∀ i, PacketEvaluation C (A.test i)) (response : PacketResponse A E),
      V.Admitted Q response →
      Nonempty (RawZeroFringeEstimate response.family response.evaluation)

/-- The angular leading conclusion of a datum at one first leaf, on every
response that its continuation admits to a controlled family in its rooms, at
every request finer than the prepared one.
Source: 03-separation.tex:1288–1326,1335–1427; 04-calculus.tex:46–52. -/
structure DatumPrefixLeadingSeparation (C : PacketCore Tag F n b) (D : PacketData C)
    (V : RoomComplexPathSupply C D) (ν : Retest.FlagExponent m) where
  coefficient_equal : (C.tree.array true).coeff ν = (C.tree.array false).coeff ν
  prepare : PacketRequest m n k b → PacketRequest m n k b
  refines : ∀ R : PacketRequest m n k b, R.Refines (D.plan (prepare R)).working
  prefix_labels : ∀ R sign j,
    (sign, ⟨j.castSucc, PacketLabel.takePrefix (exponentCoordinates m ν) j⟩) ∈
      (D.plan (prepare R)).working.labels
  ordinary_domain : ∀ R, (D.plan (prepare R)).working.ordinary.larger ⊆
    (C.coefficient true (exponentCoordinates m ν)).domain
  lateral_values : ∀ R sign x, x ∈ (D.plan (prepare R)).working.ordinary.larger →
    (C.coefficient sign (exponentCoordinates m ν)).value x =
      (C.coefficient true (exponentCoordinates m ν)).value x
  estimates : ∀ (R Q : PacketRequest m n k b), (prepare R).Refines Q → ∀ (ι : Type)
    (A : ControlledPacketTests F b (D.plan Q).working ι),
    A.Covers (D.plan Q).comparisons → D.familyRooms Q ι A →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    ∀ (E : ∀ i, PacketEvaluation C (A.test i)) (response : PacketResponse A E),
      V.Admitted Q response →
      Nonempty (UniformPrefixLeadingFamily C ν response.family response.evaluation)

/-- The rooms of a derived datum are those of the datum it is derived from, at
the request that pays for it. A map on individual tests preserves the free
path, ordinary function and real reference, ordinary domain, working anchor
and angular domains. The numerical controls are those of the base request.
The family map applies this same test map to every member, the base comparisons
are among the derived ones, and the room predicates agree under the map.
The working request may be an overlay of the base working request
(independent derivatives, `IndependentDerivatives/DataPlan.lean`); the test and
family maps retain the actual inputs and Taylor controls through that overlay.
Source: 04-calculus.tex:46–52,356–402. -/
def DatumRoomTransport {C₀ C₁ : PacketCore Tag F n b} (D₀ : PacketData C₀)
    (D₁ : PacketData C₁) : Prop :=
  ∃ (base : PacketRequest m n k b → PacketRequest m n k b)
    (testMap : ∀ R : PacketRequest m n k b,
      PacketTest F n b (D₁.plan R).working →
        PacketTest F n b (D₀.plan (base R)).working)
    (retype : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (D₁.plan R).working ι →
        ControlledPacketTests F b (D₀.plan (base R)).working ι),
    ∀ R : PacketRequest m n k b,
      (D₁.plan R).working.NumericalControlsSame (D₀.plan (base R)).working ∧
      (∀ e ∈ (D₀.plan (base R)).comparisons, e ∈ (D₁.plan R).comparisons) ∧
      (∀ t : PacketTest F n b (D₁.plan R).working,
        (testMap R t).path = t.path ∧
        (testMap R t).ordinary.value = t.ordinary.value ∧
        (testMap R t).ordinary.real_reference = t.ordinary.real_reference ∧
        (testMap R t).ordinary.domain = t.ordinary.domain ∧
        (testMap R t).workingAnchor = t.workingAnchor ∧
        ∀ sign band, ((testMap R t).geometry.room sign band).domain =
          (t.geometry.room sign band).domain) ∧
      ∀ (ι : Type) (A : ControlledPacketTests F b (D₁.plan R).working ι),
        (∀ i, (retype R ι A).test i = testMap R (A.test i)) ∧
        (D₁.familyRooms R ι A ↔ D₀.familyRooms (base R) ι (retype R ι A))

/-- The derivative packets of a datum with their data: the datum itself at the
empty word, and at each further derivative a datum whose rooms are those of
the datum before it. The zero-prefix functions are the independent derivatives
of the original ones.
Source: 04-calculus.tex:494–537,540–559 ("its finitely many derivative packet
trees"). -/
structure DatumDerivatives (C : PacketCore Tag F n b) (D : PacketData C) where
  derivatives : PositiveZeroPrefixDerivatives C
  data_empty : HEq (derivatives.data []) D
  step_rooms : ∀ word slot,
    DatumRoomTransport (derivatives.data word) (derivatives.data (slot :: word))

/-- Cleanup of a datum on every admitted planned-cut response: the derivative
packets with the exact zero-prefix functions and with data tied to the datum,
and the cleaned transitions on every response that its continuation admits to a
controlled family in its rooms and that keeps the planned truncations, at every
request finer than the prepared one. This asks more than the source uses: the
cleanup of a datum (`DatumCleanup`) is read on one chosen response.
Source: 04-calculus.tex:46–52,494–558. -/
structure UniversalDatumCleanup (C : PacketCore Tag F n b) (D : PacketData C)
    (V : RoomComplexPathSupply C D) where
  derivatives : DatumDerivatives C D
  prepare : PacketRequest m n k b → PacketRequest m n k b
  refines : ∀ R : PacketRequest m n k b, R.Refines (D.plan (prepare R)).working
  estimates : ∀ (R Q : PacketRequest m n k b), (prepare R).Refines Q → ∀ (ι : Type)
    (A : ControlledPacketTests F b (D.plan Q).working ι),
    A.Covers (D.plan Q).comparisons → D.familyRooms Q ι A →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    ∀ (E : ∀ i, PacketEvaluation C (A.test i)) (response : PacketResponse A E),
      V.Admitted Q response → PlannedCuts (D.plan Q) response →
      Nonempty (CleanedZeroPrefixFamily (D.plan Q) response.family response.evaluation)

/-- Positive estimates of a datum on every admitted planned-cut response: one
analytic zero coefficient, the common angular estimates on every response that
its continuation admits to a controlled family in its rooms and that keeps the
planned truncations, at every request finer than the prepared one, and the real
limiting germ. This asks more than the source uses: the positive estimates of a
datum (`DatumPositiveEstimates`) are read on one chosen response.
Source: 04-calculus.tex:46–77,561–615. -/
structure UniversalDatumPositiveEstimates (C : PacketCore Tag F n b) (D : PacketData C)
    (V : RoomComplexPathSupply C D) where
  zero : OrdinaryCoefficient n b ((C.tree.array true).coeff 0)
  zero_germs : (C.tree.array true).coeff 0 = (C.tree.array false).coeff 0
  prepare : PacketRequest m n k b → PacketRequest m n k b
  refines : ∀ R : PacketRequest m n k b, R.Refines (D.plan (prepare R)).working
  ordinary_compact : ∀ R, IsCompact (closure (D.plan (prepare R)).working.ordinary.larger)
  ordinary_inside : ∀ R, closure (D.plan (prepare R)).working.ordinary.larger ⊆ zero.domain
  coefficient_domains : ∀ R sign,
    (D.plan (prepare R)).working.ordinary.larger ⊆ (C.coefficient sign 0).domain
  coefficient_values : ∀ R sign x, x ∈ (D.plan (prepare R)).working.ordinary.larger →
    (C.coefficient sign 0).value x = zero.value x
  zero_labels : ∀ R sign (j : Fin m),
    (sign, ⟨j.castSucc, 0⟩) ∈ (D.plan (prepare R)).working.labels
  next_domains : ∀ R sign (j : Fin m) (h : j.val + 1 < m),
    ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
      backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈
        (D.plan (prepare R)).working.domainUses
  estimates : ∀ (R Q : PacketRequest m n k b), (prepare R).Refines Q → ∀ (ι : Type)
    (A : ControlledPacketTests F b (D.plan Q).working ι),
    A.Covers (D.plan Q).comparisons → D.familyRooms Q ι A →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    ∀ (E : ∀ i, PacketEvaluation C (A.test i)) (response : PacketResponse A E),
      V.Admitted Q response → PlannedCuts (D.plan Q) response →
      Nonempty (UniformPositivePacketBounds C zero.value response.family response.evaluation)
  real_limit : ∀ f : Space (n + k) → ℝ, AnalyticOnNhd ℝ f C.realDomain →
    (∀ x ∈ C.realDomain, C.realFunction x = (f x : ℂ)) →
      Nonempty (RealOrdinaryPacketLimit C f)

/-- Cleanup of a datum: the derivative packets with the exact zero-prefix
functions and with data tied to the datum, and one prepared request, ready for
an input that the original request refines, at which every controlled family in
the rooms with common Taylor control has one admitted response that keeps both
planned cut lists and carries the cleaned transitions: one fixed finite
transition and derivative request on one controlled family.
Source: 03-separation.tex:91–100; 04-calculus.tex:46–52,494–558. -/
structure DatumCleanup (C : PacketCore Tag F n b) (D : PacketData C)
    (V : RoomComplexPathSupply C D) where
  derivatives : DatumDerivatives C D
  prepare : PacketRequest m n k b → PacketRequest m n k b
  refines : ∀ R : PacketRequest m n k b, R.Refines (D.plan (prepare R)).working
  ready : ∀ R : PacketRequest m n k b, ∃ S, R.Refines S ∧ V.ready S (prepare R)
  estimates : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan (prepare R)).working ι),
    A.Covers (D.plan (prepare R)).comparisons → V.rooms.familyRoom (prepare R) ι A →
    OrdinaryTaylorControl A (D.plan (prepare R)).working.taylorOrder →
    ∀ E : ∀ i, PacketEvaluation C (A.test i), ∃ response : PacketResponse A E,
      V.Admitted (prepare R) response ∧ PlannedCuts (D.plan (prepare R)) response ∧
      Nonempty (CleanedZeroPrefixFamily (D.plan (prepare R)) response.family
        response.evaluation)

/-- Positive estimates of a datum: one analytic zero coefficient, the finite
positive plan at one prepared request ready for an input that the original
request refines, the angular estimates on one admitted response with both
planned cut lists for every controlled family in the rooms with common Taylor
control, and the real limiting germ.
Source: 03-separation.tex:91–100; 04-calculus.tex:46–77,540–615. -/
structure DatumPositiveEstimates (C : PacketCore Tag F n b) (D : PacketData C)
    (V : RoomComplexPathSupply C D) where
  zero : OrdinaryCoefficient n b ((C.tree.array true).coeff 0)
  zero_germs : (C.tree.array true).coeff 0 = (C.tree.array false).coeff 0
  prepare : PacketRequest m n k b → PacketRequest m n k b
  refines : ∀ R : PacketRequest m n k b, R.Refines (D.plan (prepare R)).working
  ready : ∀ R : PacketRequest m n k b, ∃ S, R.Refines S ∧ V.ready S (prepare R)
  ordinary_compact : ∀ R, IsCompact (closure (D.plan (prepare R)).working.ordinary.larger)
  ordinary_inside : ∀ R, closure (D.plan (prepare R)).working.ordinary.larger ⊆ zero.domain
  coefficient_domains : ∀ R sign,
    (D.plan (prepare R)).working.ordinary.larger ⊆ (C.coefficient sign 0).domain
  coefficient_values : ∀ R sign x, x ∈ (D.plan (prepare R)).working.ordinary.larger →
    (C.coefficient sign 0).value x = zero.value x
  zero_labels : ∀ R sign (j : Fin m),
    (sign, ⟨j.castSucc, 0⟩) ∈ (D.plan (prepare R)).working.labels
  next_domains : ∀ R sign (j : Fin m) (h : j.val + 1 < m),
    ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
      backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈
        (D.plan (prepare R)).working.domainUses
  estimates : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan (prepare R)).working ι),
    A.Covers (D.plan (prepare R)).comparisons → V.rooms.familyRoom (prepare R) ι A →
    OrdinaryTaylorControl A (D.plan (prepare R)).working.taylorOrder →
    ∀ E : ∀ i, PacketEvaluation C (A.test i), ∃ response : PacketResponse A E,
      V.Admitted (prepare R) response ∧ PlannedCuts (D.plan (prepare R)) response ∧
      Nonempty (UniformPositivePacketBounds C zero.value response.family response.evaluation)
  real_limit : ∀ f : Space (n + k) → ℝ, AnalyticOnNhd ℝ f C.realDomain →
    (∀ x ∈ C.realDomain, C.realFunction x = (f x : ℂ)) →
      Nonempty (RealOrdinaryPacketLimit C f)

/-- The positive plan of a datum estimate at one request: the planned
request of the datum with the ordinary room of the zero coefficient. -/
def DatumPositiveEstimates.plan {C : PacketCore Tag F n b} {D : PacketData C}
    {V : RoomComplexPathSupply C D} (B : DatumPositiveEstimates C D V) (R : PacketRequest m n k b) :
    PositivePacketPlan C (B.prepare R) B.zero.value B.zero.domain where
  toPlannedPacketRequest := D.plan (B.prepare R)
  ordinary_compact := B.ordinary_compact R
  ordinary_inside := B.ordinary_inside R
  coefficient_domains := B.coefficient_domains R
  coefficient_values := B.coefficient_values R
  zero_labels := B.zero_labels R
  next_domains := B.next_domains R

/-- A continuation pays planned responses when every request is refined by a
request ready for an input that the request refines, at which every controlled
family in the rooms with common Taylor control has an admitted response keeping
both planned cut lists.
Source: 03-separation.tex:91–100; 04-calculus.tex:46–77,108–122. -/
def RoomComplexPathSupply.PlannedResponseSupply {C : PacketCore Tag F n b} {D : PacketData C}
    (V : RoomComplexPathSupply C D) : Prop :=
  ∀ R : PacketRequest m n k b, ∃ Q : PacketRequest m n k b, R.Refines Q ∧
    (∃ S, R.Refines S ∧ V.ready S Q) ∧
    ∀ (ι : Type) (A : ControlledPacketTests F b (D.plan Q).working ι),
      A.Covers (D.plan Q).comparisons → V.rooms.familyRoom Q ι A →
      OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
      ∀ E : ∀ i, PacketEvaluation C (A.test i), ∃ response : PacketResponse A E,
        V.Admitted Q response ∧ PlannedCuts (D.plan Q) response

/-- Cleanup on every admitted planned-cut response, with planned responses of
the continuation, gives the cleanup on one chosen response: the paying request
of the supply at the prepared working request. -/
def DatumCleanup.ofUniversal {C : PacketCore Tag F n b} {D : PacketData C}
    {V : RoomComplexPathSupply C D} (K : UniversalDatumCleanup C D V)
    (supply : V.PlannedResponseSupply) : DatumCleanup C D V := by
  choose Q hQ ready planned using fun R : PacketRequest m n k b => supply (D.plan (K.prepare R)).working
  exact {
    derivatives := K.derivatives
    prepare := Q
    refines := fun R => (K.refines R).trans ((hQ R).trans (D.plan (Q R)).refines)
    ready := fun R => by
      obtain ⟨S, hS, h⟩ := ready R
      exact ⟨S, (K.refines R).trans hS, h⟩
    estimates := fun R ι A covers rooms taylor E => by
      obtain ⟨response, admitted, cuts⟩ := planned R ι A covers rooms taylor E
      exact ⟨response, admitted, cuts, K.estimates R (Q R)
        ((D.plan (K.prepare R)).refines.trans (hQ R)) ι A covers
          (V.rooms.family_of _ _ _ rooms) taylor E response
        admitted cuts⟩ }

/-- The same for the positive estimates; the finite positive plan passes to the
finer working request. -/
def DatumPositiveEstimates.ofUniversal {C : PacketCore Tag F n b} {D : PacketData C}
    {V : RoomComplexPathSupply C D} (B : UniversalDatumPositiveEstimates C D V)
    (supply : V.PlannedResponseSupply) : DatumPositiveEstimates C D V := by
  choose Q hQ ready planned using fun R : PacketRequest m n k b => supply (D.plan (B.prepare R)).working
  have work (R : PacketRequest m n k b) :
      (D.plan (B.prepare R)).working.Refines (D.plan (Q R)).working :=
    (hQ R).trans (D.plan (Q R)).refines
  exact {
    zero := B.zero
    zero_germs := B.zero_germs
    prepare := Q
    refines := fun R => (B.refines R).trans (work R)
    ready := fun R => by
      obtain ⟨S, hS, h⟩ := ready R
      exact ⟨S, (B.refines R).trans hS, h⟩
    ordinary_compact := fun R => (D.plan (Q R)).working.ordinary.larger_compact_closure
    ordinary_inside := fun R =>
      (closure_mono (work R).2.2.2.2.2.2.2.2.2.2.2.2.1).trans (B.ordinary_inside R)
    coefficient_domains := fun R sign =>
      (work R).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (B.coefficient_domains R sign)
    coefficient_values := fun R sign x hx =>
      B.coefficient_values R sign x ((work R).2.2.2.2.2.2.2.2.2.2.2.2.1 hx)
    zero_labels := fun R sign j => (work R).1 (B.zero_labels R sign j)
    next_domains := fun R sign j h => (work R).2.2.2.1 _ (B.next_domains R sign j h)
    estimates := fun R ι A covers rooms taylor E => by
      obtain ⟨response, admitted, cuts⟩ := planned R ι A covers rooms taylor E
      exact ⟨response, admitted, cuts, B.estimates R (Q R)
        ((D.plan (B.prepare R)).refines.trans (hQ R)) ι A covers
          (V.rooms.family_of _ _ _ rooms) taylor E response
        admitted cuts⟩
    real_limit := B.real_limit }

/-- The reader of the reciprocal of a unit: one admitted response with both
planned cuts, the positive estimates and the differentiated bounds, at a ready
prepared request.
Source: 03-separation.tex:91–100; 04-calculus.tex:46–77,623–652. -/
theorem DatumPositiveEstimates.planned_response {C : PacketCore Tag F n b}
    {D : PacketData C} {V : RoomComplexPathSupply C D} (B : DatumPositiveEstimates C D V)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan (B.prepare R)).working ι)
    (covers : A.Covers (D.plan (B.prepare R)).comparisons)
    (rooms : V.rooms.familyRoom (B.prepare R) ι A)
    (taylor : OrdinaryTaylorControl A (D.plan (B.prepare R)).working.taylorOrder)
    (E : ∀ i, PacketEvaluation C (A.test i)) :
    (∃ S, R.Refines S ∧ V.ready S (B.prepare R)) ∧
      ∃ response : PacketResponse A E, V.Admitted (B.prepare R) response ∧
        PlannedCuts (D.plan (B.prepare R)) response ∧
        Nonempty (UniformPositivePacketBounds C B.zero.value response.family
          response.evaluation) ∧
        Nonempty (DifferentiatedPacketBounds response.family response.evaluation) := by
  obtain ⟨response, admitted, cuts, bounds⟩ := B.estimates R ι A covers rooms taylor E
  exact ⟨B.ready R, response, admitted, cuts, bounds, ⟨response.bounds⟩⟩

/-- The prepared prefix separation pays the response part of the datum
records: at its paying request every controlled family in the rooms has one
admitted response with both planned cut lists and the zero estimate on the
strengthened input's finite uses.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:46–77. -/
theorem DatumPreparedPrefixSeparation.planned_admitted_response
    {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
    (J : DatumPreparedPrefixSeparation V) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan (J.prepare R).paying).working ι)
    (covers : A.Covers (D.plan (J.prepare R).paying).comparisons)
    (rooms : V.rooms.familyRoom (J.prepare R).paying ι A)
    (taylor : OrdinaryTaylorControl A (D.plan (J.prepare R).paying).working.taylorOrder)
    (E : ∀ i, PacketEvaluation C (A.test i)) :
    (R.Refines (J.prepare R).input ∧ V.ready (J.prepare R).input (J.prepare R).paying) ∧
      ∃ response : PacketResponse A E, V.Admitted (J.prepare R).paying response ∧
        PlannedCuts (D.plan (J.prepare R).paying) response ∧
        Nonempty (RawZeroFringeEstimateOn (J.prepare R).input.domainUses
          response.family response.evaluation) := by
  obtain ⟨response, admitted, _, _, cuts, background, zero, _⟩ :=
    J.response R ι A covers rooms taylor E
  exact ⟨⟨(J.prepare R).refines, (J.prepare R).ready⟩, response, admitted,
    ⟨cuts, background⟩, zero⟩

/-- On a response that the continuation supplies at a ready request, to a
family of the prepared request in the rooms with common Taylor control, the
universal positive estimates of the datum and the bounds of that response hold
together, once the response keeps the planned truncations.
Source: 03-separation.tex:97–99; 04-calculus.tex:46–77. -/
theorem UniversalDatumPositiveEstimates.on_supplied_response {C : PacketCore Tag F n b}
    {D : PacketData C} {V : RoomComplexPathSupply C D} (B : UniversalDatumPositiveEstimates C D V)
    (R R' : PacketRequest m n k b) (hready : V.ready R' (B.prepare R)) (ι : Type)
    (A : ControlledPacketTests F b (D.plan (B.prepare R)).working ι)
    (covers : A.Covers (D.plan (B.prepare R)).comparisons)
    (rooms : V.rooms.familyRoom (B.prepare R) ι A)
    (taylor : OrdinaryTaylorControl A (D.plan (B.prepare R)).working.taylorOrder)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (hcuts : ∀ response : PacketResponse A E, V.Admitted (B.prepare R) response →
      PlannedCuts (D.plan (B.prepare R)) response) :
    ∃ response : PacketResponse A E, V.Admitted (B.prepare R) response ∧
      Nonempty (UniformPositivePacketBounds C B.zero.value response.family
        response.evaluation) ∧
      Nonempty (DifferentiatedPacketBounds response.family response.evaluation) := by
  obtain ⟨response, haccepts, hrooms, htaylor, _, _⟩ :=
    V.controlled_response R' (B.prepare R) hready ι A (fun i => (E i).flag) covers
      rooms taylor
  have hadm : V.Admitted (B.prepare R) response := ⟨haccepts, hrooms, htaylor⟩
  exact ⟨response, hadm,
    B.estimates R (B.prepare R) (PacketRequest.refines_refl _) ι A covers
      (V.rooms.family_of _ _ _ rooms) taylor E
      response hadm (hcuts response hadm),
    ⟨response.bounds⟩⟩

/-- A family in the rooms of the first derivative datum is, as the same family
at the paying request, in the rooms of the datum: the estimates asked of a
derivative packet are asked on families on which the datum gives its own.
Source: 04-calculus.tex:540–559. -/
theorem DatumDerivatives.first_rooms {C : PacketCore Tag F n b} {D : PacketData C}
    (Δ : DatumDerivatives C D) (slot : ComplexDerivativeSlot (n + k)) :
    DatumRoomTransport (Δ.derivatives.data []) (Δ.derivatives.data [slot]) :=
  Δ.step_rooms [] slot

/-- The zero-prefix conclusion of a datum on every response its room-conditional
complex continuation admits. A smooth terminal raw plateau can obstruct it
when the fixed anchor responses are admitted
(`terminal_real_bump_refutes_zero_separation`). The prepared separation
(`DatumLeadingSeparationStatement`) reads the zero estimate on the finite uses of
one prepared input instead.
Source: 03-separation.tex:901–907,1045–1058,1211–1287,1335–1407. -/
def DatumZeroSeparationStatement : Prop :=
  ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C) (V : RoomComplexPathSupply C D),
    Nonempty (DatumPrefixZeroSeparation C D V)

/-- The prepared prefix separation of a datum from its room-conditional complex
continuation: one finite preparation of each request, paid by a ready request,
and on each controlled family in the rooms one admitted response with both
planned cut lists, the finite zero estimates on the prepared input's uses and the
leading families at the first paired leaves.
Source: 03-separation.tex:91–112,237–253,1211–1427; 04-calculus.tex:46–77,108–122. -/
def DatumLeadingSeparationStatement : Prop :=
  ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C) (V : RoomComplexPathSupply C D),
    Nonempty (DatumPreparedPrefixSeparation V)

/-- Cleanup of a positive datum on one chosen response. The prepared prefix
separation is asked of the derivative packets of the datum, with the data tied
to it, for each of their continuations, and each derivative packet has one.
Source: 04-calculus.tex:494–558. -/
def DatumCleanupStatement : Prop :=
  ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C) (V : RoomComplexPathSupply C D),
    C.tree.array.IsPositive →
    ∀ Δ : DatumDerivatives C D,
      (∀ word, Nonempty (RoomComplexPathSupply (Δ.derivatives.packet word)
        (Δ.derivatives.data word))) →
      (∀ word (W : RoomComplexPathSupply (Δ.derivatives.packet word) (Δ.derivatives.data word)),
        Nonempty (DatumPreparedPrefixSeparation W)) →
      ∃ K : DatumCleanup C D V, K.derivatives = Δ

/-- Positive bounds of a cleaned datum on one chosen response. The prepared
prefix separation, which carries both the zero and the leading conclusions, is
asked of the derivative packets of the cleanup, with their data, for each of
their continuations, and of no other packet.
Source: 04-calculus.tex:540–605. -/
def DatumPositiveBoundsStatement : Prop :=
  ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C) (V : RoomComplexPathSupply C D)
    (K : DatumCleanup C D V), C.tree.array.IsPositive →
    (∀ word, Nonempty (RoomComplexPathSupply (K.derivatives.derivatives.packet word)
      (K.derivatives.derivatives.data word))) →
    (∀ word (W : RoomComplexPathSupply (K.derivatives.derivatives.packet word)
        (K.derivatives.derivatives.data word)),
      Nonempty (DatumPreparedPrefixSeparation W)) →
    Nonempty (DatumPositiveEstimates C D V)

end Hilbert16.InversePackets.DatumEstimates
