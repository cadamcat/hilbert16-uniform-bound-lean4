import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Hilbert16.Blueprint.FlagCalculus.Positive.RealOrdinaryPacketLimit
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Positive.UniformPositivePacketBounds
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketPlan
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

end Hilbert16.InversePackets.DatumEstimates
