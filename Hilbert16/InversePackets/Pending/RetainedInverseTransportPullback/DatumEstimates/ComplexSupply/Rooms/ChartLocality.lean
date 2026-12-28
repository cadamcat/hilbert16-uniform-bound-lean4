import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.Agreement
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ReferenceLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Chart room predicates depend on the complex test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- Chart rooms read the complex ordinary value, free path and angular
geometry. Their membership is independent of the real reference outside the
ordinary domain. Source: 03-separation.tex:78–112; 04-calculus.tex:108–133. -/
theorem chartTestRooms_referenceLocal {R S : PacketRequest m n k b}
    (E : FlagChartExtension C) (T : PacketTest F n b R) (U : PacketTest F n b S)
    (h : PacketRoomAgreement T U) : ChartTestRooms E T ↔ ChartTestRooms E U := by
  cases T
  cases U
  cases h with
  | mk hpath hdomain hvalue hstart hwidth hanchor hgeometry =>
    cases hpath
    cases hgeometry
    dsimp only at hvalue
    simp only [ChartTestRooms, hvalue]

/-- The primitive chart room predicate, before choosing a continuation.
Source: 04-calculus.tex:108–133. -/
def chartTestwiseRooms {P : PacketCore Tag F n b} (D : PacketData P)
    (E : FlagChartExtension C)
    (hrooms : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (D.plan R).working ι),
      D.familyRooms R ι A ↔ ∀ i, ChartTestRooms E (A.test i)) : TestwiseRooms P D where
  room _ T := ChartTestRooms E T
  family_iff := hrooms

/-- The actual primitive chart room constructor is reference-local.
Source: 03-separation.tex:78–112; 04-calculus.tex:108–133. -/
theorem chartTestwiseRooms_referenceLocal {P : PacketCore Tag F n b} (D : PacketData P)
    (E : FlagChartExtension C)
    (hrooms : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (D.plan R).working ι),
      D.familyRooms R ι A ↔ ∀ i, ChartTestRooms E (A.test i)) :
    (chartTestwiseRooms D E hrooms).ReferenceLocal := by
  intro R T U h
  exact chartTestRooms_referenceLocal E T U h

/-- A controlled chart family uses one side parameter and one vector
of join angles throughout. The test guards put these within the request
bounds. A refinement can lower an angle ceiling while the earlier
request still admits the chosen contour.
Source: `03-separation.tex:39–43,91–112,141–147`,
`04-calculus.tex:46–77,128–133,663–673,745–786`. -/
def FixedChartRooms {R : PacketRequest m n k b} {ι : Type}
    (E : FlagChartExtension C) (tests : ι → PacketTest F n b R) : Prop :=
  (∀ i, ChartTestRooms E (tests i)) ∧
  ∃ (side : ℝ) (eps : Fin m → ℝ), ∀ i,
    (tests i).geometry.sideWeight = side ∧ ∀ j, (tests i).geometry.epsilon j = eps j

/-- A response can narrow the domains while retaining the family's
side parameter and join angles.
Source: `03-separation.tex:91–112,141–147`, `04-calculus.tex:46–77`. -/
theorem FixedChartRooms.response {R : PacketRequest m n k b} {ι : Type}
    {E : FlagChartExtension C} {P : PacketCore Tag F n b}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation P (A.test i)}
    (h : FixedChartRooms E A.test) (out : FlagPacketResponse A seed)
    (keeps : out.KeepsJoins)
    (rooms : ∀ i, ChartTestRooms E (out.family.test i)) :
    FixedChartRooms E out.family.test := by
  obtain ⟨side, eps, fixed⟩ := h.2
  exact ⟨rooms, side, eps, fun i =>
    ⟨(out.side_weight i).trans (fixed i).1, fun j => (keeps.1 i j).trans ((fixed i).2 j)⟩⟩

/-- The selected families use the chart rooms at common parameters.
Every evaluated angular family of the working request belongs to these rooms.
Source: `03-separation.tex:39–43,91–112,141–147`, `04-calculus.tex:46–77,128–133`. -/
def chartSupplyRooms {P : PacketCore Tag F n b} (D : PacketData P)
    (E : FlagChartExtension C)
    (hrooms : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (D.plan R).working ι),
      D.familyRooms R ι A ↔ ∀ i, ChartTestRooms E (A.test i)) : SupplyRooms P D where
  holds _ _ tests := FixedChartRooms E tests
  family_of R ι A h := (hrooms R ι A).mpr h.1
  selected_angular R ι A admission Ev := by
    refine ⟨(hrooms R ι A).mp (D.familyRooms_angular R ι A admission Ev), ?_⟩
    obtain ⟨p, _, fixed⟩ := admission.1
    exact ⟨p.side, p.epsilon, fun i => ⟨(fixed i).2.1, (fixed i).1⟩⟩

/-- A lift preserves the selected contour parameter at every join
retained by the input request. Fresh levels can choose their own angles.
Source: `03-separation.tex:39–43,142–147`, `04-calculus.tex:46–77,745–786`. -/
def ChartJoinAngles {R O : PacketRequest m n k b} {ι : Type}
    (input : ι → PacketTest F n b R) (output : ι → PacketTest F n b O) : Prop :=
  ∀ i j, j ∈ R.retainedJoins → (output i).geometry.epsilon j = (input i).geometry.epsilon j

/-- Interpolate the complex samples of a controlled family in the
chart rooms at one common side and one vector of join angles. The lifted
family keeps the chosen angles at the retained joins of the input.
Given a common modulus for the positive jets at the samples, choose
the finite controls and the threshold before the points. The resulting tests preserve the free paths, the values and
the required real jets. At the common complex input, the local functions
are identified by `ComplexPacketLiftFamily.germs`. The output family is
admitted at common parameters in the chart rooms and preserves the real affine constraints.
The prefix on these paths keeps the growth estimates, and interpolation
retains every band incident at the sample of each test.
Source: `03-separation.tex:91–112,142–147,1211–1218`,
`04-calculus.tex:46–77,223–241,288–310,663–673,695–817,847–869`. -/
def ChartRoomLifts {Tag : Type} {P : PacketCore Tag F n b} (D : PacketData P)
    (E : FlagChartExtension C) (evaluations : DatumEvaluationRooms P D)
    (ready : PacketRequest m n k b → PacketRequest m n k b → Prop) : Prop :=
  ∀ (R Q : PacketRequest m n k b), ready R Q → ∀ (ι : Type)
    (A : ControlledPacketTests F b (D.plan Q).working ι)
    (Ev : ∀ i, PacketEvaluation P (A.test i)),
    evaluations.accepts Q ι A Ev →
    A.Covers (D.plan Q).comparisons → FixedChartRooms E A.test →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    ∀ atoms : List (PacketAtom P), D.coherenceOrder ≤ (D.plan R).working.jetOrder →
      ∀ μ : VanishingModulus, ∃ K : ComplexPathLiftControl, ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ points : ι → ℂ,
          (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
          (∀ i j a, 0 < a → a ≤ (D.plan Q).working.taylorOrder →
            ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ))
              (points i).re‖ ≤ μ.value (points i).re) →
          (∀ i, H.Ready (A.test i).path (points i).re) →
          (∀ i, points i ∈ (A.test i).ordinary.domain ∧ points i ∈ (A.test i).path.domain) →
          (∀ i a, a ∈ atoms → points i ∈ a.domain (Ev i)) →
          (∀ i a, a ∈ atoms → a.OccursAt (A.test i) (points i)) →
          (∀ i, (points i).im ≠ 0) →
          (∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain) →
          (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈
            (D.plan R).working.ordinary.smaller) →
            ∃ L : ComplexPacketLiftFamily A Ev atoms points K,
              L.request = R ∧
              FixedChartRooms E L.family.test ∧
              ChartJoinAngles A.test L.family.test ∧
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
