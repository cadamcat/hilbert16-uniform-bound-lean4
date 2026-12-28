import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # The continuation of packet data at the marks

The terminal raw functions of a packet are ordinary coefficients and can be read at any mark. The families of packet
data lie in the fixed angular rooms and are carried by the chart of the data. The complex continuation evaluates the new
test at the marks of its free path. The marks of the given evaluation can be others: in the initial chart every near free
path is a mark, whose domain can end at the rooms of the given family.
Source: `03-separation.tex:78–112,1211–1218`; `04-calculus.tex:46–52,90–158,223–241,663–713,751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C}

/-- The terminal raw functions do not depend on the mark: every representative has a copy at every mark.
Source: `04-calculus.tex:90–109,141–158`. -/
def TerminalMarksFree (K : PacketAtlas Tag F n b) : Prop :=
  ∀ (sign : Bool) (ν : Space m) (r : (K.raw sign (PacketLabel.leaf m ν)).Representative) (t : Tag),
    ∃ r' : (K.raw sign (PacketLabel.leaf m ν)).Representative,
      (K.raw sign (PacketLabel.leaf m ν)).tag r' = t ∧
      (K.raw sign (PacketLabel.leaf m ν)).domain r' = (K.raw sign (PacketLabel.leaf m ν)).domain r ∧
      (K.raw sign (PacketLabel.leaf m ν)).value r' = (K.raw sign (PacketLabel.leaf m ν)).value r

/-- The selected histories of a supply run over paths which follow the explicit rules down to the cut of their tests
(`02-flags.tex:286–336`), with the side power bound of the chart of the data, and with its real backgrounds along their
rays. The ordinary Taylor controls are those of the tests.
Source: `02-flags.tex:305–336,597–617,659–697`; `03-separation.tex:78–112`; `04-calculus.tex:46–57,223–241,663–694`. -/
def CarriedHistories (data : PacketData C) (V : PacketPathSupply C data) : Prop :=
  ∀ h, ExplicitRulesTo ((V.state h).family.test ()).path
      (((V.state h).family.test ()).workingAnchor - (V.state h).request.backstep) ∧
    ((V.state h).family.test ()).geometry.sidePower ≤ data.carrier.sidePower ∧
    ∀ t : ℝ, ((V.state h).family.test ()).workingAnchor - (V.state h).request.backstep < t →
      Fin.append (((V.state h).family.test ()).ordinary.real_reference t)
          (fun j => (Complex.exp (((V.state h).family.test ()).path.freeLog t j)).re) ∈ data.carrier.room ∧
        ((V.state h).family.test ()).path.referenceBackground t = data.carrier.background
          (Fin.append (((V.state h).family.test ()).ordinary.real_reference t)
            fun j => (Complex.exp (((V.state h).family.test ()).path.freeLog t j)).re)

/-- The conclusion of a lift at the points of an evaluated family: the lifted family at the output request, in its
rooms and accepted again, evaluated at the marks of its free paths, with the identities of the ordinary values. The
histories of the lifted paths are carried by the chart of the data.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:223–241,695–713,751–817`. -/
def MarkedLift (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (rooms : SupplyRooms C data) (accepts : DatumEvaluationRooms C data) (R : PacketRequest m n k b)
    {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (atoms : List (PacketAtom C)) (points : ι → ℂ)
    (K : ComplexPathLiftControl) : Prop :=
  ∃ L : ComplexPacketLiftFamily A E atoms points K,
    L.request = R ∧ rooms.familyRoom L.request ι L.family ∧ accepts.accepts L.request ι L.family L.evaluation ∧
    LiftedPrefix L ∧ CarriedHistories data L.supply ∧
    (∀ i, (L.evaluation i).lift = mark (A.test i).path.freeLog) ∧
    (∀ i (j : Fin n), (∀ z, (A.test i).ordinary.value z j = 0) →
      (∀ z, (L.family.test i).ordinary.value z j = 0) ∧ ∀ u, (L.family.test i).ordinary.real_reference u j = 0) ∧
    ∀ i (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
      (∀ z, OrdinaryConstraint b M ((L.family.test i).ordinary.value z)) ∧
      ∀ u, OrdinaryConstraint b M (fun j => ((L.family.test i).ordinary.real_reference u j : ℂ))

/-- The points at which an evaluated family is lifted, past the common threshold.
Source: `04-calculus.tex:46–77,223–241,695–794`. -/
structure SamplePoints (R : PacketRequest m n k b) {Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (data.plan Q).working ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (atoms : List (PacketAtom C)) (μ : VanishingModulus) (H : RateThreshold m) (points : ι → ℂ) : Prop where
  anchor : ∀ i, (A.test i).workingAnchor ≤ (points i).re
  jets : ∀ i j a, 0 < a → a ≤ (data.plan Q).working.taylorOrder →
    ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤ μ.value (points i).re
  ready : ∀ i, H.Ready (A.test i).path (points i).re
  domain : ∀ i, points i ∈ (A.test i).ordinary.domain ∧ points i ∈ (A.test i).path.domain
  inside : ∀ i a, a ∈ atoms → points i ∈ a.domain (E i)
  occurs : ∀ i a, a ∈ atoms → a.OccursAt (A.test i) (points i)
  nonreal : ∀ i, (points i).im ≠ 0
  incident : ∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain
  ordinary : ∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈
    (data.plan R).working.ordinary.smaller

/-- The lifts of accepted families at ready inputs, at the marks of the free paths. The controls and the threshold are
chosen before the points. Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:223–241,695–713,751–817`. -/
def MarkedSamples (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (rooms : SupplyRooms C data) (accepts : DatumEvaluationRooms C data)
    (ready : PacketRequest m n k b → PacketRequest m n k b → Prop) : Prop :=
  ∀ R Q, ready R Q → ∀ (ι : Type) (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)), accepts.accepts Q ι A E → A.Covers (data.plan Q).comparisons →
    rooms.familyRoom Q ι A → OrdinaryTaylorControl A (data.plan Q).working.taylorOrder →
    ∀ atoms : List (PacketAtom C), data.coherenceOrder ≤ (data.plan R).working.jetOrder →
      ∀ μ : VanishingModulus, ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ points : ι → ℂ, SamplePoints R A E atoms μ H points → MarkedLift mark rooms accepts R A E atoms points K

/-- The families of the data lie in the fixed angular rooms. They and the selected histories are carried by the chart of
the data. The complex continuation evaluates its tests at the marks of the free paths.
Source: `03-separation.tex:78–112,1211–1218`; `04-calculus.tex:46–52,223–241,663–713,751–817`. -/
structure RetainedContinuation (data : PacketData C) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) : Prop where
  angular : ∀ R ι (A : ControlledPacketTests F b (data.plan R).working ι), data.familyRooms R ι A →
    A.InAngularRooms ∧ data.carrier.Carries A
  histories : CarriedHistories data data.pathSupply
  continued : ∃ V : RoomComplexPathSupply C data, MarkedSamples mark V.rooms V.evaluations V.ready

#print axioms RetainedContinuation

end Hilbert16.CleanRoom.JointGrowth
