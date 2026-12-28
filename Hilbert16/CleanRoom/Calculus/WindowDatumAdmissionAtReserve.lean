import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowLowerAdmission
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
/-! # An earlier reference for a marked trial reading -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {high : PacketRequest m n k b} {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀} {ι : Type}
  {A : ControlledPacketTests F b₀ R ι} {X : WindowFrameTrials V.chart near order A}

/-- Read the marked trial points at the working request of the selected
packet, retaining the actual earlier reference at its prescribed reserve.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:42–77,795–869`. -/
theorem WindowFrameServing.exists_admittedReading_atReserve
    (long : WindowFrameServing V.chart V.mark V.power high X)
    (D : PacketData Out) (Q : PacketRequest m n k b)
    (fit : ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)).Refines high)
    (angles : high.maximumJoinEpsilon = (D.plan Q).working.maximumJoinEpsilon)
    (paid : (D.plan Q).working.taylorOrder ≤ high.jetOrder)
    (explicit : ∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - high.backstep))
    (late : ∀ i, (long.actual.test i).workingAnchor - (D.plan Q).working.backstep < (X.point i).re)
    (carry : ∀ B : ControlledPacketTests F b
        ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) ι,
      V.carrier.Carries B → D.carrier.Carries B) :
    ∃ reading : WindowFrameServing V.chart V.mark V.power (D.plan Q).working X,
      D.Admits Q reading.actual ∧
      (∀ i, reading.actual.test i = (long.actual.test i).weaken (((D.plan Q).working.refines_familyAdmission (D.familyReserve_nonnegative Q)).trans fit)) ∧ reading.actual.threshold = long.actual.threshold := by
  let r := D.familyReserve Q
  have r0 : 0 ≤ r := D.familyReserve_nonnegative Q
  let W := (D.plan Q).working
  let read := W.refines_familyAdmission r0
  obtain ⟨earlier, reading, carried, literal, tests, levels⟩ :=
    long.exists_lowerAdmission r0 fit read angles paid explicit late
  have recorded := carry earlier.actual carried
  have later : D.carrier.Carries reading.actual := by
    rw [literal]
    exact CarriedFamily.weaken recorded read (fun _ => rfl)
  exact ⟨reading, ⟨reading.angular, later, r0, ⟨earlier.actual, ⟨earlier.angular, recorded⟩, fun i => by
    rw [literal]
    rfl⟩⟩, tests, levels⟩

#print axioms WindowFrameServing.exists_admittedReading_atReserve

end Hilbert16.CleanRoom
