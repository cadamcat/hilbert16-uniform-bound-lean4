import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceReserve
import Hilbert16.RequestRooms.AngularRooms
/-! # The angular reference of a prepared sheet family

The comparison reads explicit tuning on the earlier interval, where
the reference keeps the side powers and the reading fringes.
Source: `02-flags.tex:288–336,502–508`;
`03-separation.tex:91–147`; `04-calculus.tex:42–77,795–939`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The reference used by the native sheet calculation includes its
angular rooms, the retained side powers and all reading fringes. -/
structure PreparedSheetReference (A : ControlledPacketTests F b R ι) (reserve : ℝ) (nonnegative : 0 ≤ reserve)
    extends PreparedReferenceData A reserve nonnegative where
  angular : reference.InAngularRooms
  sidePower : ∀ i, (reference.test i).geometry.sidePower = (A.test i).geometry.sidePower
  fringe : ∀ i sign j, ((A.test i).geometry.room sign j).fringe ⊆ ((reference.test i).geometry.room sign j).fringe

variable {A : ControlledPacketTests F b R ι} {large small : ℝ} {large0 : 0 ≤ large}

/-- The older prepared sheet interface supplies this reference as soon as
its reading fringes are known to be retained. -/
def PreparedBeforeData.toSheetReference (P : PreparedBeforeData A large large0) (fringe : P.RetainsFringe) :
    PreparedSheetReference A large large0 :=
  ⟨P.toPreparedReferenceData, P.angular, P.sidePower, fringe⟩

/-- Reading a smaller earlier allowance keeps the same angular controls
and the fringe of every reading point. -/
def PreparedSheetReference.smallerReserve (P : PreparedSheetReference A large large0)
    (small0 : 0 ≤ small) (enough : small ≤ large) : PreparedSheetReference A small small0 where
  toPreparedReferenceData := P.toPreparedReferenceData.smallerReserve small0 enough
  angular := P.toPreparedReferenceData.smallerReserve_angular small0 enough P.angular
  sidePower := P.sidePower
  fringe := by
    intro i sign j z here
    have old := P.fringe i sign j here
    have usable : z ∈ usablePacketBand (A.test i) sign j := ⟨here.1, here.2.2⟩
    exact ⟨((P.toPreparedReferenceData.smallerReserve small0 enough).usable i sign j usable).1, old.2⟩

/-- The family given at the longer request supplies the angular reference
of its literal reading. -/
def PreparedSheetReference.ofLiteral (nonnegative : 0 ≤ large)
    (B : ControlledPacketTests F b (R.withBackstep (R.backstep + large) (le_add_of_nonneg_right nonnegative)) ι)
    (fit : R.Refines (R.withBackstep (R.backstep + large) (le_add_of_nonneg_right nonnegative)))
    (read : ∀ i, A.test i = (B.test i).weaken fit) (angular : B.InAngularRooms)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - (R.backstep + large))) :
    PreparedSheetReference A large nonnegative where
  reference := B
  angular := angular
  workingAnchor i := by rw [read i]; rfl
  sidePower i := by rw [read i]; rfl
  freeLog i := by rw [read i]; rfl
  anchor i := by rw [read i]; rfl
  marks i := by rw [read i]; rfl
  backgrounds i := by
    rw [read i]
    exact fun _ _ => rfl
  usable i sign j := by
    intro z here
    rw [read i] at here
    exact ⟨(B.test i).weaken_domain_subset fit here.1, here.2⟩
  explicit i := by
    rw [read i, sub_sub]
    exact explicit i
  fringe i sign j := by
    intro z here
    rw [read i] at here
    exact (B.test i).weaken_fringe_subset fit here

/-- A longer angular family supplies an exactly identified earlier
reference of the working family. -/
def SheetPreparedAdmission (A : ControlledPacketTests F b R ι) (reserve : ℝ) : Prop :=
  ∃ (nonnegative : 0 ≤ reserve) (D : PreparedSheetReference A reserve nonnegative)
    (fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
    ∀ i, A.test i = (D.reference.test i).weaken fit

/-- The literal reading is prepared whenever the longer angular family
carries explicit rules down to its own cut. -/
theorem SheetPreparedAdmission.of_weaken (nonnegative : 0 ≤ large)
    {B : ControlledPacketTests F b (R.withBackstep (R.backstep + large) (le_add_of_nonneg_right nonnegative)) ι}
    (fit : R.Refines (R.withBackstep (R.backstep + large) (le_add_of_nonneg_right nonnegative)))
    (angular : B.InAngularRooms)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - (R.backstep + large))) :
    SheetPreparedAdmission (B.weaken fit rfl) large :=
  ⟨nonnegative, PreparedSheetReference.ofLiteral nonnegative B fit (fun _ => rfl) angular explicit, fit, fun _ => rfl⟩

/-- A common earlier admission pays any smaller nonnegative reserve
at the same reading cut. The target tests are literally unchanged.
Source: `04-calculus.tex:42–77`.
-/
theorem SheetPreparedAdmission.smaller (admitted : SheetPreparedAdmission A large)
    (small0 : 0 ≤ small) (enough : small ≤ large) : SheetPreparedAdmission A small := by
  obtain ⟨large0, D, fit, read⟩ := admitted
  let shorter := R.withBackstep (R.backstep + small) (le_add_of_nonneg_right small0)
  have short : R.Refines shorter :=
    ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
      Set.Subset.rfl, le_rfl, le_rfl, le_add_of_nonneg_right small0, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩
  exact ⟨small0, D.smallerReserve small0 enough, short,
    D.toPreparedReferenceData.smallerReserve_literal small0 enough fit short read⟩

#print axioms SheetPreparedAdmission.smaller
#print axioms SheetPreparedAdmission.of_weaken
#print axioms PreparedBeforeData.toSheetReference
#print axioms PreparedSheetReference.smallerReserve
#print axioms PreparedSheetReference.ofLiteral

end Hilbert16.CleanRoom
