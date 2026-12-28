import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.RequestRooms.AngularRooms
/-! # The literal earlier reference for an analytic reading -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- An angular reference prepared over the longer interval whose tests
restrict to the given reading tests. Its explicit free rules reach the
longer cut.
Source: `02-flags.tex:288–336` and `04-calculus.tex:40–77,795–855`. -/
structure AnalyticLiteralReference (A : ControlledPacketTests F b R ι) (reserve : ℝ) (reserve0 : 0 ≤ reserve) where
  reference : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right reserve0)) ι
  angular : reference.InAngularRooms
  fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right reserve0))
  literal : ∀ i, A.test i = (reference.test i).weaken fit
  rules : ∀ i, ExplicitRulesTo (reference.test i).path ((reference.test i).workingAnchor - (R.backstep + reserve))

namespace AnalyticLiteralReference

variable {A : ControlledPacketTests F b R ι} {reserve : ℝ} {reserve0 : 0 ≤ reserve}
  (P : AnalyticLiteralReference A reserve reserve0)

theorem sidePower (i : ι) : (P.reference.test i).geometry.sidePower = (A.test i).geometry.sidePower := by
  rw [P.literal i]
  rfl

theorem workingAnchor (i : ι) : (P.reference.test i).workingAnchor = (A.test i).workingAnchor := by
  rw [P.literal i]
  rfl

theorem cut (i : ι) :
    (P.reference.test i).geometry.commonStart = (A.test i).workingAnchor - R.backstep - reserve := by
  rw [(P.reference.test i).geometry_backstep, P.workingAnchor, sub_sub]
  rfl

theorem path (i : ι) : (P.reference.test i).path = (A.test i).path := by
  rw [P.literal i]
  rfl

theorem freeLog (i : ι) : (P.reference.test i).path.freeLog = (A.test i).path.freeLog :=
  congrArg FreePath.freeLog (P.path i)

theorem anchor (i : ι) : (P.reference.test i).path.anchor = (A.test i).path.anchor :=
  congrArg FreePath.anchor (P.path i)

theorem backgrounds (i : ι) : EqOn (P.reference.test i).path.referenceBackground (A.test i).path.referenceBackground
    (Ioi ((A.test i).workingAnchor - R.backstep)) := by
  rw [P.path i]
  exact fun _ _ => rfl

theorem rateAgreement (i : ι) (e : RateExpression m) :
    EqOn (e.eval (P.reference.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R.backstep)) := by
  rw [P.path i]
  exact fun _ _ => rfl

theorem usable (i : ι) (sign : Bool) (j : Fin m) :
    usablePacketBand (A.test i) sign j ⊆ usablePacketBand (P.reference.test i) sign j := by
  rw [P.literal i]
  exact fun _ h => ⟨(P.reference.test i).weaken_domain_subset P.fit h.1, h.2⟩

theorem explicit (i : ι) :
    ExplicitRulesTo (P.reference.test i).path ((A.test i).workingAnchor - R.backstep - reserve) := by
  rw [← P.workingAnchor i, sub_sub]
  exact P.rules i

/-- An admitted region of the shortened test is an admitted region of
the earlier reference at the same numerical threshold. -/
theorem admittedRegion (i : ι) (sign : Bool) (j : Fin m) (region : PacketRegion) (far : RateThreshold m) :
    (A.test i).admittedRegion far sign j region ⊆ (P.reference.test i).admittedRegion far sign j region := by
  intro z hz
  have inside : z ∈ ((P.reference.test i).weaken P.fit).ownerRegion sign j region := by
    rw [← P.literal i]
    exact hz.1
  have cutLe : (P.reference.test i).workingAnchor - (R.backstep + reserve) ≤
      (A.test i).workingAnchor - R.backstep := by
    rw [P.workingAnchor]
    exact sub_le_sub_left (le_add_of_nonneg_right reserve0) _
  refine ⟨(P.reference.test i).ownerRegion_weaken_subset P.fit sign j region inside, cutLe.trans hz.2.1, ?_⟩
  rw [P.path]
  exact hz.2.2

/-- Changing only the finite demands preserves the literal restriction. -/
def withItems (S : PacketRequest m n k b) : AnalyticLiteralReference (A.withItems S) reserve reserve0 where
  reference := P.reference.withItems S
  angular := P.angular.elim fun p h => ⟨p, h.1, fun i => h.2 i⟩
  fit := ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, Finset.Subset.rfl, le_rfl, le_rfl, le_add_of_nonneg_right reserve0,
    Subset.rfl, Subset.rfl, fun _ h => h⟩
  literal i := by
    change (A.test i).withItems S = _
    rw [P.literal i]
    rfl
  rules := P.rules

/-- A longer angular family supplies the literal preparation of its own
reading tests. -/
def ofRestriction (reference : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve)
      (le_add_of_nonneg_right reserve0)) ι)
    (fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right reserve0)))
    (angular : reference.InAngularRooms)
    (rules : ∀ i, ExplicitRulesTo (reference.test i).path ((reference.test i).workingAnchor - (R.backstep + reserve))) :
    AnalyticLiteralReference (reference.weaken fit rfl) reserve reserve0 :=
  ⟨reference, angular, fit, fun _ => rfl, rules⟩

end AnalyticLiteralReference

#print axioms AnalyticLiteralReference.ofRestriction
#print axioms AnalyticLiteralReference.admittedRegion
#print axioms AnalyticLiteralReference.withItems

end Hilbert16.CleanRoom.PositiveAnalytic
