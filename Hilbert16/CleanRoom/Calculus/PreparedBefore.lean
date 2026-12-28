import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphRayRates
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared interval before a working cut
Source: `02-flags.tex:288–322,502–508`; `04-calculus.tex:34–77,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

theorem PreparedBeforeData.cut {A : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    (P : PreparedBeforeData A reserve nonnegative) (i : ι) :
    (P.reference.test i).geometry.commonStart = (A.test i).workingAnchor - R.backstep - reserve := by
  rw [(P.reference.test i).geometry_backstep, P.workingAnchor, sub_sub]
  rfl

theorem PreparedBeforeData.rateAgreement {A : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    (P : PreparedBeforeData A reserve nonnegative) (i : ι) (e : RateExpression m) :
    EqOn (e.eval (P.reference.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R.backstep)) := by
  have earlier : (P.reference.test i).path.start ≤ (A.test i).workingAnchor - R.backstep := by
    have h := (P.reference.test i).path_backstep
    rw [← (P.reference.test i).geometry_backstep, P.cut] at h
    exact h.trans (sub_le_self _ nonnegative)
  exact rateExpression_eqOn_ray
    (referenceLog_eqOn_ray earlier (A.test i).path_backstep (P.freeLog i) (P.backgrounds i)) (P.anchor i) e

/-- A family prepared on the longer interval pays the reserve of its own
restriction to the reading request. -/
def PreparedBeforeData.ofRestriction {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (B : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι)
    (fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (order : R.taylorOrder = (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)).taylorOrder)
    (angular : B.InAngularRooms)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - (R.backstep + reserve)))
    (floor : FloorAfterStarts B) : PreparedBeforeData (B.weaken fit order) reserve nonnegative where
    reference := B
    angular := angular
    sidePower := fun _ => rfl
    workingAnchor := fun _ => rfl
    freeLog := fun _ => rfl
    anchor := fun _ => rfl
    marks := fun _ => rfl
    backgrounds := fun _ _ _ => rfl
    usable := fun i _ _ _ h => ⟨(B.test i).weaken_domain_subset fit h.1, h.2⟩
    retainedJoin := fun _ _ _ => ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
    explicit := fun i => by
      change ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - R.backstep - reserve)
      rw [sub_sub]
      exact explicit i
    floor := floor

theorem preparedBefore_of_restriction {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    {Q : PacketRequest m n k b} (long : Q = R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))
    (B : ControlledPacketTests F b Q ι) (fit : R.Refines Q) (order : R.taylorOrder = Q.taylorOrder)
    (angular : B.InAngularRooms)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - Q.backstep))
    (floor : FloorAfterStarts B) : PreparedBefore (B.weaken fit order) reserve := by
  subst Q
  exact ⟨nonnegative, ⟨PreparedBeforeData.ofRestriction nonnegative B fit order angular explicit floor⟩⟩

#print axioms preparedBefore_of_restriction
#print axioms PreparedBeforeData.rateAgreement

end Hilbert16.CleanRoom
