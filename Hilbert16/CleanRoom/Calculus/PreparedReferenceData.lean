import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphRayRates
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The selected reference family for the longer interval required by a
finite request. The earlier preparation keeps the free functions and the
backgrounds on the reading ray and retains its usable band points. -/
structure PreparedReferenceData (A : ControlledPacketTests F b R ι) (reserve : ℝ) (nonnegative : 0 ≤ reserve) where
  reference : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι
  workingAnchor : ∀ i, (reference.test i).workingAnchor = (A.test i).workingAnchor
  freeLog : ∀ i, (reference.test i).path.freeLog = (A.test i).path.freeLog
  anchor : ∀ i, (reference.test i).path.anchor = (A.test i).path.anchor
  marks : ∀ i, (reference.test i).path.uncappedAnchor = (A.test i).path.uncappedAnchor
  backgrounds : ∀ i, EqOn (reference.test i).path.referenceBackground (A.test i).path.referenceBackground
    (Ioi ((A.test i).workingAnchor - R.backstep))
  usable : ∀ i sign j, usablePacketBand (A.test i) sign j ⊆ usablePacketBand (reference.test i) sign j
  explicit : ∀ i, ExplicitRulesTo (reference.test i).path ((A.test i).workingAnchor - R.backstep - reserve)
def PreparedBeforeData.toPreparedReferenceData {A : ControlledPacketTests F b R ι}
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (P : PreparedBeforeData A reserve nonnegative) :
    PreparedReferenceData A reserve nonnegative where
  reference := P.reference
  workingAnchor := P.workingAnchor
  freeLog := P.freeLog
  anchor := P.anchor
  marks := P.marks
  backgrounds := P.backgrounds
  usable := P.usable
  explicit := P.explicit

instance {A : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve} :
    Coe (PreparedBeforeData A reserve nonnegative) (PreparedReferenceData A reserve nonnegative) :=
  ⟨PreparedBeforeData.toPreparedReferenceData⟩

theorem PreparedReferenceData.cut {A : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    (P : PreparedReferenceData A reserve nonnegative) (i : ι) :
    (P.reference.test i).geometry.commonStart = (A.test i).workingAnchor - R.backstep - reserve := by
  rw [(P.reference.test i).geometry_backstep, P.workingAnchor, sub_sub]
  rfl

theorem PreparedReferenceData.rateAgreement {A : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    (P : PreparedReferenceData A reserve nonnegative) (i : ι) (e : RateExpression m) :
    EqOn (e.eval (P.reference.test i).path) (e.eval (A.test i).path) (Ici ((A.test i).workingAnchor - R.backstep)) := by
  have earlier : (P.reference.test i).path.start ≤ (A.test i).workingAnchor - R.backstep := by
    have h := (P.reference.test i).path_backstep
    rw [← (P.reference.test i).geometry_backstep, P.cut] at h
    exact h.trans (sub_le_self _ nonnegative)
  exact rateExpression_eqOn_ray
    (referenceLog_eqOn_ray earlier (A.test i).path_backstep (P.freeLog i) (P.backgrounds i)) (P.anchor i) e

theorem PreparedReferenceData.explicitAtCut {A : ControlledPacketTests F b R ι}
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (P : PreparedReferenceData A reserve nonnegative) (i : ι) :
    ExplicitRulesTo (P.reference.test i).path ((P.reference.test i).workingAnchor - (R.backstep + reserve)) := by
  have cut := (P.reference.test i).geometry_backstep
  change (P.reference.test i).geometry.commonStart = (P.reference.test i).workingAnchor - (R.backstep + reserve) at cut
  rw [← cut, P.cut]
  exact P.explicit i

/-- A family prepared on the longer interval pays the reserve of its own
restriction to the reading request. -/
def preparedReference_of_restriction {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    {Q : PacketRequest m n k b} (long : Q = R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))
    (B : ControlledPacketTests F b Q ι) (fit : R.Refines Q) (order : R.taylorOrder = Q.taylorOrder)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - Q.backstep)) :
    PreparedReferenceData (B.weaken fit order) reserve nonnegative := by
  subst Q
  refine {
    reference := B
    workingAnchor := fun _ => rfl
    freeLog := fun _ => rfl
    anchor := fun _ => rfl
    marks := fun _ => rfl
    backgrounds := fun _ _ _ => rfl
    usable := fun i _ _ _ h => ⟨(B.test i).weaken_domain_subset fit h.1, h.2⟩
    explicit := fun i => by
      change ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - R.backstep - reserve)
      rw [sub_sub]
      exact explicit i }

#print axioms PreparedBeforeData.toPreparedReferenceData
#print axioms PreparedReferenceData.rateAgreement
#print axioms preparedReference_of_restriction

end Hilbert16.CleanRoom
