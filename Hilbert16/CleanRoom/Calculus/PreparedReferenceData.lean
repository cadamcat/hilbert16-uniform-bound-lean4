import Hilbert16.CleanRoom.Calculus.PreparedBefore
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

end Hilbert16.CleanRoom
