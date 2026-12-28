import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowComparisonAdmission
import Hilbert16.CleanRoom.Tools.RetestHistoryTaylorRestriction
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The later reading of a bounded-window graph family
Source: `04-calculus.tex:36–77,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι} {reserve : ℝ}

/-- Admission at the longer request is part of the literal preparation
of a graph family. The forward jets are bounded and their smallness is
read on the original anchor windows. -/
def WindowPreparedAdmission (branch : RealOrdinaryBranch room.problem)
    (A : ControlledPacketTests F b R ι) (reserve : ℝ) : Prop :=
  ∃ (nonnegative : 0 ≤ reserve)
    (B : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι),
    WindowAdmittedFamily branch B ∧
      ∃ fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)),
        ∀ i, A.test i = (B.test i).weaken fit

/-- A literal weakening of a longer admitted request is a prepared reading.
The test equations follow from the weakening itself. -/
theorem WindowPreparedAdmission.of_weaken (nonnegative : 0 ≤ reserve)
    {B : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι}
    (admitted : WindowAdmittedFamily branch B)
    (fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))) :
    WindowPreparedAdmission branch (B.weaken fit rfl) reserve :=
  ⟨nonnegative, B, admitted, fit, fun _ => rfl⟩

/-- The literal reading is window-admitted. Its earlier reference
keeps the actual test identities required by the sheet and paired
trial readers. -/
theorem WindowPreparedAdmission.readingAndLiteralReference (prepared : WindowPreparedAdmission branch A reserve) :
    WindowAdmittedFamily branch A ∧
      ∃ (nonnegative : 0 ≤ reserve) (D : PreparedBeforeData A reserve nonnegative)
        (fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
        ∀ i, A.test i = (D.reference.test i).weaken fit := by
  obtain ⟨nonnegative, B, held, fit, reads⟩ := prepared
  have later (i : ι) : (B.test i).workingAnchor - (R.backstep + reserve) ≤ (A.test i).workingAnchor - R.backstep := by
    rw [reads i]
    exact sub_le_sub_left (le_add_of_nonneg_right nonnegative) _
  refine ⟨⟨ControlledPacketTests.InAngularRooms.of_refines fit reads held.angular,
    held.taylor.map (OrdinaryTaylorControl.restrict_refinement fit reads), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i t past inside
    have refs := held.references i t ((later i).trans past)
    rw [reads i] at inside ⊢
    exact refs inside
  · intro i t past
    have free := held.free i t ((later i).trans past)
    rw [reads i]
    exact free
  · intro i
    have h : ExplicitRulesTo (B.test i).path ((A.test i).workingAnchor - R.backstep) :=
      (show ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - (R.backstep + reserve))
        from held.explicit i).mono (later i)
    rw [reads i] at h ⊢
    exact h
  · intro i u past
    have h := held.floor i u (((B.test i).geometry_backstep.trans_le (later i)).trans_lt
      ((A.test i).geometry_backstep.symm.trans_lt past))
    rw [reads i]
    exact h
  · refine ⟨nonnegative, {
      reference := B
      angular := held.angular
      workingAnchor := fun i => by rw [reads i]; rfl
      sidePower := fun i => by rw [reads i]; rfl
      freeLog := fun i => by rw [reads i]; rfl
      anchor := fun i => by rw [reads i]; rfl
      marks := fun i => by rw [reads i]; rfl
      backgrounds := fun i => by rw [reads i]; exact fun _ _ => rfl
      retainedJoin := fun i j _ => by rw [reads i]; exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
      usable := ?_
      explicit := fun i => by rw [reads i, sub_sub]; exact held.explicit i
      floor := held.floor }, fit, reads⟩
    intro i sign j z usable
    rw [reads i] at usable
    exact ⟨(B.test i).weaken_domain_subset fit usable.1, usable.2⟩

/-- The window admission and the existence of an earlier reference. -/
theorem WindowPreparedAdmission.readingAndReference (prepared : WindowPreparedAdmission branch A reserve) :
    WindowAdmittedFamily branch A ∧ PreparedBefore A reserve := by
  obtain ⟨reading, nonnegative, D, _, _⟩ := prepared.readingAndLiteralReference
  exact ⟨reading, nonnegative, ⟨D⟩⟩

#print axioms WindowPreparedAdmission.of_weaken
#print axioms WindowPreparedAdmission.readingAndLiteralReference
#print axioms WindowPreparedAdmission.readingAndReference

end Hilbert16.CleanRoom
