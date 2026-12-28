import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ServedJets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Representatives of a served chart at the real columns of trials

A chart which serves its frame gives, at a far trial of the first band, a served test whose ordinary test is the strip
test of the trial; its first-band room contains the real column of the trial point, and there the backgrounds of the
chart have a representative at the mark of the trial which contains the input of the served test.
Source: `02-flags.tex:305–364,659–697`; `04-calculus.tex:93–122,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- At a given side weight and lead of the service. In one neighbourhood: At the real column of every first-band trial served with a lead fixed with the request a served chart has a representative of each background at the
mark of the trial, which contains the input of the served test of the trial.
Source: `02-flags.tex:305–364,659–697`; `04-calculus.tex:93–122,795–855`. -/
theorem JointGrowth.ServesRequestAt.realColumnAt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {W : PacketRequest m n k b} {jets : ℕ}
    {side lead : ℝ} (lead0 : 0 ≤ lead)
    (families : JointGrowth.ServesRequestAt C mark order power near jets W side lead) :
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i, X.ServedWith far lead i →
          (X.band i).val = 0 →
          ∃ T : PacketTest F n b W, T.path.freeLog = (A.test i).path.freeLog ∧
            T.ordinary = X.tests.test W.jetOrder i ∧
            (∀ sign, mark (A.test i).path.freeLog sign C.firstBand =
              C.realLift (packetRealSourcePath T (X.point i).re)) ∧
            (∀ l, ∃ r : (C.background (X.sign i) (X.band i) l).Representative,
              (C.background (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
              T.input ((X.point i).re : ℂ) ∈ (C.background (X.sign i) (X.band i) l).domain r) ∧
            ((X.point i).re : ℂ) ∈ (T.geometry.determination (X.sign i) (X.band i)).domain ∧
            (∀ l (r : (C.background (X.sign i) (X.band i) l).Representative),
              (C.background (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) →
              T.input ((X.point i).re : ℂ) ∈ (C.background (X.sign i) (X.band i) l).domain r →
              (C.background (X.sign i) (X.band i) l).value r (T.input ((X.point i).re : ℂ)) =
                (T.geometry.determination (X.sign i) (X.band i)).background ((X.point i).re : ℂ) l) ∧
            ∀ l, ∃ r : (C.logarithm (X.sign i) (X.band i) l).Representative,
              (C.logarithm (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
              T.input ((X.point i).re : ℂ) ∈ (C.logarithm (X.sign i) (X.band i) l).domain r ∧
              (C.logarithm (X.sign i) (X.band i) l).value r (T.input ((X.point i).re : ℂ)) =
                (T.geometry.determination (X.sign i) (X.band i)).logarithm l ((X.point i).re : ℂ) := by
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  obtain ⟨first, commonFirst, admits⟩ := families A weight joins jet taylor back angular tuned inner less powers X held fit
  let κ := {i // X.ServedWith first lead i}
  obtain ⟨S⟩ := admits κ Subtype.val fun a => a.property
  refine ⟨first, commonFirst, fun i ready zero => ?_⟩
  let a : κ := ⟨i, ready⟩
  let T := S.actual.test a
  have lifts : (S.seed a).lift = mark (A.test i).path.freeLog := S.lifts a
  have cut : T.workingAnchor - W.backstep < (X.point i).re := by
    rw [← T.geometry_backstep]
    exact S.before a
  have inRoom : ((X.point i).re : ℂ) ∈ (T.geometry.room (X.sign i) (X.band i)).domain :=
    T.root_ray_of_cut_lt (X.band i) zero (X.sign i) cut
  have realLift (sign : Bool) : mark (A.test i).path.freeLog sign C.firstBand =
      C.realLift (packetRealSourcePath T (X.point i).re) := by
    rw [← congrFun (congrFun lifts sign) C.firstBand]
    exact S.real_lift a sign _ cut
  refine ⟨T, S.free_log a, S.ordinary a, realLift, fun l => ?_, T.geometry.domain_inside _ _ inRoom,
    fun l r tag mem => ?_, fun l => ?_⟩
  · obtain ⟨V, r, _, hu, tag, read⟩ :=
      ((S.seed a).background (X.sign i) (X.band i) l).locally_represented _ inRoom
    exact ⟨r, tag.trans (((S.seed a).background_lift (X.sign i) (X.band i) l).trans
      (congrFun (congrFun lifts (X.sign i)) (X.band i))), (read _ ⟨hu, inRoom⟩).1⟩
  · obtain ⟨V, r₀, _, hu, tag₀, read⟩ :=
      ((S.seed a).background (X.sign i) (X.band i) l).locally_represented _ inRoom
    obtain ⟨dom, jets⟩ := read _ ⟨hu, inRoom⟩
    have h := (jets []).symm.trans ((S.seed a).background_identity (X.sign i) (X.band i) l _ inRoom)
    change (C.background (X.sign i) (X.band i) l).value r₀ (T.input ((X.point i).re : ℂ)) = _ at h
    rw [← h]
    have tag₀' := tag₀.trans (((S.seed a).background_lift (X.sign i) (X.band i) l).trans
      (congrFun (congrFun lifts (X.sign i)) (X.band i)))
    exact (C.background (X.sign i) (X.band i) l).overlap r r₀ (tag.trans tag₀'.symm) ⟨mem, dom⟩
  · obtain ⟨V, r, _, hu, tag, read⟩ :=
      ((S.seed a).logarithm (X.sign i) (X.band i) l).locally_represented _ inRoom
    obtain ⟨dom, jets⟩ := read _ ⟨hu, inRoom⟩
    have h := (jets []).symm.trans ((S.seed a).logarithm_identity (X.sign i) (X.band i) l _ inRoom)
    change (C.logarithm (X.sign i) (X.band i) l).value r (T.input ((X.point i).re : ℂ)) = _ at h
    exact ⟨r, tag.trans (((S.seed a).logarithm_lift (X.sign i) (X.band i) l).trans
      (congrFun (congrFun lifts (X.sign i)) (X.band i))), dom, h⟩

/-- In one neighbourhood: At the real column of every first-band trial served with a lead fixed with the request a served chart has a representative of each background at the
mark of the trial, which contains the input of the served test of the trial.
Source: `02-flags.tex:305–364,659–697`; `04-calculus.tex:93–122,795–855`. -/
theorem JointGrowth.ServesRequestIn.realColumnAt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {W : PacketRequest m n k b} {jets : ℕ}
    (serve : JointGrowth.ServesRequestWith C mark order power near jets W) :
    ∃ side lead : ℝ, 0 ≤ lead ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i, X.ServedWith far lead i →
          (X.band i).val = 0 →
          ∃ T : PacketTest F n b W, T.path.freeLog = (A.test i).path.freeLog ∧
            T.ordinary = X.tests.test W.jetOrder i ∧
            (∀ sign, mark (A.test i).path.freeLog sign C.firstBand =
              C.realLift (packetRealSourcePath T (X.point i).re)) ∧
            (∀ l, ∃ r : (C.background (X.sign i) (X.band i) l).Representative,
              (C.background (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
              T.input ((X.point i).re : ℂ) ∈ (C.background (X.sign i) (X.band i) l).domain r) ∧
            ((X.point i).re : ℂ) ∈ (T.geometry.determination (X.sign i) (X.band i)).domain ∧
            (∀ l (r : (C.background (X.sign i) (X.band i) l).Representative),
              (C.background (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) →
              T.input ((X.point i).re : ℂ) ∈ (C.background (X.sign i) (X.band i) l).domain r →
              (C.background (X.sign i) (X.band i) l).value r (T.input ((X.point i).re : ℂ)) =
                (T.geometry.determination (X.sign i) (X.band i)).background ((X.point i).re : ℂ) l) ∧
            ∀ l, ∃ r : (C.logarithm (X.sign i) (X.band i) l).Representative,
              (C.logarithm (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
              T.input ((X.point i).re : ℂ) ∈ (C.logarithm (X.sign i) (X.band i) l).domain r ∧
              (C.logarithm (X.sign i) (X.band i) l).value r (T.input ((X.point i).re : ℂ)) =
                (T.geometry.determination (X.sign i) (X.band i)).logarithm l ((X.point i).re : ℂ) := by
  obtain ⟨side, lead, lead0, families⟩ := serve
  exact ⟨side, lead, lead0, JointGrowth.ServesRequestAt.realColumnAt lead0 families⟩

/-- At the real column of every first-band trial served with a lead fixed with the request a served chart has a representative of each background at the
mark of the trial, which contains the input of the served test of the trial.
Source: `02-flags.tex:305–364,659–697`; `04-calculus.tex:93–122,795–855`. -/
theorem ServesFrame.realColumnAt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (serve : ServesFrame C mark order power) (T : ℕ) (W : PacketRequest m n k b)
    (jetW : W.jetOrder ≤ T) (taylorW : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ serve.ceiling T j) :
    ∃ (near : Set (ComplexSpace n)) (side lead : ℝ) (jets : ℕ), IsOpen near ∧ complexify b ∈ near ∧ 0 ≤ lead ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i, X.ServedWith far lead i →
          (X.band i).val = 0 →
          ∃ T : PacketTest F n b W, T.path.freeLog = (A.test i).path.freeLog ∧
            T.ordinary = X.tests.test W.jetOrder i ∧
            (∀ sign, mark (A.test i).path.freeLog sign C.firstBand =
              C.realLift (packetRealSourcePath T (X.point i).re)) ∧
            (∀ l, ∃ r : (C.background (X.sign i) (X.band i) l).Representative,
              (C.background (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
              T.input ((X.point i).re : ℂ) ∈ (C.background (X.sign i) (X.band i) l).domain r) ∧
            ((X.point i).re : ℂ) ∈ (T.geometry.determination (X.sign i) (X.band i)).domain ∧
            (∀ l (r : (C.background (X.sign i) (X.band i) l).Representative),
              (C.background (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) →
              T.input ((X.point i).re : ℂ) ∈ (C.background (X.sign i) (X.band i) l).domain r →
              (C.background (X.sign i) (X.band i) l).value r (T.input ((X.point i).re : ℂ)) =
                (T.geometry.determination (X.sign i) (X.band i)).background ((X.point i).re : ℂ) l) ∧
            ∀ l, ∃ r : (C.logarithm (X.sign i) (X.band i) l).Representative,
              (C.logarithm (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
              T.input ((X.point i).re : ℂ) ∈ (C.logarithm (X.sign i) (X.band i) l).domain r ∧
              (C.logarithm (X.sign i) (X.band i) l).value r (T.input ((X.point i).re : ℂ)) =
                (T.geometry.determination (X.sign i) (X.band i)).logarithm l ((X.point i).re : ℂ) := by
  obtain ⟨near, side, lead, jets, opened, inside, lead0, families⟩ := (serve.at T W jetW taylorW below).own
  obtain ⟨side', lead', lead0', h⟩ := JointGrowth.ServesRequestIn.realColumnAt
    (JointGrowth.ServesStartsWith.requestWith (jets := jets) ⟨side, lead, lead0, families⟩)
  exact ⟨near, side', lead', jets, opened, inside, lead0', h⟩

#print axioms JointGrowth.ServesRequestAt.realColumnAt
#print axioms JointGrowth.ServesRequestIn.realColumnAt

end Hilbert16.CleanRoom
