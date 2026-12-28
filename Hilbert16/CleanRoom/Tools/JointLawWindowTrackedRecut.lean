import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # Exact later cuts of a bounded tracked answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- The fixed scalar answer on the same bounded strip at selected later
cuts. It keeps both the actual path and its ordinary functions. The
reply supplies growth and derivative bounds on the restricted family.
Source: `03-separation.tex:91–112,142–172`, `04-calculus.tex:46–77,95–127,223–241`. -/
theorem WindowTrackedFamily.exists_recutReply
    (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    {A : ControlledPacketTests F b (P.working a) ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (T : WindowTrackedFamily V near growth A E)
    (anchor : ι → ℝ) (later : ∀ i, (A.test i).workingAnchor ≤ anchor i) :
    ∃ B : ControlledPacketStartRestriction A (fun i => anchor i - (P.working a).backstep) anchor,
      ∃ (seed : ∀ i, PacketFlagEvaluation C (B.family.test i)) (Y : FlagPacketResponse B.family seed),
        Y.family = B.family ∧ WindowTrackedFamily V near growth Y.family Y.evaluation ∧
        ∀ i, (seed i).lift = (E i).lift := by
  obtain ⟨O, box, whole, refs, compact, inside, range, ordinary, started, slow⟩ := T.strips
  obtain ⟨p, low, high, power⟩ := T.power
  obtain ⟨B, seed, angular, taylor, _, lifts⟩ :=
    contextTests_reanchor_at_order A T.angular (fun i => (E i).flag) T.taylor anchor later
  have cut (i : ι) : (A.test i).workingAnchor - (P.working a).backstep ≤
      (B.family.test i).workingAnchor - (P.working a).backstep := by
    rw [(B.tests i).anchor]
    exact sub_le_sub_right (later i) _
  have input (i : ι) (u : ℝ) :
      packetRealSourcePath (B.family.test i) u = packetRealSourcePath (A.test i) u := by
    unfold packetRealSourcePath
    rw [(B.tests i).ordinary, (B.tests i).path]
  have refsB : FrameReferences V.chart B.family := by
    intro i u past
    rw [input i u, (B.tests i).path]
    exact refs i u ((cut i).trans_lt past)
  have explicit (i : ι) : ExplicitPath (B.family.test i).path
      ((B.family.test i).workingAnchor - (P.working a).backstep) :=
    (B.tests i).path.symm ▸ (T.explicit i).mono (cut i)
  have powerB (i : ι) : (B.family.test i).geometry.sidePower = p := (B.tests i).sidePower.trans (power i)
  have carried := V.carrier_carries.mpr
    ⟨fun i => (explicit i).rulesTo, fun i => (powerB i).trans_le high, refsB, taylor⟩
  obtain ⟨Y, family, _, labels, _⟩ := P.reply a ι B.family angular carried seed
  have stripB : ∃ (O : StripTests n b ι) (box : Set (ComplexSpace n)),
      (∀ i, (B.family.test i).path.domain = univ) ∧ FrameReferences V.chart B.family ∧
      IsCompact box ∧ box ⊆ near ∧ (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) ∧
      (∀ i, (B.family.test i).ordinary = O.test (P.working a).jetOrder i) ∧
      (∀ i, O.start i ≤ (B.family.test i).workingAnchor - (P.working a).backstep) ∧
      O.SlowAbout (fun i => (B.family.test i).path.anchor)
        (fun i => (B.family.test i).workingAnchor - (P.working a).backstep) := by
    refine ⟨O, box, fun i => (B.tests i).path.symm ▸ whole i, refsB, compact, inside, range,
      fun i => (B.tests i).ordinary.trans (ordinary i), fun i => (started i).trans (cut i), ?_⟩
    rw [show (fun i => (B.family.test i).path.anchor) = fun i => (A.test i).path.anchor from
      funext fun i => congrArg FreePath.anchor (B.tests i).path]
    exact slow.later cut
  have marked (i : ι) : (Y.evaluation i).lift = V.mark (Y.family.test i).path.freeLog := by
    have same : (Y.evaluation i).lift = (seed i).lift := funext fun sign => funext fun j => Y.lifts i sign j
    rw [same, (lifts i).1]
    change (E i).lift = _
    rw [T.lifts i, ← (Y.same_inputs i).1, (B.tests i).path]
  exact ⟨B, seed, Y, family, ⟨family.symm ▸ stripB, family.symm ▸ explicit,
    family.symm ▸ angular, family.symm ▸ taylor, marked,
    ⟨p, low, high, fun i => (Y.side_power i).trans (powerB i)⟩, labels⟩, fun i => (lifts i).1⟩

#print axioms WindowTrackedFamily.exists_recutReply

end Hilbert16.CleanRoom.JointGrowth
