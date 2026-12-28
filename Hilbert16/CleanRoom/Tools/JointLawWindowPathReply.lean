import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # The scalar answer on the same bounded tracked paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- The selected answer replies on a tracked bounded strip with the same
family, lifts, differentiated bounds and label growth.
Source: `03-separation.tex:78–112,142–172`; `04-calculus.tex:46–77,95–127,223–241`. -/
theorem WindowTrackedPath.reply (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    {A : ControlledPacketTests F b (P.working a) ι} {O : StripTests n b ι}
    (T : WindowTrackedPath V near A O box) (angular : A.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl A (P.working a).taylorOrder))
    {power : ℝ} (low : 2 < power) (high : power ≤ V.power)
    (powers : ∀ i, (A.test i).geometry.sidePower = power)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog) :
    ∃ Y : FlagPacketResponse A seed, Y.family = A ∧
      WindowTrackedFamily V near growth Y.family Y.evaluation ∧
      ∃ far, CommonFar A far ∧ ResponseAtTargets Y far := by
  have carried : V.carrier.Carries A := V.carrier_carries.mpr
    ⟨T.rulesTo, fun i => (powers i).trans_le high, T.references, taylor⟩
  obtain ⟨Y, family, _, labels, far, common, targets, _⟩ := P.reply a ι A angular carried seed
  have own (i : ι) : (Y.evaluation i).lift = V.mark (Y.family.test i).path.freeLog := by
    have same : (Y.evaluation i).lift = (seed i).lift := funext fun sign => funext fun j => Y.lifts i sign j
    rw [same, lifts i, (Y.same_inputs i).1]
  have strip : ∃ (O : StripTests n b ι) (box : Set (ComplexSpace n)),
      (∀ i, (A.test i).path.domain = univ) ∧ FrameReferences V.chart A ∧
        IsCompact box ∧ box ⊆ near ∧ (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) ∧
        (∀ i, (A.test i).ordinary = O.test (P.working a).jetOrder i) ∧
        (∀ i, O.start i ≤ (A.test i).workingAnchor - (P.working a).backstep) ∧
        O.SlowAbout (fun i => (A.test i).path.anchor) (fun i => (A.test i).workingAnchor - (P.working a).backstep) :=
    ⟨O, box, T.whole, T.references, T.compact, T.inside, T.range, T.ordinary, T.started, T.slow⟩
  exact ⟨Y, family, ⟨family.symm ▸ strip, family.symm ▸ T.explicit,
    family.symm ▸ angular, family.symm ▸ taylor, own,
    ⟨power, low, high, fun i => (Y.side_power i).trans (powers i)⟩, labels⟩, far, common, targets⟩

#print axioms WindowTrackedPath.reply

end Hilbert16.CleanRoom.JointGrowth
