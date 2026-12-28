import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowLowerOrderCut
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # A literal reading through a lower-order earlier admission -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {W high : PacketRequest m n k b}
  {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀} {ι : Type}
  {A : ControlledPacketTests F b₀ R ι} {X : WindowFrameTrials V.chart near order A}

/-- Lower the Taylor order at the selected earlier cut before reading the
working family. The working trials are the literal weakening of a carried
admission, with the original free paths, tests and threshold.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77,795–812`. -/
theorem _root_.Hilbert16.CleanRoom.WindowFrameServing.exists_lowerAdmission
    (long : WindowFrameServing V.chart V.mark V.power high X)
    {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (fit : (W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)).Refines high)
    (read : W.Refines (W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (angles : high.maximumJoinEpsilon = W.maximumJoinEpsilon)
    (paid : W.taylorOrder ≤ high.jetOrder)
    (explicit : ∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - high.backstep))
    (late : ∀ i, (long.actual.test i).workingAnchor - W.backstep < (X.point i).re) :
    ∃ (earlier : WindowFrameServing V.chart V.mark V.power
          (W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)) X)
      (reading : WindowFrameServing V.chart V.mark V.power W X),
      V.carrier.Carries earlier.actual ∧
      reading.actual = earlier.actual.weaken read rfl ∧
      (∀ i, reading.actual.test i = (long.actual.test i).weaken (read.trans fit)) ∧
      reading.actual.threshold = long.actual.threshold := by
  let admission := W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  have past (i : ι) : (long.actual.test i).workingAnchor - admission.backstep < (X.point i).re :=
    (sub_le_sub_left (le_add_of_nonneg_right nonnegative) _).trans_lt (late i)
  let earlier : WindowFrameServing V.chart V.mark V.power admission X :=
    long.atLowerOrderCut fit angles paid past
  let reading : WindowFrameServing V.chart V.mark V.power W X :=
    WindowFrameServing.atReadingCut (reserve0 := nonnegative) earlier read late
  refine ⟨earlier, reading, ?_, rfl, ?_, rfl⟩
  · apply V.carrier_carries.mpr
    refine ⟨?_, fun i => (earlier.side_power i).le, earlier.references, earlier.taylor⟩
    intro i
    exact (explicit i).mono (sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _)
  · intro i
    exact (long.actual.test i).weaken_trans read fit

/-- A frame may read the same tests through a different family presentation.
The accompanying angular and Taylor receipts apply to that presentation.
The trial's marks, point inputs, and reads stay fixed. -/
def _root_.Hilbert16.CleanRoom.WindowFrameServing.withSameTrialFamily
    (S : WindowFrameServing V.chart V.mark V.power W X)
    (B : ControlledPacketTests F b W ι) (same : ∀ i, B.test i = S.actual.test i)
    (threshold : B.threshold = S.actual.threshold)
    (angular : B.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl B W.taylorOrder)) :
    WindowFrameServing V.chart V.mark V.power W X := by
  let seed (i : ι) : PacketFlagEvaluation V.chart (B.test i) := (same i).symm ▸ S.seed i
  have lifts (i : ι) : (seed i).lift = (S.seed i).lift := by
    have cast_lift {T T' : PacketTest F n b W} (h : T = T') (s : PacketFlagEvaluation V.chart T) :
        (h ▸ s : PacketFlagEvaluation V.chart T').lift = s.lift := by cases h; rfl
    exact cast_lift _ _
  refine {
    actual := B
    free_log := fun i => by rw [same i]; exact S.free_log i
    anchor := fun i => by rw [same i]; exact S.anchor i
    marks := fun i => by rw [same i]; exact S.marks i
    free_reference := fun i l => by rw [same i]; exact S.free_reference i l
    joins := fun i => by rw [same i]; exact S.joins i
    side_power := fun i => by rw [same i]; exact S.side_power i
    buffers := fun i => by rw [same i]; exact S.buffers i
    ordinary := fun i => by rw [same i]; exact S.ordinary i
    started := fun i => by rw [same i]; exact S.started i
    before := fun i => by rw [same i]; exact S.before i
    references := ?_
    logarithm_eq := fun i l => by rw [same i]; exact S.logarithm_eq i l
    rate_eq := fun i l => by rw [same i]; exact S.rate_eq i l
    usable := fun i => by rw [same i]; exact S.usable i
    clear := fun i p => by rw [same i]; exact S.clear i p
    threshold_rateGap := by rw [threshold]; exact S.threshold_rateGap
    ready := fun i => by rw [threshold, same i]; exact S.ready i
    angular := angular
    taylor := taylor
    seed := seed
    lifts := fun i => (lifts i).trans (S.lifts i)
    real_lift := fun i sign t => by rw [lifts i, same i]; exact S.real_lift i sign t
    growth := S.growth
    growth_pos := S.growth_pos
    grows := S.grows }
  intro i t
  rw [same i]
  exact S.references i t

/-- Enlarge the reading backstep within the earlier request while keeping
its other controls and demands. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.Refines.extend_readingBackstep
    (fit : W.Refines high) {backstep : ℝ} (longer : W.backstep ≤ backstep) (within : backstep ≤ high.backstep) :
    (W.withBackstep backstep longer).Refines high := by
  obtain ⟨labels, uses, joins, bounds, side, angles, transitions, normalized, jets, taylor, _, small, large,
    domains⟩ := fit
  exact ⟨labels, uses, joins, bounds, side, angles, transitions, normalized, jets, taylor, within, small, large, domains⟩

/-- At the original trial points, the reading family is the literal cut of
the earlier carried admission, with the original serving's marked seeds.
Source: `04-calculus.tex:42–77,795–812`. -/
theorem _root_.Hilbert16.CleanRoom.WindowFrameServing.exists_sameTrialsFromAdmission
    {near' : Set (ComplexSpace n)} {order' n₁ : ℕ} {b₁ : Space n₁} {R' : PacketRequest m n₁ k b₁}
    {B : ControlledPacketTests F b₁ R' ι} {Y : WindowFrameTrials V.chart near' order' B}
    (long : WindowFrameServing V.chart V.mark V.power high X)
    (work : WindowFrameServing V.chart V.mark V.power W Y)
    {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (fit : (W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)).Refines high)
    (read : W.Refines (W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (angles : high.maximumJoinEpsilon = W.maximumJoinEpsilon) (paid : W.taylorOrder ≤ high.jetOrder)
    (explicit : ∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - high.backstep))
    (same : ∀ i, work.actual.test i = (long.actual.test i).weaken (read.trans fit))
    (threshold : work.actual.threshold = long.actual.threshold)
    (points : ∀ i, X.point i = Y.point i) :
    ∃ (admission : WindowFrameServing V.chart V.mark V.power
          (W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)) X)
      (reader : WindowFrameServing V.chart V.mark V.power W Y),
      V.carrier.Carries admission.actual ∧
      reader.actual = admission.actual.weaken read rfl ∧
      (∀ i, reader.actual.test i = work.actual.test i) ∧
      reader.actual.threshold = work.actual.threshold := by
  have late (i : ι) : (long.actual.test i).workingAnchor - W.backstep < (X.point i).re := by
    have ready := work.before i
    rw [same i, ((long.actual.test i).weaken (read.trans fit)).geometry_backstep] at ready
    exact (points i).symm ▸ ready
  obtain ⟨admission, reading, carried, literal, tests, levels⟩ :=
    long.exists_lowerAdmission nonnegative fit read angles paid explicit late
  have sameTests (i : ι) := (tests i).trans (same i).symm
  have sameThreshold := levels.trans threshold.symm
  let reader := work.withSameTrialFamily reading.actual sameTests sameThreshold reading.angular reading.taylor
  exact ⟨admission, reader, carried, literal, sameTests, sameThreshold⟩

#print axioms Hilbert16.Blueprint.PacketRequest.Refines.extend_readingBackstep
#print axioms Hilbert16.CleanRoom.WindowFrameServing.withSameTrialFamily
#print axioms Hilbert16.CleanRoom.WindowFrameServing.exists_sameTrialsFromAdmission

#print axioms Hilbert16.CleanRoom.WindowFrameServing.exists_lowerAdmission

end Hilbert16.CleanRoom.JointGrowth
