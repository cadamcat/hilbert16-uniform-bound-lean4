import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedGoodSuccessor
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowAngles
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowPhase
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowRaySamplesWithSide
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawPaidCommonJoinSupports
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.RequestRooms.AngularRooms
/-! # The prescribed geometry of a selected scalar answer

The actual ray samples and the actual scalar reply give the phase and
collar comparison needed to read the same later window. The common shift
only uses the selected history length and working backstep.
Source: 02-flags.tex:581–634; 03-separation.tex:91–112,142–147,278–290;
04-calculus.tex:34–77,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 3200000 in
/-- With the prescribed angles of the selected admission, the ray service
on the old paths gives a later window with all the retained join data. -/
theorem selectedWindowGeometry_at_prescribedVector
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    (word : [] ∈ (P.working a).derivatives) (orders : (P.admission a).taylorOrder ≤ (P.admission a).jetOrder)
    {A : ControlledPacketTests F b R ℕ} {E : ∀ i, PacketFlagEvaluation C (A.test i)}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog)
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j)
    (angles : ∀ i j, j ∈ R.retainedJoins → angle j = (A.test i).geometry.epsilon j)
    {history weight power : ℝ} (history0 : 0 ≤ history) (low : 2 ≤ power) (high : power ≤ V.power)
    (serve : WindowRaySamplesAtAngles V near (P.admission a) angle history weight A O box) :
    let W := P.admission a
    ∃ (N : ℕ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      LaterWindowAtSelectedContours V near (O.reindex fun q => q + N) box R.retainedJoins
        (A.reindex fun q => q + N) (fun i => E (i + N)) (history + 2 * W.backstep + 3) power B seed ∧
      ∀ i, (B.test i).geometry.epsilon = angle ∧ (B.test i).geometry.sideWeight = weight := by
  dsimp only
  let W := P.admission a
  obtain ⟨N, index, B, seed, indices, tests, tracked, angular, rates, taylor, widths, _, geometry⟩ :=
    T.exists_paid_retained_tail_at_vector history0 angle angle0 serve forward far E lifts low high closedBefore angles 0
  have indexEq : index = fun q => q + N := funext indices
  subst index
  have covers (i : ℕ) (sign : Bool) (j : Fin m) (z : ℂ) (here : z ∈ ((B.test i).geometry.room sign j).domain) :
      (B.test i).ordinary.value z ∈ W.ordinary.larger := ((B.test i).room_ordinary_range here).2
  have samePath (i : ℕ) : (B.test i).path = (A.test (i + N)).path := (geometry i).1
  have powerB (i : ℕ) : (B.test i).geometry.sidePower = power := (geometry i).2.2.1
  have carried : V.carrier.Carries B := V.carrier_carries.mpr
    ⟨tracked.rulesTo, fun i => (powerB i).trans_le high, tracked.references, taylor⟩
  obtain ⟨c, U, far, common, phase⟩ := horizontalPhase_belowSide_of_reserved P a word B angular carried seed
    (ControlFit.of_refines W.refines_refl) orders covers
  have collars (i : ℕ) (sign : Bool) (j : Fin m) (here : j ∈ R.retainedJoins) :
      ((B.test i).geometry.room sign j).collar ⊆ ((A.test (i + N)).geometry.room sign j).collar := by
    intro z hz
    have after : (B.test i).geometry.commonStart < z.re :=
      ((B.test i).geometry.common_start sign j).symm.trans_lt hz.1.1
    have oldStart : ((A.test (i + N)).geometry.room sign j).start < z.re :=
      ((A.test (i + N)).geometry.common_start sign j).trans_lt ((tests.starts i).trans_lt after)
    apply BandRoom.mem_collar_of_past_of_margin _ oldStart
    have same : ((B.test i).geometry.room sign j).good z.re = ((A.test (i + N)).geometry.room sign j).good z.re :=
      tests.contours i sign j here z.re after
    rw [← same]
    exact hz.2.trans_le (widths i sign j here z.re after)
  have nextForward := uniformForward_onPath (uniformClockFree_tail forward (fun i => Nat.le_add_right i N)) rates
    samePath tests.starts
  obtain ⟨M, B', seed', later, _, recut⟩ := laterWindowAtSelectedContours_of_phaseRead tests tracked angular taylor rates nextForward
    samePath powerB collars ⟨c, U, far, common, fun i sign j z here past late ready =>
      phase i sign j z here (by linarith [(P.working a).backstep_positive]) late ready⟩
  have indices : (fun q : ℕ => q + M + N) = fun q => q + (M + N) := funext fun _ => by omega
  have delay : max (0 : ℝ) 0 + history + W.backstep + 3 + W.backstep = history + 2 * W.backstep + 3 := by
    rw [max_self]
    ring
  refine ⟨M + N, B', seed', ?_, fun i => ⟨(recut i).1.trans (geometry (i + M)).2.2.2.1,
    (recut i).2.trans (geometry (i + M)).2.2.2.2⟩⟩
  let atResult (index : ℕ → ℕ) (lag : ℝ) :=
    LaterWindowAtSelectedContours V near (O.reindex index) box R.retainedJoins
      (A.reindex index) (fun i => E (index i)) lag power B' seed'
  change atResult (fun q => q + (M + N)) (history + 2 * W.backstep + 3)
  rw [← indices, ← delay]
  exact later

/-- The admission's own angles are one admissible prescribed vector. -/
theorem selectedWindowGeometry_of_prescribedRays
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    (word : [] ∈ (P.working a).derivatives) (orders : (P.admission a).taylorOrder ≤ (P.admission a).jetOrder)
    {A : ControlledPacketTests F b R ℕ} {E : ∀ i, PacketFlagEvaluation C (A.test i)}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog)
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins)
    (angles : ∀ i j, j ∈ R.retainedJoins → (P.admission a).maximumJoinEpsilon j = (A.test i).geometry.epsilon j)
    {history weight power : ℝ} (history0 : 0 ≤ history) (low : 2 ≤ power) (high : power ≤ V.power)
    (serve : WindowRaySamplesWithSide V near (P.admission a) history weight A O box) :
    let W := P.admission a
    ∃ (N : ℕ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      LaterWindowAtSelectedContours V near (O.reindex fun q => q + N) box R.retainedJoins
        (A.reindex fun q => q + N) (fun i => E (i + N)) (history + 2 * W.backstep + 3) power B seed ∧
      ∀ i, (B.test i).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test i).geometry.sideWeight = weight :=
  selectedWindowGeometry_at_prescribedVector P a word orders T forward far lifts closedBefore
    (P.admission a).maximumJoinEpsilon (P.admission a).maximumJoinEpsilon_positive angles history0 low high serve

#print axioms selectedWindowGeometry_at_prescribedVector
#print axioms selectedWindowGeometry_of_prescribedRays

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
