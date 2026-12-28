import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ServedCertifiedWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.Tools.JointLawLiftBands
import Hilbert16.CleanRoom.Tools.JointLawRoomsAtColumns
import Hilbert16.RequestRooms.AngularRooms
/-! # Room comparisons for bounded two-point trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C C' : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {near : Set (ComplexSpace n)} {order : ℕ}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {X : WindowFrameTrials C near order A}

/-- At the common ready columns the wider geometry contains all the
original room heights, including the side point of the preceding band.
Only the finite matched background jets enter the comparison.
Source: `02-flags.tex:581–634,735–774`, `04-calculus.tex:795–812`. -/
theorem WindowFrameServing.rooms_of_wider
    (angular : A.InAngularRooms) (buffers : ∀ i, 9 ≤ (A.test i).geometry.bufferPower)
    (oldOrder : 10 ≤ W.taylorOrder) (newOrder : 10 ≤ R.taylorOrder) (matchedOrder : 10 ≤ order)
    {c e : ℝ} (hc : 0 < c) (boundA : A.commonBound ≤ c) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ (S : WindowFrameServing C mark power R X), S.actual.commonBound ≤ c →
      ∀ i, H.Ready (A.test i).path (X.point i).re →
        WiderGeometryAt (A.test i) (S.actual.test i).geometry (X.point i).re c e 8 →
        ∀ (z : ℂ), z.re = (X.point i).re →
          ∀ sign j, z ∈ ((A.test i).geometry.room sign j).domain →
            z ∈ ((S.actual.test i).geometry.room sign j).domain := by
  obtain ⟨H, common, rooms⟩ := controlledFamily_bandsAt A angular buffers oldOrder newOrder (e := e) hc boundA
  refine ⟨H, common, fun S boundS i ready wider z column sign j hz => ?_⟩
  have cutA := (X.start_after i).trans (X.start_before i).le
  have startA : (A.test i).geometry.commonStart < (X.point i).re := by
    rw [← (A.test i).geometry.common_start (X.sign i) (X.band i)]
    exact (X.usable i).1.1
  have cutS : (S.actual.test i).workingAnchor - R.backstep ≤ (X.point i).re := by
    rw [← (S.actual.test i).geometry_backstep]
    exact (S.before i).le
  refine rooms i z (by rwa [column]) (by rwa [column]) (by rwa [column]) (S.actual.test i)
    (S.actual.backgroundControl i) (fun sign j l _ h => S.actual.background_domain i sign j l h)
    (S.actual.background_value i) (S.actual.background_reference i)
    (fun sign j l => (S.actual.background_bound i sign j l).trans boundS)
    (by rwa [column]) (by rwa [column]) (fun a ha l => ?_) sign j hz
  rw [column]
  exact (S.background_jets i l (ha.trans matchedOrder)).symm

/-- The matched side point stays in the wider room at the same column.
Together with the primary match, this gives the certified point clauses. -/
theorem WindowFrameServing.certifiedPoint_of_widerRooms
    (S : WindowFrameServing C mark power R X) (i : ι) (E : PacketEvaluation C' (S.actual.test i))
    {lift : Bool → Fin m → Tag} (lifts : E.lift = lift)
    (primary : X.tests.value i (X.point i) = (A.test i).ordinary.value (X.point i))
    (error : (S.actual.test i).geometry.error.value (X.point i).re ≤ 1 / 10)
    (wider : ∀ (z : ℂ), z.re = (X.point i).re →
      ∀ sign j, z ∈ ((A.test i).geometry.room sign j).domain →
        z ∈ ((S.actual.test i).geometry.room sign j).domain)
    (second : ∀ hj : 0 < (X.band i).val,
      ((A.test i).geometry.room (X.sign i) ⟨(X.band i).val - 1, by omega⟩).upper (X.point i).re ≤
        signedHeight (X.sign i) (X.point i) →
        let w := sidePointBefore (A.test i) (X.sign i) (X.band i) hj (X.point i)
        X.tests.value i w = (A.test i).ordinary.value w) :
    CertifiedPointClauses (A.test i) lift (S.actual.test i) E (X.sign i) (X.band i) (X.point i) := by
  apply S.certifiedPoint_of_matchedStrip i E lifts primary error
  intro hj above
  let j : Fin m := ⟨(X.band i).val - 1, by omega⟩
  let Q := (A.test i).geometry.room (X.sign i) j
  let w := sidePointBefore (A.test i) (X.sign i) (X.band i) hj (X.point i)
  have column : w.re = (X.point i).re := by simp [w, sidePointBefore, atHeight]
  have height : signedHeight (X.sign i) w = Q.side (X.point i).re :=
    signedHeight_atHeight _ _ _
  have start : Q.start < (X.point i).re := by
    change ((A.test i).geometry.room (X.sign i) j).start < _
    rw [(A.test i).geometry.common_start, ← (A.test i).geometry.common_start (X.sign i) (X.band i)]
    exact (X.usable i).1.1
  obtain ⟨lowerGood, goodSide, sideUpper⟩ := Q.ordered _ start
  have collarPos := Q.collar_positive _ start
  have sidePos := Q.side_positive _ start
  have room : w ∈ Q.domain := by
    refine ⟨?_, ?_, ?_⟩
    · rwa [column]
    · rw [column, height]
      linarith
    · rw [column, height]
      linarith
  exact ⟨wider w column (X.sign i) j room, second hj above⟩

#print axioms WindowFrameServing.rooms_of_wider
#print axioms WindowFrameServing.certifiedPoint_of_widerRooms

end Hilbert16.CleanRoom
