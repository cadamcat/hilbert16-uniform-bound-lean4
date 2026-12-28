import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedColumn
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.EnteringWindowReply
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.SideRejoinedTrialData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
/-! # The rejoined read of a prepared entering window

At a fixed predecessor band, the old family is served before
the two column inputs. Rejoining at the target's angle places
each ready target in the old entering collar and keeps its side.
Source: `03-separation.tex:91–124,149–172`;
`04-calculus.tex:101–127,795–855,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F (n + q) (Fin.append b u)} {R Q : PacketRequest m n k b}
  {W : PacketRequest m (n + q) k (Fin.append b u)} {ι : Type} {A : ControlledPacketTests F b R ι}
  {A₀ : ControlledPacketTests F b Q ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace (n + q))}
  {order : ℕ} {X : WindowFrameTrials C near order A}

/-- At each rejoined window use its exact marked columns. An additional
receipt of the chosen rejoin is retained with that same family. -/
theorem WindowFrameServing.exists_prepared_entering_column_reads_using
    (S : WindowFrameServing C mark power W X)
    (path : ∀ i, (A₀.test i).path = (A.test i).path)
    (p : Fin m) (free : p ∈ range F.freeNode) {ε : ℝ}
    (positive : ∀ i, 0 < (X.band i).val) (prev : ∀ i, (⟨(X.band i).val - 1, by omega⟩ : Fin m) = p)
    (angle₀ : ∀ i, (A₀.test i).geometry.epsilon p = ε)
    (column : ι → ℝ) (past : ∀ i, (A₀.test i).geometry.commonStart < column i)
    (nearV : ∀ i, |column i - (X.point i).re| ≤ 1)
    (sides : ∀ i, (A₀.test i).geometry.sidePower ≤ power) (windowConstant : Q.collarWindowConstant ≤ W.collarWindowConstant)
    (background : ∀ i, (S.actual.test i).path.referenceBackground (column i) = (A₀.test i).path.referenceBackground (column i))
    (enter : ∀ i, X.point i ∈ ((A₀.test i).geometry.room (X.sign i) p).collar ∧
      (A₀.test i).path.scale (X.band i) (column i) /
        Real.rpow ((A₀.test i).path.referenceLog (X.band i) (column i)) ((A₀.test i).geometry.sidePower + 3) <
        (A₀.test i).path.enteringExceptional (X.band i) ∧
      |(A₀.test i).path.referenceLog p (X.point i).re - (A₀.test i).path.referenceLog p (column i)| ≤
        Q.collarWindowConstant * Real.log (2 + (A₀.test i).path.enteringExceptional (X.band i)))
    (extra : {ν : Type} → (pick : ν → ι) → SideRejoinedTrialData (S.rateGapOnly.actual.reindex pick) → Prop)
    (selected : ∃ (H₀ : RateThreshold m), CommonFar A H₀ ∧ ∃ (ν : Type) (pick : ν → ι)
      (D : SideRejoinedTrialData (S.rateGapOnly.actual.reindex pick)), D.family.InAngularRooms ∧ extra pick D ∧
      (∀ a, (D.geometry a).commonStart = (X.point (pick a)).re - (3 * W.safeIntervalLength + 4) ∧
        (D.geometry a).epsilon p = ε ∧ ∀ sign t, (D.geometry a).commonStart < t →
          ((D.geometry a).room sign p).collarWidth t =
            ε / (4 * ((S.actual.test (pick a)).path.rate p t) ^ 2)) ∧
      (∀ i, H₀.Ready (A.test i).path (X.point i).re → i ∈ range pick)) :
    ∃ (H : RateThreshold m), CommonFar A₀ H ∧ ∃ (ν : Type) (pick : ν → ι)
      (D : SideRejoinedTrialData (S.rateGapOnly.actual.reindex pick)), D.family.InAngularRooms ∧ extra pick D ∧
      (∀ a, (D.geometry a).commonStart + 3 * W.safeIntervalLength + 3 < (X.point (pick a)).re) ∧
      ∀ i, H.Ready (A₀.test i).path (X.point i).re → ∃ a : ν, pick a = i ∧
        X.point i ∈ ((D.family.test a).geometry.room (X.sign i) (X.band i)).belowSide ∧
        ColumnPoint (D.family.test a) (column i) (X.sign i) (X.band i) (X.point i) := by
  obtain ⟨H₀, common₀, ν, pick, D, angular, saved, geometry, covers⟩ := selected
  let length := 3 * W.safeIntervalLength + 4
  let Y := S.rateGapOnly.reindex pick
  obtain ⟨U, small⟩ := eventually_atTop.mp (A₀.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨U', small'⟩ := eventually_atTop.mp (D.family.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨H₁, c₁, time⟩ := exists_commonFar_clock A₀ U
  obtain ⟨H₂, c₂, time'⟩ := exists_commonFar_clock D.family U'
  let H : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons ++ H₂.comparisons⟩
  have late (a : ν) : (D.geometry a).commonStart + 3 * W.safeIntervalLength + 3 < (X.point (pick a)).re := by
    rw [(geometry a).1]
    linarith
  refine ⟨H, (common₀.append c₁).append c₂, ν, pick, D, angular, saved, late, ?_⟩
  intro i hit
  obtain ⟨ready, newError⟩ := (RateThreshold.ready_append ⟨H₀.comparisons ++ H₁.comparisons⟩ H₂).mp hit
  obtain ⟨ready₀, oldError⟩ := (RateThreshold.ready_append H₀ H₁).mp ready
  have original : H₀.Ready (A.test i).path (X.point i).re := by rwa [← path i]
  obtain ⟨a, rfl⟩ := covers i original
  let i := pick a
  have up : (D.geometry a).commonStart < (X.point i).re := by linarith [late a, W.safeIntervalLength_positive]
  have atColumn : (D.geometry a).commonStart < column i := by
    rw [(geometry a).1]
    dsimp [length, i]
    linarith [(abs_le.mp (nearV i)).1, W.safeIntervalLength_positive]
  have oldStart : (A₀.test i).workingAnchor - Q.backstep < (X.point i).re := by
    rw [← (A₀.test i).geometry_backstep]
    exact (((A₀.test i).geometry.common_start (X.sign i) p).symm.trans_lt (enter i).1.1.1)
  have oldSmall : (A₀.test i).geometry.error.value (X.point i).re < 1 :=
    ((A₀.geometry_error_bound i _ oldStart.le).trans_lt (small _ (time i _ oldStart oldError)))
  have newStart : (D.family.test a).workingAnchor - W.backstep < (X.point i).re := (D.start a).symm.trans_lt up
  have readyOld : H₂.Ready (D.family.test a).path (X.point i).re :=
    (S.ready_iff c₂ i).mpr (by rwa [← path i])
  have newSmall : (D.geometry a).error.value (X.point i).re < 1 :=
    ((D.family.geometry_error_bound a _ newStart.le).trans_lt (small' _ (time' a _ newStart readyOld)))
  have p' : (⟨((X.reindex pick).band a).val - 1, by have := positive i; change 0 < (X.band i).val at this; omega⟩ : Fin m) = p := prev i
  have angle' : (D.geometry a).epsilon p = (A₀.test i).geometry.epsilon p := (geometry a).2.1.trans (angle₀ i).symm
  have widths : (A₀.test i).geometry.epsilon p / (4 * ((A₀.test i).path.rate p (X.point i).re) ^ 2) ≤
      ((D.geometry a).room (X.sign i) p).collarWidth (X.point i).re := by
    rw [(geometry a).2.2 (X.sign i) _ up, angle₀ i, path i]
    exact le_of_eq (congrArg (fun r : ℝ => ε / (4 * r ^ 2)) (S.rate_eq i p).symm)
  obtain ⟨collar, active, window⟩ := enter i
  refine ⟨a, rfl, Y.rejoined_column_of_entering D a (A₀.test i) (path i) (positive i) (past i) atColumn up ?_ ?_ ?_
    oldSmall newSmall (sides i) windowConstant (background i) ?_ active ?_⟩
  · rw [p']; exact free
  · rw [p']; exact angle'
  · rw [p']; exact widths
  · rw [p']; exact collar
  · rw [p']; exact window

#print axioms WindowFrameServing.exists_prepared_entering_column_reads_using

end Hilbert16.CleanRoom
