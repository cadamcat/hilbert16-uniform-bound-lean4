import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringReservedRejoin
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedEnteringColumnReadsUsing
import Hilbert16.CleanRoom.Calculus.ReservedRejoinReply
import Hilbert16.CleanRoom.Calculus.SideRejoinedTrialData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared entering read with an old reserve
Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:42–77,101–127`.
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

variable {reserve : ℝ} {nonnegative : 0 ≤ reserve}

local notation "ReservedCut" => W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)

/-- The selected predecessor rejoin keeps its earlier admitted family
when both column inputs are read at the prescribed cut. -/
theorem WindowFrameServing.exists_reserved_entering_column_reads
    (S : WindowFrameServing C mark power (ReservedCut) X) (fit : W.Refines (ReservedCut))
    (late : ∀ i, (S.actual.test i).workingAnchor - W.backstep < (X.point i).re)
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts S.actual)
    (path : ∀ i, (A₀.test i).path = (A.test i).path)
    (p : Fin m) (free : p ∈ range F.freeNode) {ε span : ℝ} (ε0 : 0 < ε) (angle : 4 * ε ≤ W.maximumJoinEpsilon p)
    (start : ∀ i, (S.actual.test i).geometry.commonStart = (X.point i).re - (span + reserve))
    (long : 3 * W.safeIntervalLength + 9 < span)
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
        Q.collarWindowConstant * Real.log (2 + (A₀.test i).path.enteringExceptional (X.band i))) :
    let short := S.atReadingCut (reserve0 := nonnegative) fit late
    ∃ (H : RateThreshold m), CommonFar A₀ H ∧ ∃ (ν : Type) (pick : ν → ι)
      (D : SideRejoinedTrialData (short.rateGapOnly.actual.reindex pick)), D.family.InAngularRooms ∧
      (∃ old : SideRejoinedTrialData (S.rateGapOnly.actual.reindex pick), old.family.InAngularRooms ∧
        D.family = old.family.weaken fit rfl) ∧
      (∀ a, (D.geometry a).commonStart + 3 * W.safeIntervalLength + 3 < (X.point (pick a)).re) ∧
      ∀ i, H.Ready (A₀.test i).path (X.point i).re → ∃ a : ν, pick a = i ∧
        X.point i ∈ ((D.family.test a).geometry.room (X.sign i) (X.band i)).belowSide ∧
        ColumnPoint (D.family.test a) (column i) (X.sign i) (X.band i) (X.point i) := by
  let short := S.atReadingCut (reserve0 := nonnegative) fit late
  let length := 3 * W.safeIntervalLength + 4
  have length0 : 0 < length := by have := W.safeIntervalLength_positive; dsimp [length]; positivity
  obtain ⟨H₀, common₀, rejoin⟩ := S.exists_entering_rejoin_atReadingCut (reserve0 := nonnegative) fit shape floor p ε0 length0 angle
  let ν := {i : ι // H₀.Ready (A.test i).path (X.point i).re}
  let pick : ν → ι := Subtype.val
  obtain ⟨old, read, oldAngular, angular, family, geometry⟩ := rejoin ν pick (fun a => ⟨by
    rw [start]
    linarith [long], a.property⟩)
  let extra {ν : Type} (pick : ν → ι) (D : SideRejoinedTrialData (short.rateGapOnly.actual.reindex pick)) : Prop :=
    ∃ old : SideRejoinedTrialData (S.rateGapOnly.actual.reindex pick), old.family.InAngularRooms ∧
      D.family = old.family.weaken fit rfl
  refine short.exists_prepared_entering_column_reads_using path p free positive prev angle₀ column past nearV sides windowConstant
    background enter extra ⟨H₀, common₀, ν, pick, ?_⟩
  let read' : SideRejoinedTrialData (short.rateGapOnly.actual.reindex pick) := read
  exact ⟨read', angular, ⟨old, oldAngular, family⟩, fun a => (geometry a).2, fun i h => ⟨⟨i, h⟩, rfl⟩⟩

#print axioms WindowFrameServing.exists_reserved_entering_column_reads

end Hilbert16.CleanRoom
