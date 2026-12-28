import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnGeometry
import Hilbert16.CleanRoom.Calculus.ColumnReads
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.PackageProofs.RetainedContours.Construction.Geometry
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
/-! # Reading a point in a geometry glued from columns

A geometry whose rooms at each real part are those of the setup of the column there reads a point as that setup
does: with the readings of the determinations of the column at the real part of the point, the point lies in the
room of its band, below the side, and above the collars of the passed bands.
Source: `02-flags.tex:581–774`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- A point with the readings of the determinations of the column at its real part is usable in a geometry whose
rooms at that real part are those of the column, and lies above the collars of the passed bands.
Source: `02-flags.tex:581–774`; `03-separation.tex:114–147`. -/
theorem ColumnEstimates.reads_point {c : ContourSettings m} {P : FreePath F} {N : ℕ} {start : ℝ}
    (Y : ColumnEstimates c P N start) (G : AngularGeometry P) {s : ℝ} (late : start ≤ s) (common : G.commonStart = s)
    (pathStart : P.start ≤ start) {floor : Bool → ℝ → ℝ} (floorPos : ∀ sign u, 0 < floor sign u)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ c.weight)
    (rooms : ∀ sign j u, s < u → (G.room sign j).lower u = Y.roomLow floor sign j u ∧
      (G.room sign j).good u = (Y.setup u).good sign j u ∧ (G.room sign j).side u = (Y.setup u).side sign j u ∧
      (G.room sign j).upper u = (Y.setup u).side sign j u + 2 * (Y.setup u).sw j u ∧
      (G.room sign j).collarWidth u = (Y.setup u).cw j u)
    {sign : Bool} {j : Fin m} {z : ℂ} {passed : Set (Fin m)} {join : Fin m → ℝ}
    (past : s < z.re) (upward : 0 ≤ signedHeight sign z) (small : Y.error.value z.re ≤ 1 / 2)
    (joins : ∀ i, join i ≤ c.join i)
    (reads : TrialReads (Y.determination z.re sign j) c.weight c.power join sign j z passed)
    (enter : ∀ p ∈ passed, TrialReads (Y.determination z.re sign p) c.weight c.power join sign j z passed) :
    (z ∈ (G.room sign j).domain ∧ signedHeight sign z ≤ (G.room sign j).side z.re) ∧
      ∀ p ∈ passed, (G.room sign p).good z.re + (G.room sign p).collarWidth z.re < signedHeight sign z := by
  have started : start < z.re := late.trans_lt past
  have reach : (Y.setup z.re).S0 < (start + z.re) / 2 := by
    change start < _
    linarith
  let Q : AngularGeometry P := (Y.setup z.re).geometry (Y.compatible z.re) reach (pathStart.trans reach.le) dominance
    Y.error (Y.control z.re)
  have Qpast : Q.commonStart < z.re := by
    change (start + z.re) / 2 < z.re
    linarith
  obtain ⟨⟨inQ, belowQ⟩, aboveQ⟩ := TrialReads.usable_bands reads enter upward (Y.estimates z.re) Q rfl
    (Y.regime z.re z.re started) (Y.constant_le z.re) (Y.polylog_le z.re) c.weight_large rfl rfl c.least_positive
    c.least_small c.joins Qpast small joins
  have values (q : Fin m) := (Y.setup z.re).room_eq (Y.compatible z.re) reach (σ := sign) (j := q)
    (u := z.re) (by linarith)
  have width : 0 < (Y.setup z.re).sw j z.re := (Y.setup z.re).sw_pos j (show start < z.re from started)
  obtain ⟨lowerG, -, sideG, upperG, -⟩ := rooms sign j z.re past
  have lowerQ : (Q.room sign j).lower z.re = (Y.setup z.re).lowerF sign j z.re := (values j).1
  have sideQ : (Q.room sign j).side z.re = (Y.setup z.re).side sign j z.re := (values j).2.2.1
  have startG : (G.room sign j).start < z.re := by rw [G.common_start, common]; exact past
  have below : signedHeight sign z ≤ (G.room sign j).side z.re := by
    rw [sideG, ← sideQ]
    exact belowQ
  refine ⟨⟨⟨startG, ?_, ?_⟩, below⟩, fun p hp => ?_⟩
  · rw [lowerG]
    have l : (Y.setup z.re).lowerF sign j z.re < signedHeight sign z := by
      rw [← lowerQ]
      exact inQ.2.1
    unfold ColumnEstimates.roomLow
    split_ifs
    · exact max_lt l (by linarith [floorPos sign z.re])
    · exact l
  · rw [upperG]
    rw [sideG] at below
    linarith
  · obtain ⟨-, goodG, -, -, collarG⟩ := rooms sign p z.re past
    have goodQ : (Q.room sign p).good z.re = (Y.setup z.re).good sign p z.re := (values p).2.1
    have collarQ : (Q.room sign p).collarWidth z.re = (Y.setup z.re).cw p z.re := rfl
    rw [goodG, collarG, ← goodQ, ← collarQ]
    exact aboveQ p hp

#print axioms ColumnEstimates.reads_point

end Hilbert16.CleanRoom
