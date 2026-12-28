import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.ThicknessEquation
/-! # The approximate layout point at calibrated thickness

The retained projection reads the independent lower block of the
center anchor. Its unchanged exogenous coordinates agree with the
reference records. The remaining variable is the ratio evaluated
at the physical hit itself.
Source: `05-elimination.tex:233–245,334–352,389–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {time : ℕ → ℕ}

theorem ambientHit_slot (R : LiftRequest X I L) (t : ℕ) (j : Fin (J.n + J.k)) :
    R.ambientHit t (R.ambientSlot j) = R.hit t j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [ambientSlot, Fin.addCases_left, ambientHit, Fin.append_left,
      Fin.cast_cast, Fin.cast_eq_self, Fin.lastCases_castSucc]
  | right j =>
    simp only [ambientSlot, Fin.addCases_right, ambientHit, Fin.append_right,
      Fin.cast_cast, Fin.cast_eq_self]

theorem keepsAt.approximate_anchor (layout : R.keepsAt M time)
    (thick : R.mode.fresh = 1) (cal : R.Calibrated)
    {u : ℝ} {fresh : Fin E.n} (eq : R.ThicknessEquation V.earlier u time fresh)
    (p : CommonInputs D E R.mode.fresh) (keep : p.retains)
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i)) :
    ∀ᶠ i in atTop, M.anchor i = R.approximate M time i := by
  obtain ⟨_, _, _, remaining, _, placed, _, extra, _⟩ := layout
  obtain ⟨q, hq, low, _, high, last, _⟩ := placed
  filter_upwards [aligned, eq.2.1] with i hi hu
  rw [p.project_unique q keep hq] at hi
  have read (j : Fin (D.n + D.k)) :
      E.anchors.point i (q.position j) = D.anchors.point (time i) j :=
    (q.project_position _ _).symm.trans (congrFun hi j)
  have lower : R.lowerVariables (M.anchor i) = sourceBlock (L.anchor (time i)) := by
    funext j
    rw [lowerVariables, Layout.anchor, ← low]
    exact read _
  have transverse : R.parameter (M.anchor i) = R.calibratedParameter (time i) := by
    have same : M.perm (Fin.castAdd X.k (Fin.castAdd e' (Fin.cast R.center.1.symm (Fin.last Y.n)))) =
        Fin.castAdd E.k fresh := Fin.ext ((last thick).trans eq.1.symm)
    rw [parameter, Layout.anchor, same, hu, R.openingParameter_eq cal]
  have exogenous : unknownBlock (M.anchor i) =
      fun j => R.ambientHit (time i) (M.exogenous j) := by
    funext j
    change M.anchor i (Fin.natAdd X.n j) = _
    rw [Layout.anchor, ← high, read, extra, ambientHit_slot]
    exact (L.unchanged _ (D.anchors.admissible _) (remaining j)).symm
  have recover := R.withParameter_recovers (M.anchor i)
  rw [lower, transverse, exogenous] at recover
  exact recover.symm

#print axioms ambientHit_slot
#print axioms keepsAt.approximate_anchor

end Hilbert16.CleanRoom.LiftRequest
