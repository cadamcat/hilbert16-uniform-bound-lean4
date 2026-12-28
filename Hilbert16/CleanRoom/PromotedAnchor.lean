import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ApproximateAnchor
import Hilbert16.CleanRoom.Changes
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
/-! # The approximate layout point at a promotion

The designated residual is read at the completed center hit.
Its position is the new active coordinate, while every other
exogenous input is still read through the retained projection.
Source: `05-elimination.tex:233–245,352–381,389–400,847–864`. -/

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

theorem keepsAt.promotion_anchor (layout : R.keepsAt M time)
    {d l : ℕ} {a : Space l} {promotion : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d a promotion ξ)
    (p : CommonInputs D E R.mode.fresh) (keep : p.retains)
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i)) :
    ∀ᶠ i in atTop, M.anchor i = R.approximate M time i := by
  obtain ⟨_, _, _, remaining, _, placed, _, extra, _⟩ := layout
  obtain ⟨q, hq, low, _, high, _, used⟩ := placed
  have residual : R.consumed ξ := by rw [consumed, mode]
  filter_upwards [aligned] with i hi
  rw [p.project_unique q keep hq] at hi
  have read (j : Fin (D.n + D.k)) :
      E.anchors.point i (q.position j) = D.anchors.point (time i) j :=
    (q.project_position _ _).symm.trans (congrFun hi j)
  have lower : R.lowerVariables (M.anchor i) = sourceBlock (L.anchor (time i)) := by
    funext j
    rw [lowerVariables, Layout.anchor, ← low]
    exact read _
  have transverse : R.parameter (M.anchor i) = R.calibratedParameter (time i) := by
    rw [parameter, Layout.anchor, ← used ξ residual, read, calibratedParameter, mode]
    exact (L.unchanged _ (D.anchors.admissible _) ξ).symm
  have exogenous : unknownBlock (M.anchor i) =
      fun j => R.ambientHit (time i) (M.exogenous j) := by
    funext j
    change M.anchor i (Fin.natAdd X.n j) = _
    rw [Layout.anchor, ← high, read, extra, ambientHit_slot]
    exact (L.unchanged _ (D.anchors.admissible _) (remaining j)).symm
  have recover := R.withParameter_recovers (M.anchor i)
  rw [lower, transverse, exogenous] at recover
  exact recover.symm

#print axioms keepsAt.promotion_anchor

end Hilbert16.CleanRoom.LiftRequest
