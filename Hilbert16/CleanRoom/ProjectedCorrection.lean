import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectedPlacement
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
/-! # The projection of the corrected independent point

The approximation projects to the center anchor. The correction
moves only the independent coordinates and fixes every retained
free reading. Thus the projection of the corrected point is exactly
the assembly of its selected lower coordinates.
Source: `05-elimination.tex:334–352,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {time : ℕ → ℕ} {ρ : ℕ → ℝ}

def projectedPoint (L : Layout C e r) {l : ℕ} (p : CommonInputs D E l) (i : ℕ) :
    Space (Y.n + e) :=
  fun j => p.project (E.anchors.point i) (L.perm (Fin.castAdd Y.k j))

theorem keepsAt.projected_correction (layout : R.keepsAt M time)
    (hits : C.Hits) (center : ∀ i, M.assemble i (M.anchor i) = E.anchors.point i)
    (p : CommonInputs D E R.mode.fresh) (keep : p.retains)
    (aligned : ∀ᶠ i in atTop,
      p.project (M.assemble i (R.approximate M time i)) = D.anchors.point (time i))
    (move : PowerMove M.anchor (R.approximate M time) ρ pw) :
    (∀ᶠ i in atTop, p.project (E.anchors.point i) = L.assemble (time i) (projectedPoint L p i)) ∧
    PowerMove (L.anchor ∘ time) (projectedPoint L p) ρ pw := by
  obtain ⟨_, _, _, _, _, place, _⟩ := layout
  obtain ⟨q, hq, _, old, _⟩ := place
  constructor
  · filter_upwards [aligned] with i hi
    refine (L.assemble_of_old hits (time i) _ ?_).symm
    intro j
    rw [← hi, ← center i, p.project_unique q keep hq, q.project_position,
      q.project_position, ← L.old, old]
    simp only [Layout.assemble, Equiv.symm_apply_apply, Fin.append_right]
  · intro c hc
    filter_upwards [aligned, move c hc] with i hi close
    have near : dist (p.project (E.anchors.point i)) (D.anchors.point (time i)) < c * ρ i ^ pw := by
      rw [← hi, ← center i]
      exact (p.dist_project_le _ _).trans_lt ((M.assemble_dist i _ _).trans_lt
        ((dist_comm _ _).trans_lt close))
    refine (dist_pi_lt_iff (dist_nonneg.trans_lt near)).mpr fun j => ?_
    exact (dist_le_pi_dist _ _ (L.perm (Fin.castAdd Y.k j))).trans_lt near

#print axioms projectedPoint
#print axioms keepsAt.projected_correction

end Hilbert16.CleanRoom.LiftRequest
