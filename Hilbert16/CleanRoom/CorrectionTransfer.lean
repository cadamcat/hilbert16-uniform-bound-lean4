import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CorrectedEstimates
import Hilbert16.CleanRoom.CorrectedPlacement
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
/-! # The prescribed approximation on the selected continuation

The physical inverse is applied at the calibrated approximation
of the completed lower calculation. Selection leaves its projection
and its records at the same indices. The approximate input in the
new square therefore equals the original independent anchor.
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
  {V : Segment X I E} {M : Layout V e' r'} {time s : ℕ → ℕ} {ρ : ℕ → ℝ}
  {B' : PacketRegimeWitness E.field.core} {H' : StageHistory source E.slots B'}
  {S : Segment E E H'.endpoint} {M' : Layout (V.extend S) e' r'}

theorem selected_approximation (hs : StrictMono s) (extra : M'.exogenous = M.exogenous)
    (approx : ∀ᶠ i in atTop, M.anchor i = R.approximate M time i) :
    ∀ᶠ i in atTop, R.approximate M' (time ∘ s) i = M.anchor (s i) := by
  filter_upwards [hs.tendsto_atTop.eventually approx] with i hi
  exact (R.approximate_select extra i).trans hi.symm

theorem selected_project (hs : StrictMono s) (idx : E.indexAt H'.endpoint S.earlier = s)
    (perm : M'.perm = M.perm) (center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i)
    (approx : ∀ᶠ i in atTop, R.approximate M' (time ∘ s) i = M.anchor (s i)) :
    ∀ᶠ i in atTop, M'.assemble i (R.approximate M' (time ∘ s) i) = E.anchors.point (s i) := by
  filter_upwards [hs.tendsto_atTop.eventually center, approx] with i hi ha
  have clock : (V.extend S).index i = V.index (s i) := by rw [V.extend_index, idx]; rfl
  rw [ha, ← hi]
  funext j
  simp only [Layout.assemble, perm, clock]
  rfl

theorem selected_record_error (hs : StrictMono s)
    (records : M'.records = M.records) (output : ∀ i, M'.output i = M.output (s i))
    (center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i)
    (approx : ∀ᶠ i in atTop, R.approximate M' (time ∘ s) i = M.anchor (s i))
    (move : PowerMove (V.atStart ∘ E.anchors.point) (R.ambientHit ∘ time) ρ pw) :
    PowerMove (fun i => M'.output i (R.approximate M' (time ∘ s) i))
      (fun i j => R.ambientHit ((time ∘ s) i) (M'.records j)) (ρ ∘ s) pw := by
  intro c hc
  filter_upwards [hs.tendsto_atTop.eventually center, approx,
    hs.tendsto_atTop.eventually (move c hc)] with i hi ha hm
  rw [output, ha, Layout.output, hi]
  refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr fun j => ?_) hm
  rw [records]
  exact dist_le_pi_dist _ _ (M.records j)

#print axioms selected_approximation
#print axioms selected_project
#print axioms selected_record_error

end Hilbert16.CleanRoom.LiftRequest
