import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientSquare
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectSquare
import Hilbert16.CleanRoom.CorrectedEstimates
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.CorrectedPlacement
import Hilbert16.CleanRoom.CorrectionTransfer
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.GraphInsert
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PhysicalCorrection
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
/-! # The estimates on both sides of the selected inverse

The approximate point, its square image and the prescribed output
are all evaluated at the same selected times. Take the inverse
Jacobian loss of the first map before testing the displacement
on the source and image balls of the corrected one.
Source: `05-elimination.tex:184–200,383–400,425–435,943–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' order oldOrder precision : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {time s : ℕ → ℕ} {ρ : ℕ → ℝ}
  {B' : PacketRegimeWitness E.field.core} {H' : StageHistory source E.slots B'}
  {S : Segment E E H'.endpoint} {M' : Layout (V.extend S) e' r'}
  {old new : Powers} {loss : ℕ} {K : ℝ} {a b' : Option ℕ}

def imagePower (old new : Powers) (loss precision : ℕ) :=
  max (max new.image precision) (correctionPower old new precision + loss)

set_option maxHeartbeats 1500000 in
theorem selected_estimates (layout : R.keepsAt M time) (regular : M'.Regular)
    (hits : C.Hits) (p : CommonInputs D E R.mode.fresh) (keep : p.retains)
    (earlier : L.Bounds (ρ ∘ R.referenceIndex) oldOrder old a)
    (later : M'.Bounds ((V.extend S).hitScale ρ) order new b')
    (unit : ∀ᶠ i in atTop, 0 < V.hitScale ρ i ∧ V.hitScale ρ i ≤ 1)
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i))
    (center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i)
    (approx : ∀ᶠ i in atTop, M.anchor i = R.approximate M time i)
    (hs : StrictMono s) (idx : E.indexAt H'.endpoint S.earlier = s)
    (perm : M'.perm = M.perm) (records : M'.records = M.records) (extra : M'.exogenous = M.exogenous)
    (square : ∀ i, M'.square i = M.square (s i)) (output : ∀ i, M'.output i = M.output (s i))
    (move : PowerMove (V.atStart ∘ E.anchors.point) (R.ambientHit ∘ time) (V.hitScale ρ) precision)
    (image : PowerMove (fun i => M.square i (M.anchor i))
      (M.targetPoint (R.reference_extra M time)) (V.hitScale ρ) (imagePower old new loss precision))
    (hK : 0 < K)
    (hit : ∀ᶠ i in atTop, M'.square i (M'.anchor i) =
        M.targetPoint (R.reference_extra M time) (s i) ∧
      unknownBlock (M'.anchor i) = R.reference_extra M time (s i) ∧
      dist (M'.anchor i) (M.anchor (s i)) ≤ K * (V.hitScale ρ (s i) ^ loss)⁻¹ *
        dist (M.targetPoint (R.reference_extra M time) (s i)) (M.square (s i) (M.anchor (s i)))) :
    R.Corrected M' ρ old new precision := by
  let p' : CommonInputs D H'.endpoint R.mode.fresh := ⟨p.ordinary, p.count, p.base, p.free⟩
  have layout' := layout.select hs idx perm records extra
  have approx' := selected_approximation hs extra approx
  have assembled := selected_project hs idx perm center approx'
  have scale : (V.extend S).hitScale ρ = V.hitScale ρ ∘ s := by
    rw [Segment.hitScale, Endpoint.indexAt_trans V.earlier S.earlier, idx]
    rfl
  have hs' := hs.tendsto_atTop
  have selectedUnit := hs'.eventually unit
  have res := image.lower (le_max_left _ _) unit
  have step := image.lower (le_max_right _ _) unit
  refine corrected_of_estimates layout' regular hits p' keep earlier later ?_ ?_ ?_ ?_ ?_ ?_
  · rw [scale]
    exact selectedUnit
  · filter_upwards [assembled, hs'.eventually aligned] with i hi ha
    rw [hi]
    exact ha
  · filter_upwards [hit] with i hi
    rw [hi.2.1, approximate, withParameter]
    funext j
    rw [unknownBlock, Fin.append_right, extra]
    rfl
  · rw [scale]
    refine PowerMove.inverse hK (step.reindex hs').symm (selectedUnit.mono fun _ h => h.1) ?_
    filter_upwards [hit, approx'] with i hi ha
    simp only [Function.comp_apply]
    rw [ha, dist_comm (M.anchor _), dist_comm (M.square _ _)]
    exact hi.2.2
  · rw [scale]
    intro c hc
    filter_upwards [hit, approx', hs'.eventually (res c hc)] with i hi ha hr
    rw [hi.1, ha, square, dist_comm]
    exact hr
  · rw [scale]
    exact selected_record_error hs records output center approx' move

#print axioms selected_estimates

end Hilbert16.CleanRoom.LiftRequest
