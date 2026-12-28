import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectSquare
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InverseDisplacement
import Hilbert16.CleanRoom.LayoutPowerMove
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ProjectedCorrection
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The complete estimates for the corrected hit

The same center projection gives the actual lower input and its
distance from the reference anchor. Apply the forward estimates on
the old square and on the new records. The inverse inequality uses
the inverse of the corrected square on its own two balls.
Source: `05-elimination.tex:184–200,383–400,425–435,943–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' pw order oldOrder precision : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {time : ℕ → ℕ} {ρ : ℕ → ℝ}
  {old new : Powers} {a b' : Option ℕ}

def correctionPower (old new : Powers) (precision : ℕ) :=
  max (max new.inverseSource (max new.availableSource (precision + new.record 1)))
    (max old.inverseSource (max old.availableSource (old.image + old.forward 1)))

set_option maxHeartbeats 1500000 in
theorem corrected_of_estimates (layout : R.keepsAt M time) (regular : M.Regular)
    (hits : C.Hits) (p : CommonInputs D E R.mode.fresh) (keep : p.retains)
    (earlier : L.Bounds (ρ ∘ R.referenceIndex) oldOrder old a)
    (later : M.Bounds (V.hitScale ρ) order new b')
    (unit : ∀ᶠ i in atTop, 0 < V.hitScale ρ i ∧ V.hitScale ρ i ≤ 1)
    (aligned : ∀ᶠ i in atTop,
      p.project (M.assemble i (R.approximate M time i)) = D.anchors.point (time i))
    (fixed : ∀ᶠ i in atTop, unknownBlock (a := X.n) (M.anchor i) =
      unknownBlock (a := X.n) (R.approximate M time i))
    (move : PowerMove M.anchor (R.approximate M time) (V.hitScale ρ) (correctionPower old new precision))
    (image : PowerMove (fun i => M.square i (M.anchor i))
      (fun i => M.square i (R.approximate M time i)) (V.hitScale ρ) (max new.image precision))
    (reference : PowerMove (fun i => M.output i (R.approximate M time i))
      (fun i j => R.ambientHit (time i) (M.records j)) (V.hitScale ρ) precision) :
    R.Corrected M ρ old new precision := by
  obtain ⟨eq, projected⟩ :=
    layout.projected_correction hits (M.assemble_anchor regular.1) p keep aligned move
  have sourceMove := move.lower (show new.inverseSource ≤ correctionPower old new precision by
    unfold correctionPower; omega) unit
  have imageMove := image.lower (le_max_left _ _) unit
  obtain ⟨K, hK, inverse⟩ := later.displacement sourceMove imageMove
  have record := later.record_move unit (pw := precision) (move.lower (by unfold correctionPower; omega) unit)
  have oldMove := projected.lower (show old.inverseSource ≤ correctionPower old new precision by
    unfold correctionPower; omega) unit
  have precise : precision ≤ correctionPower old new precision := by unfold correctionPower; omega
  refine ⟨regular, time, p, K, layout, keep, hK, ?_⟩
  obtain ⟨_, _, _, _, ht, _, _, _, _, _, clock⟩ := layout
  have scale : V.hitScale ρ = (ρ ∘ R.referenceIndex) ∘ time := by
    funext i
    exact congrArg ρ (clock i)
  have low := projected.lower
    (show max old.availableSource (old.image + old.forward 1) ≤ correctionPower old new precision by
      unfold correctionPower; omega) unit
  have small := move.lower precise unit
  have lower := projected.lower precise unit
  have res := image.lower (le_max_right _ _) unit
  have combined := record.trans reference
  rw [scale] at low unit sourceMove imageMove record oldMove small lower res combined reference inverse
  have square := earlier.square_move ht.tendsto_atTop unit low
  obtain ⟨_, d, _, _, _, hd, _, _, ball⟩ := earlier
  intro c hc
  filter_upwards [unit, eq, fixed, inverse, ht.tendsto_atTop.eventually ball, oldMove d hd,
    sourceMove c hc, imageMove c hc, oldMove c hc, square c hc, res K hK, small K hK,
    lower K hK, reference K hK, record K hK, combined K hK]
    with i hu he hf hi hb hz hs him ho hsq hr hq hx hr₀ hr₁ hr₂
  dsimp only
  refine ⟨hu.1, hi.1, hb.2.1 hz, he, hf, hs, ?_, ho, hsq, ?_, hi.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact him
  · rw [← dist_eq_norm]
    exact hr.le
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact hq.le
  · rw [← dist_eq_norm]
    exact hx.le
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact hr₀.le
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact hr₁.le
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact hr₂.le

#print axioms corrected_of_estimates

end Hilbert16.CleanRoom.LiftRequest
