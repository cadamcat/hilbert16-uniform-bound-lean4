import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.CorrectedPlacement
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
/-! # The record estimate after the physical correction

The correction lies inside every fixed fraction of the comparison
ball. Take a half ball about the new point and intersect it with the
available room there. Selection and adjustment leave the completed
maps unchanged at these independent inputs.
Source: `05-elimination.tex:334–352,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' pw loss accuracy order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {s : ℕ → ℕ}
  {B' : PacketRegimeWitness E.field.core} {H' : StageHistory source E.slots B'}
  {S : Segment E E H'.endpoint} {M' : Layout (V.extend S) e' r'} {ρ : ℕ → ℝ} {out : Powers}

theorem lowerRecords.select (estimate : R.lowerRecords M ρ pw loss accuracy)
    (hs : StrictMono s) (idx : E.indexAt H'.endpoint S.earlier = s)
    (square : ∀ i, M'.square i = M.square (s i)) (output : ∀ i, M'.output i = M.output (s i))
    (bounds : M'.Bounds ((V.extend S).hitScale ρ) order out none)
    (size : out.availableSource = pw)
    (unit : ∀ᶠ i in atTop, 0 < V.hitScale ρ i ∧ V.hitScale ρ i ≤ 1)
    (move : PowerMove (M.anchor ∘ s) M'.anchor (V.hitScale ρ ∘ s) pw) :
    R.lowerRecords M' ρ pw loss accuracy := by
  intro thick
  obtain ⟨c, K, hc, hK, bound⟩ := estimate thick
  obtain ⟨d, _, _, _, hd, _, _, _, room⟩ := bounds
  have ht := hs.tendsto_atTop
  have physical (i : ℕ) : M'.physical i = M.physical (s i) := by
    funext x j
    have read := congrFun (congrFun (square i) x) (Fin.castAdd e' j)
    simpa only [Layout.square, Fin.append_left] using read
  have clock : (V.extend S).hitScale ρ = V.hitScale ρ ∘ s := by
    rw [Segment.hitScale, Endpoint.indexAt_trans V.earlier S.earlier, idx]
    rfl
  refine ⟨min d (c / 2), K, lt_min hd (half_pos hc), hK, ?_⟩
  filter_upwards [ht.eventually bound, room, move.balls hc, ht.eventually unit] with i hi hr hm hu
  dsimp only
  rw [Endpoint.indexAt_trans V.earlier S.earlier, idx]
  intro z hz
  have pos := pow_nonneg hu.1.le pw
  have inside : ball (M'.anchor i) (d * (V.extend S).hitScale ρ i ^ out.availableSource) ⊆ M'.domain i := hr.1
  rw [size, clock] at inside
  refine ⟨inside (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) pos) hz), ?_⟩
  have h := hi z (hm (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) pos) hz))
  rw [physical i, output i]
  exact h.2

#print axioms lowerRecords.select

end Hilbert16.CleanRoom.LiftRequest
