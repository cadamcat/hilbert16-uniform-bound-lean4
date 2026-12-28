import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientSquare
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrialCompare
/-! # Error of the retained lower inputs at the approximate hit

The independent comparison includes order zero. The actual center
projection is uniquely determined by the order of the retained inputs.
This bounds the discrepancy at the anchors, with one spare power
sufficing for every fixed fraction of the requested radius.
Source: `05-elimination.tex:319–332,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw radius : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time : ℕ → ℕ} {ρ : ℕ → ℝ}

theorem inputsAtAnchor.lower_error (estimate : R.inputsAtAnchor V D E ρ radius order accuracy)
    (p : CommonInputs D E R.mode.fresh) (keep : p.retains)
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i))
    (lim : Tendsto (V.hitScale ρ) atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < V.hitScale ρ i)
    (lt : pw < accuracy) :
    ∃ proj : CommonInputs J I 1, (∀ i, (proj.ordinary i).val = i.val) ∧
      PowerMove (proj.project ∘ V.atStart ∘ E.anchors.point) (R.hit ∘ time) (V.hitScale ρ) pw := by
  obtain ⟨old, new, q, proj, retain, lower, c, K, hc, _, ev⟩ := estimate
  refine ⟨proj, lower, PowerMove.of_power lt lim pos (K := K) ?_⟩
  filter_upwards [ev, pos, aligned] with i hi hp ha
  have inside : E.anchors.point i ∈ ball (E.anchors.point i) (c * V.hitScale ρ i ^ radius) :=
    mem_ball_self (mul_pos hc (pow_pos hp _))
  have bound := (hi _ inside).2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, V.freeze_anchor, retain.project_eq keep, ha] at bound
  rw [dist_comm, dist_eq_norm]
  exact bound

#print axioms inputsAtAnchor.lower_error

end Hilbert16.CleanRoom.LiftRequest
