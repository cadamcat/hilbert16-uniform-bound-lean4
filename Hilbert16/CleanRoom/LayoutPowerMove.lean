import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectSquare
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Power displacements in the square map and the records

Take the segment from the independent anchor in the available ball.
The first derivative bound costs exactly the specified loss in
each of the two readings.
Source: `05-elimination.tex:184–200,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M radius loss pw : ℕ} {a z : ℕ → Space N} {ρ : ℕ → ℝ}

theorem PowerMove.image {f : ℕ → Space N → Space M} {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (move : PowerMove a z ρ (max radius (pw + loss)))
    (derivative : ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c * ρ i ^ radius),
      DifferentiableAt ℝ (f i) x ∧ ‖fderiv ℝ (f i) x‖ ≤ K * (ρ i ^ loss)⁻¹) :
    PowerMove (fun i => f i (a i)) (fun i => f i (z i)) ρ pw := by
  intro d hd
  filter_upwards [unit, move.lower (le_max_left _ _) unit c hc,
    move.lower (le_max_right _ _) unit (d / K) (div_pos hd hK), derivative] with i hu hz hs he
  have pos := mul_pos hc (pow_pos hu.1 radius)
  have bound := (convex_ball (a i) (c * ρ i ^ radius)).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (he x hx).1) (fun x hx => (he x hx).2) (mem_ball_self pos) (mem_ball.mpr hz)
  rw [dist_eq_norm]
  rw [dist_eq_norm] at hs
  have hr := hu.1
  refine bound.trans_lt ((mul_lt_mul_of_pos_left hs (by positivity : 0 < K * (ρ i ^ loss)⁻¹)).trans_eq ?_)
  rw [pow_add]
  field_simp

namespace Layout

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {L : Layout C e r} {p : Powers} {accuracy : Option ℕ}
  {time : ℕ → ℕ} {q : ℕ → Space (X.n + e)}

theorem output_differentiable (L : Layout C e r) {i : ℕ} {x : Space (X.n + e)}
    (inside : x ∈ L.domain i) : DifferentiableAt ℝ (L.output i) x := by
  let g := coordinateSelector (𝕜 := ℝ) L.records
  have read : DifferentiableAt ℝ C.atStart (L.assemble i x) :=
    (C.earlier.analytic_input _ inside).differentiableAt
  exact g.differentiableAt.comp x (read.comp x
    ((L.assemble_contDiff i).differentiable (by simp) _))

theorem Bounds.square_move (bounds : L.Bounds ρ order p accuracy)
    (tends : Tendsto time atTop atTop)
    (unit : ∀ᶠ i in atTop, 0 < ρ (time i) ∧ ρ (time i) ≤ 1)
    (move : PowerMove (L.anchor ∘ time) q (ρ ∘ time) (max p.availableSource (pw + p.forward 1))) :
    PowerMove (fun i => L.square (time i) (L.anchor (time i)))
      (fun i => L.square (time i) (q i)) (ρ ∘ time) pw := by
  obtain ⟨c, _, _, K, hc, _, _, hK, ev⟩ := bounds
  refine PowerMove.image (f := L.square ∘ time) hc hK unit move ?_
  filter_upwards [tends.eventually ev] with i hi x hx
  refine ⟨L.square_differentiable (i := time i) (hi.1 hx), ?_⟩
  rw [← norm_iteratedFDeriv_one]
  exact (hi.2.2.1 x hx 1 le_rfl (by omega)).1

theorem Bounds.record_move (bounds : L.Bounds ρ order p accuracy)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (move : PowerMove L.anchor q ρ (max p.availableSource (pw + p.record 1))) :
    PowerMove (fun i => L.output i (L.anchor i)) (fun i => L.output i (q i)) ρ pw := by
  obtain ⟨c, _, _, K, hc, _, _, hK, ev⟩ := bounds
  refine PowerMove.image (f := L.output) hc hK unit move ?_
  filter_upwards [ev] with i hi x hx
  refine ⟨L.output_differentiable (i := i) (hi.1 hx), ?_⟩
  rw [← norm_iteratedFDeriv_one]
  exact (hi.2.2.1 x hx 1 le_rfl (by omega)).2

end Layout

#print axioms PowerMove.image
#print axioms Layout.output_differentiable
#print axioms Layout.Bounds.square_move
#print axioms Layout.Bounds.record_move

end Hilbert16.CleanRoom
