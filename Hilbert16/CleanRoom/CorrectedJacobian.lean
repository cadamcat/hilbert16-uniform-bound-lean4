import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutRecordDerivative
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
/-! # The inverse Jacobian at a corrected point

When the location and its image move by less than their respective
power radii, the original inverse applies at the new point. Its
first derivative supplies a uniform inverse Jacobian loss there.
Source: `05-elimination.tex:184–200,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {L : Layout C e r} {p : Powers} {accuracy : Option ℕ}
  {ρ : ℕ → ℝ} {s : ℕ → ℕ} {z : ℕ → Space (X.n + e)}

theorem square_differentiable (L : Layout C e r) {i : ℕ} {x : Space (X.n + e)}
    (inside : x ∈ L.domain i) : DifferentiableAt ℝ (L.square i) x := by
  let g := coordinateSelector (𝕜 := ℝ) L.squarePosition
  have eq : L.square i =ᶠ[𝓝 x] g ∘ C.atStart ∘ L.assemble i := by
    filter_upwards [(L.domain_open i).mem_nhds inside] with y hy
    exact funext (L.square_read i y hy)
  have read : DifferentiableAt ℝ C.atStart (L.assemble i x) :=
    (C.earlier.analytic_input _ inside).differentiableAt
  exact (g.differentiableAt.comp x (read.comp x
    ((L.assemble_contDiff i).differentiable (by simp) _))).congr_of_eventuallyEq eq

theorem Bounds.corrected_jacobian (bounds : L.Bounds ρ order p accuracy)
    (one : 1 ≤ order) (tends : Tendsto s atTop atTop)
    (move : PowerMove (L.anchor ∘ s) z (ρ ∘ s) p.inverseSource)
    (image : PowerMove (fun i => L.square (s i) (L.anchor (s i)))
      (fun i => L.square (s i) (z i)) (ρ ∘ s) p.image) :
    L.JacobianBound s z (ρ ∘ s) (p.inverseDerivative 1) := by
  obtain ⟨c, d, b, K, _, hd, hb, hK, ev⟩ := bounds
  refine ⟨K, hK, ?_⟩
  filter_upwards [tends.eventually ev, move d hd, image b hb] with i hi hz hy
  obtain ⟨_, room, _, _, _, B, _⟩ := hi
  let y := L.square (s i) (z i)
  have src : z i ∈ ball (L.anchor (s i)) (d * ρ (s i) ^ p.inverseSource) := hz
  have mem : y ∈ ball (L.square (s i) (L.anchor (s i))) (b * ρ (s i) ^ p.image) := hy
  have back : B.inverse y = z i := B.left_inverse _ src mem
  have df := L.square_differentiable (i := s i) (room (B.maps_to _ mem))
  obtain ⟨_, inv, eq⟩ := L.inverse_square_derivative B one mem df
  rw [back] at inv eq
  refine ⟨inv, ?_⟩
  rw [eq, ← norm_iteratedFDeriv_one]
  exact B.derivative_bound 1 le_rfl one y mem

#print axioms square_differentiable
#print axioms Bounds.corrected_jacobian

end Hilbert16.CleanRoom.Layout
