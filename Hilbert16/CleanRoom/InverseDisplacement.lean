import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectSquare
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutRecordDerivative
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The correction estimate measured from the corrected layout

The approximate point and its image lie in the two inverse balls at
the new anchor. The left inverse on the source ball identifies the
preimage, so the displacement uses the loss of this very layout.
Source: `05-elimination.tex:184–200,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {L : Layout C e r} {p : Powers} {accuracy : Option ℕ}
  {ρ : ℕ → ℝ} {z : ℕ → Space (X.n + e)}

theorem Bounds.displacement (bounds : L.Bounds ρ order p accuracy)
    (sourceMove : PowerMove L.anchor z ρ p.inverseSource)
    (imageMove : PowerMove (fun i => L.square i (L.anchor i)) (fun i => L.square i (z i)) ρ p.image) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, z i ∈ L.domain i ∧
      ‖L.anchor i - z i‖ ≤ K * (ρ i ^ p.inverseJacobian)⁻¹ *
        ‖L.square i (z i) - L.square i (L.anchor i)‖ := by
  obtain ⟨_, s, t, K, _, hs, ht, hK, ev⟩ := bounds
  refine ⟨K, hK, ?_⟩
  filter_upwards [ev, sourceMove s hs, imageMove t ht] with i hi hz hy
  obtain ⟨_, room, _, _, _, B, _⟩ := hi
  have inside : z i ∈ ball (L.anchor i) (s * ρ i ^ p.inverseSource) := hz
  have target : L.square i (z i) ∈ ball (L.square i (L.anchor i)) (t * ρ i ^ p.image) := hy
  have bound := B.correction _ target
  rw [B.left_inverse _ inside target, norm_sub_rev] at bound
  exact ⟨room inside, bound⟩

#print axioms Bounds.displacement

end Hilbert16.CleanRoom.Layout
