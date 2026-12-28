import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common inverse powers before and after the correction

The derivative of the first inverse bounds the inverse Jacobian
also at its central point. Thus the same choice of powers applies
whether the prescribed point is corrected or left at the independent
anchor.
Source: `05-elimination.tex:184–200,383–400,425–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem PowerMove.self {N : ℕ} (a : ℕ → Space N) {ρ : ℕ → ℝ} (power : ℕ)
    (pos : ∀ᶠ i in atTop, 0 < ρ i) : PowerMove a a ρ power := by
  intro c hc
  filter_upwards [pos] with i hi
  rw [dist_self]
  exact mul_pos hc (pow_pos hi _)

namespace Layout

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {L : Layout C e r} {p : Powers} {accuracy : Option ℕ}
  {ρ : ℕ → ℝ}

def correctionPowers (order pw : ℕ) (p : Powers) : Powers :=
  (uniform_condition order pw (p.inverseDerivative 1)).choose

theorem Bounds.before_correction (bounds : L.Bounds (C.hitScale ρ) order p accuracy)
    (one : 1 ≤ order) (center : ∀ᶠ i in atTop, L.assemble i (L.anchor i) = E.anchors.point i)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (target pw : ℕ) (le : p.availableSource ≤ pw) :
    L.Bounds (C.hitScale ρ) target (correctionPowers target pw p) none := by
  have pos := unit.mono fun _ h => h.1
  have jac := bounds.corrected_jacobian (s := id) (z := L.anchor) one tendsto_id
    (PowerMove.self _ _ pos) (PowerMove.self _ _ pos)
  have room := L.cut_room bounds center unit le
  have build := (uniform_condition target pw (p.inverseDerivative 1)).choose_spec.2.2 L
  exact (L.boundsAt_self _ _ _ _).mp (build id L.anchor _ E.anchors.point center
    (Tracks.self tendsto_id E.anchors.ordinary_converges) lim unit room jac)

end Layout

#print axioms PowerMove.self
#print axioms Layout.correctionPowers
#print axioms Layout.Bounds.before_correction

end Hilbert16.CleanRoom
