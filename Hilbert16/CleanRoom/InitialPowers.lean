import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InverseMargin
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # The initial powers for a comparison before correction

The available source power stays fixed. Choose a smaller inverse
ball and an image power paying the full inverse Jacobian loss.
An image error at this power suffices for the inverse displacement,
independently of the exponent of the original comparison box.
Source: `05-elimination.tex:184–200,383–400,425–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order pw loss : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {L : Layout C e r} {ρ : ℕ → ℝ}

def comparisonPowers (order pw loss : ℕ) : Powers :=
  (uniform_condition order pw loss).choose.shrink pw

theorem comparisonPowers_source : (comparisonPowers order pw loss).availableSource = pw := rfl

theorem comparisonPowers_image :
    let p := comparisonPowers order pw loss
    p.inverseSource + p.inverseJacobian ≤ p.image := le_max_right _ _

theorem JacobianBound.comparison (inv : L.JacobianBound id L.anchor ρ loss)
    (center : ∀ᶠ i in atTop, L.assemble i (L.anchor i) = E.anchors.point i)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (order : ℕ) :
    L.Bounds ρ order (comparisonPowers order pw loss) none := by
  obtain ⟨size, _, condition⟩ := (uniform_condition order pw loss).choose_spec
  have bound := condition L id L.anchor ρ E.anchors.point center
    (Tracks.self tendsto_id E.anchors.ordinary_converges) lim unit room inv
  exact (L.boundsAt_self _ _ _ _).mp (boundsAt_shrink bound unit size.le)

#print axioms comparisonPowers
#print axioms comparisonPowers_image
#print axioms JacobianBound.comparison

end Hilbert16.CleanRoom.Layout
