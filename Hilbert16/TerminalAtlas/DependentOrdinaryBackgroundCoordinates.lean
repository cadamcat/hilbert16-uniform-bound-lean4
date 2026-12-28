import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.OrdinaryBackgroundCoordinates
import Hilbert16.TerminalAtlas.OrdinaryBackgroundFlag
/-!
# Independent coordinates from dependent background identities

The scales and the entire prescribed ordinary and free anchor tuple are
retained. Free-node backgrounds are chosen from the actual ordinary
background vector; the dependent-node identities supply every equation.
Source: 02-flags.tex:25–49,94–105.
-/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Construct a real independent chart without imposing a sequence
background identity at free nodes. The output flag has the same scales
as the supplied flag and the prescribed ordinary backgrounds at all nodes. -/
def dependentOrdinaryBackgroundCoordinates {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (A : FlagSequence F) (hsaturated : Saturated A)
    (ordinary : ℕ → Space n) (hlimit : Tendsto ordinary atTop (𝓝 b))
    (U : Set (Space n)) (hU : IsOpen U) (hb : b ∈ U)
    (hordinary : ∀ q, ordinary q ∈ U)
    (background : Space n → Space m) (hanalytic : AnalyticOnNhd ℝ background U)
    (bound : ℝ) (hbound : 0 < bound) (hbounded : ∀ t ∈ U, ‖background t‖ ≤ bound)
    (hdependent : ∀ q i, i ∉ Set.range F.freeNode →
      A.background q i = background (ordinary q) i) : RealFlagCoordinates F n b :=
  ordinaryBackgroundCoordinates
    (ordinaryBackgroundFlag A ordinary hlimit background (hanalytic b hb).continuousAt
      hdependent)
    hsaturated ordinary hlimit U hU hb hordinary background hanalytic bound hbound hbounded
    (fun _ => rfl)

end Hilbert16.TerminalAtlas
