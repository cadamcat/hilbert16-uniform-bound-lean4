import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.RealAnchors
/-! # The real reference background in chart rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- Beyond the prescribed cut the real reference background is locally the
chart background of the ordinary test. Source: `02-flags.tex:338–364`,
`04-calculus.tex:46–57,795–812`. -/
theorem referenceBackground_eventually_eq_chart
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (i : ι) (rooms : ChartTestRooms E (A.test i))
    (first : Fin m) (first_zero : first.val = 0)
    {u : ℝ} (past : (A.test i).workingAnchor - R.backstep < u) :
    (fun v => (A.test i).path.referenceBackground v) =ᶠ[𝓝 u]
      (fun v j => (E.background ((A.test i).ordinary.value v) j).re) := by
  filter_upwards [Ioi_mem_nhds past] with v hv
  have inside := (A.test i).root_ray_of_cut_lt first first_zero true hv
  funext l
  have chart := rooms.1 true first (v : ℂ) inside l
  have reference := Hilbert16.Separation.band_background_eq_reference_on_real
    (A := A) i true first l inside
  exact congrArg Complex.re (reference.symm.trans chart)

#print axioms referenceBackground_eventually_eq_chart

end Hilbert16.OneRateLayers
