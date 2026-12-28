import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagReferenceCovered
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The reference regime of the constant chart core -/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

/-- A tail of the chart's reference sequence is a regime for its constant core. -/
theorem initialChartCore_regime {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
    (htail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    Nonempty (PacketRegimeWitness (initialChartCore C hm E V hV hVsub)) := by
  let core := initialChartCore C hm E V hV hVsub
  obtain ⟨N, hN⟩ := eventually_atTop.mp (flagReference_covered E htail)
  have hshift : Tendsto (fun q : ℕ => q + N) atTop atTop :=
    tendsto_atTop.mpr fun Q => eventually_atTop.mpr ⟨Q, fun q hq => by omega⟩
  refine ⟨{
    point := fun q => C.reference (q + N)
    admissible := fun q => hN (q + N) (by omega)
    ordinary_converges := C.ordinary_limit.comp hshift
    flag := C.flag.tail N
    flag_saturated := C.flag_saturated.tail N
    flag_scale := ?_
    flag_background := ?_ }⟩
  · intro q i
    change C.flag.scale (q + N) i = _
    rw [C.reference_scale]
    exact core.realScale_identity _ (hN (q + N) (by omega)) i
  · intro q i
    change C.flag.background (q + N) i = _
    rw [C.reference_background]
    exact (congrArg Complex.re
      (core.realBackground_identity _ (hN (q + N) (by omega)) i)).symm

end Hilbert16.TerminalAtlas
