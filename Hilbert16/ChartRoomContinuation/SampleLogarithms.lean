import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.Pending.FlagLogUnique
/-! # Chart logarithms at a common complex sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- At the same ordinary target and free logarithms, the chart determination
has the original band logarithms. The triangular equations identify all
components from these data. Source: `02-flags.tex:338–364`,
`04-calculus.tex:795–812,839–846`. -/
theorem chartDetermination_logarithm_eq_at_sample
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {band : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain)
    (P : FreePath F) (f : ℂ → ComplexSpace n) (U : Set ℂ)
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (ordinary : f z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z) :
    ∀ l, (chartDetermination E P f U hU hf).logarithm l z =
      (T.geometry.determination sign band).logarithm l z := by
  let B := T.geometry.determination sign band
  have hzB : z ∈ B.domain := T.geometry.domain_inside sign band hz
  have oldLogs := flagLogVector_unique F (E.background (T.ordinary.value z)) (T.path.freeLog z)
    (fun l => B.logarithm l z) (B.free_identity z hzB) (fun l dependent => by
      rw [B.dependency_identity z hzB l dependent, rooms.1 sign band z hz l])
  intro l
  change flagLogVector F (E.background (f z)) (P.freeLog z) l = B.logarithm l z
  rw [ordinary, freeLog]
  exact (congrFun oldLogs l).symm

#print axioms chartDetermination_logarithm_eq_at_sample

end Hilbert16.OneRateLayers
