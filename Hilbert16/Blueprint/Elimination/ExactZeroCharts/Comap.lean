import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `_root_.Hilbert16.Blueprint.PacketRegimeWitness.comap`

One declaration of `Hilbert16.Blueprint.Elimination.ExactZeroCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

/-- Reindex a `PacketRegimeWitness` along any strictly monotone subsequence. -/
def _root_.Hilbert16.Blueprint.PacketRegimeWitness.comap
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (A : PacketRegimeWitness C)
    (sub : ℕ → ℕ) (hsub : StrictMono sub) : PacketRegimeWitness C where
  point q := A.point (sub q)
  admissible q := A.admissible (sub q)
  ordinary_converges := A.ordinary_converges.comp hsub.tendsto_atTop
  flag := A.flag.reindex sub hsub
  flag_saturated := A.flag_saturated.reindex sub hsub
  flag_scale q i := A.flag_scale (sub q) i
  flag_background q i := A.flag_background (sub q) i
