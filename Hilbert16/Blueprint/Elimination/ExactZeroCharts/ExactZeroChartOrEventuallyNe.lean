import Hilbert16.Blueprint.Elimination.DerivativeCenter.DerivativeCoordinate
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinary
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.Comap
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.ExactZeroChartOfCenter
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.ExistsZeroWidthSubsequenceOrEventuallyNe
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `DerivativeCoordinate.exactZeroChart_or_eventually_ne`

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

/-- Along a derivative center, if every width-vanishing subsequence `wsub`
carrying zero center values admits an exact zero chart for `C.center` at
`C.centerAnchors.comap wsub hwsub`, then either `P` admits an exact zero chart
at `A` (by lifting along `C.exactZeroChart_of_center`), or the width coordinate
is eventually nonzero. Source: `05-elimination.tex:725–748`. -/
theorem DerivativeCoordinate.exactZeroChart_or_eventually_ne
    {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
    {P : RealPacketField Tag F (n + 1) b} {limit : OrdinaryPacketLimit P}
    {A : PacketRegimeWitness P.core} (C : DerivativeCoordinate P limit A)
    (hzero : ∀ q, P.value (A.point q) = 0)
    (IH : ∀ (wsub : ℕ → ℕ) (hwsub : StrictMono wsub),
      (∀ q, lastOrdinary (C.anchors.point (C.centerSubsequence (wsub q))) = 0) →
      (∀ q, C.center.value ((C.centerAnchors.comap wsub hwsub).point q) = 0) →
      Nonempty (ExactZeroChart C.center (C.centerAnchors.comap wsub hwsub))) :
    Nonempty (ExactZeroChart P A) ∨
    (∀ᶠ q in atTop,
      lastOrdinary (C.anchors.point (C.centerSubsequence q)) ≠ 0) := by
  rcases C.exists_zero_width_subsequence_or_eventually_ne hzero with
    ⟨wsub, hwsub, hw, hzc⟩ | hne
  · obtain ⟨E⟩ := IH wsub hwsub hw hzc
    exact Or.inl ⟨C.exactZeroChart_of_center
      (C.centerAnchors.comap wsub hwsub) wsub hwsub (fun _ => rfl) hw E⟩
  · exact Or.inr hne
