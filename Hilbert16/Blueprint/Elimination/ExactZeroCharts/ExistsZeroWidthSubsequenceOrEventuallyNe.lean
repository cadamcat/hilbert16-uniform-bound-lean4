import Hilbert16.Blueprint.Elimination.DerivativeCenter.CenterZeroOfLastOrdinaryZero
import Hilbert16.Blueprint.Elimination.DerivativeCenter.DerivativeCoordinate
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinary
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.Comap
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.VanishingSubseqOrEventuallyNe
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
# `DerivativeCoordinate.exists_zero_width_subsequence_or_eventually_ne`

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

/-- Along a derivative center, either the width coordinate vanishes along a
strictly monotone subsequence `wsub` (at which `C.center.value` also vanishes
when `P` vanishes along `A`), or the width coordinate is eventually nonzero.
Source: `05-elimination.tex:725–748`. -/
theorem DerivativeCoordinate.exists_zero_width_subsequence_or_eventually_ne
    {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
    {P : RealPacketField Tag F (n + 1) b} {limit : OrdinaryPacketLimit P}
    {A : PacketRegimeWitness P.core} (C : DerivativeCoordinate P limit A)
    (hzero : ∀ q, P.value (A.point q) = 0) :
    (∃ wsub : ℕ → ℕ, StrictMono wsub ∧
      (∀ q, lastOrdinary (C.anchors.point (C.centerSubsequence (wsub q))) = 0) ∧
      (∀ q, C.center.value (C.centerAnchors.point (wsub q)) = 0)) ∨
    (∀ᶠ q in atTop,
      lastOrdinary (C.anchors.point (C.centerSubsequence q)) ≠ 0) := by
  rcases vanishing_subseq_or_eventually_ne
    (fun q => lastOrdinary (C.anchors.point (C.centerSubsequence q))) with
    ⟨wsub, hwsub, hw⟩ | hne
  · exact Or.inl ⟨wsub, hwsub, hw, fun q =>
      C.center_zero_of_lastOrdinary_zero
        (C.centerAnchors.comap wsub hwsub) wsub hwsub (fun _ => rfl) hw hzero q⟩
  · exact Or.inr hne
