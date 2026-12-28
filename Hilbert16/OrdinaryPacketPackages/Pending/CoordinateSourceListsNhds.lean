import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Write `hB := ItemDomainLists.base_nhds C ItemDomainLists.empty`
(IndependentDerivatives/Pending/BaseItemNhds.lean). Key domains: `List.mem_flatMap` gives a use `y'`
with `U ∈ coordinateUseCutDomains C y'`; `List.mem_append` splits it into `baseUse C empty y'`
(`hB.2.2`) and `baseLabel C empty (y'.sign, y'.label)` (`hB.2.1`). Uses: `List.mem_append` splits
`coordinateSourceUseList` into the key domains (first part) and the singleton ball, a ball about the
germ of positive radius `keyRadius_pos` (`Metric.ball_mem_nhds`). Transitions: `List.mem_flatMap`
gives a generated use and the same two cases with the depth-three radius.
source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77.
constants: none. -/
private theorem coordinateKeyDomains_nhds (C : PacketCore Tag F n b)
    (y : PacketDomainUse m) (U : Set (ComplexSpace n))
    (hU : U ∈ coordinateKeyDomains C y) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  have hB := ItemDomainLists.base_nhds C ItemDomainLists.empty
  simp only [coordinateKeyDomains, List.mem_flatMap] at hU
  rcases hU with ⟨y', -, hy'⟩
  simp only [coordinateUseCutDomains, List.mem_append] at hy'
  rcases hy' with hy' | hy'
  · exact hB.2.2 y' U hy'
  · exact hB.2.1 (y'.sign, y'.label) U hy'

/-- Every key domain, and every set of the source-cut lists of the coordinate core, is a
neighbourhood of the germ point.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
theorem coordinateSourceLists_nhds (C : PacketCore Tag F n b) :
    (∀ (y : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ coordinateKeyDomains C y → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ coordinateSourceTransitionList C t → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ coordinateSourceUseList C u → U ∈ 𝓝 (fun j => (b j : ℂ))) := by
  have hkey : ∀ (y : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ coordinateKeyDomains C y → U ∈ 𝓝 (fun j => (b j : ℂ)) :=
    coordinateKeyDomains_nhds C
  refine ⟨hkey, fun t U hU => ?_, fun u U hU => ?_⟩
  · simp only [coordinateSourceTransitionList, List.mem_flatMap, List.mem_append,
      List.mem_singleton] at hU
    rcases hU with ⟨y, -, hU | rfl⟩
    · exact hkey y U hU
    · exact Metric.ball_mem_nhds _ (keyRadius_pos C 3 y)
  · simp only [coordinateSourceUseList, List.mem_append, List.mem_singleton] at hU
    rcases hU with hU | rfl
    · exact hkey u U hU
    · exact Metric.ball_mem_nhds _ (keyRadius_pos C (useLevel u) u)

end Hilbert16.OrdinaryPacketPackages
