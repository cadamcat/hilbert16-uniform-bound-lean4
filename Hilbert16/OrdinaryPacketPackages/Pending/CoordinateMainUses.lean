import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set
open Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Unfold `sourceMainUses` and `coordinateTransitionPair`. The tree of the coordinate
core is `coordinateTree`, whose children are `{0}` at every prefix. By `exact_terms` of
`sourcePrefixTruncation`, `a` is a term iff `a ∈ {0} ∩ Iio (max 0 t.budget + 1)`, iff `a = 0`
(`sourcePrefixTruncation_positive`: the cutoff is positive). So the mapped child list has the single
element the zero-child fringe use (`Finset.mem_toList`, `List.mem_map`), and the parent use is the
head of both lists (`List.mem_cons`).
source: 03-separation.tex:62–76; 04-calculus.tex:101–158,210–285.
constants: none. -/
/-- On the coordinate core, the main uses of a transition are its parent use and its zero-child
fringe use.
Source: 03-separation.tex:62–76; 04-calculus.tex:101–158,210–285. -/
theorem mem_sourceMainUses_coordinateCore (P : RealPacketField Tag F n b) (j : Fin n)
    (t : TransitionRequest m) (y : PacketDomainUse m) :
    y ∈ sourceMainUses (coordinateCore P j) t ↔ y ∈ coordinateTransitionPair t := by
  set Q := sourcePrefixTruncation (coordinateCore P j).tree t.sign t.band t.prefixValues t.budget
  have hchildren :
      (coordinateCore P j).tree.children t.sign t.band t.prefixValues = ({0} : Set ℝ) := by
    dsimp [coordinateCore, coordinateAtlas, coordinateTree]
  have hterms : ∀ a : ℝ, a ∈ Q.terms ↔ a = 0 := by
    intro a
    rw [Q.exact_terms a, hchildren, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl, _⟩
      rfl
    · rintro rfl
      exact ⟨rfl, sourcePrefixTruncation_positive (coordinateCore P j).tree t.sign t.band
        t.prefixValues t.budget⟩
  have hfin : Q.terms = {0} := by
    ext a
    rw [hterms a, Finset.mem_singleton]
  unfold sourceMainUses coordinateTransitionPair
  rw [hfin, Finset.toList_singleton]
  exact Iff.rfl

end Hilbert16.OrdinaryPacketPackages
