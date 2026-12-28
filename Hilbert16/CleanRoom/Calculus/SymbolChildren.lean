import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
/-! # The children of an owning derivative symbol at its own node

The tree of the owning derivative symbol of a node starts at this node, and its children there are nonnegative: the tree of a free
node has the child zero alone, and the one of a dependent node has the support of its series.
Source: `04-calculus.tex:315–354,356–390,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The children of the owning symbol of a node at this node are nonnegative. Source: `04-calculus.tex:315–354,356–390`. -/
theorem retainedSymbols_children_nonneg (C : PacketCore Tag F n b) (D : PacketData C) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) {a : ℝ}
    (h : a ∈ (retainedSymbols C D j slot).atlas.tree.children sign j 0) : 0 ≤ a := by
  change a ∈ (retainedOwningTail C D j slot).atlas.tree.children sign j 0 at h
  by_cases hj : j ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D j slot hj] at h
    have children := (freeSymbolAtlas_exists C j slot hj.choose hj.choose_spec).some.children sign j 0
    change a ∈ (freeSymbolAtlas_exists C j slot hj.choose hj.choose_spec).some.atlas.tree.children sign j 0 at h
    rw [children] at h
    exact (Set.mem_singleton_iff.mp h).ge
  · have hi := dependent_has_next j hj
    rw [retainedOwningTail_dependent C D j slot hi hj, retainedDependent_atlas] at h
    rw [(graftBand _).root_children] at h
    exact (retainedSymbolSeries C D j hi slot _ _).nonneg a h

#print axioms retainedSymbols_children_nonneg

end Hilbert16.RetestCompatibility.DerivativePassive
