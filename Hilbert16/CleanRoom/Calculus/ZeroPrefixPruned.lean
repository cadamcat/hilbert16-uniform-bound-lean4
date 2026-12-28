import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.BandProduct
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Trees pruned at their zero prefixes

The cleanup keeps the raw zero-prefix packets and inserts a zero packet where there is none
(`04-calculus.tex:494–499,571–573`). A packet whose tree is pruned at its zero prefixes (`ZeroPrefixPruned`: a zero
prefix with a child is reachable) already carries these zero packets. The zero branch at every zero prefix gives a
pruned tree (`zeroPrefixPruned_of_branches`). Source: `04-calculus.tex:494–499,571–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The tree of a packet is pruned at its zero prefixes: a zero prefix with a child is reachable. -/
def ZeroPrefixPruned (C : PacketCore Tag F n b) : Prop :=
  ∀ sign (j : Fin m) (a : ℝ), a ∈ C.tree.children sign j 0 →
    reachableRawPrefix C.tree sign j.isLt.le (0 : Space j.val)

/-- The zero branch at every zero prefix gives a tree pruned at its zero prefixes. -/
theorem zeroPrefixPruned_of_branches {C : PacketCore Tag F n b} (branches : ZeroPrefixBranches C) :
    ZeroPrefixPruned C :=
  fun sign _ _ _ _ => branches sign _

#print axioms zeroPrefixPruned_of_branches

end Hilbert16.CleanRoom
