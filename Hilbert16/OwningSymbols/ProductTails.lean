import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Products of tails

The product of two tails under nonnegative prefixes `π` and `π'` is a tail under
`π + π'`. After normalizing both atlases, the product atlas is the raw product: at
every label the finite sum over the raw product fiber of products of factor raws. A
request to the product is answered by the factors at the factor requests, whose
transitions are one budget deeper than the output's, lowered by the other factor's
lowest child (as for packet polynomials). The label bounds are sums over the fibers
of Leibniz products of factor bounds, the defect sources are pulled back through the
bounded factors, and the transitions follow from the exact product remainder
`f g - P Q = (f - P) g + P (g - Q)` with the factor remainders and the factor growth
on the owning fringe, the later growth being paid by the side weight.
Source: 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
  (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)

include hN₁ hN₂ in
/-- The product of two tails with normal atlases. Source: 04-calculus.tex:245–313,407–429. -/
theorem tailMul_normal (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : NormalProductControl T₁ T₂ hN₁ hN₂) :
    ∃ T : PacketTailCore C D p (π + π') (fun sign => liftedMul (g sign) (h sign)),
      T.atlas.tree.array = T₁.atlas.tree.array * T₂.atlas.tree.array ∧
        (T₁.KeepsOrders → T₂.KeepsOrders → T.KeepsOrders) := by
  exact ⟨_, normalProductTailCoreOf_spec T₁ T₂ hN₁ hN₂ hπ hπ' control⟩

end

/-- The product of two tails under nonnegative prefixes, after normalizing both.
Source: 04-calculus.tex:245–313,407–429. -/
theorem tailMul_of_normalization {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) (control : TailProductControl T₁ T₂) :
    ∃ T : PacketTailCore C D p (π + π') (fun sign => liftedMul (g sign) (h sign)),
      T.atlas.tree.array = T₁.atlas.tree.array * T₂.atlas.tree.array ∧
        (T₁.KeepsOrders → T₂.KeepsOrders → T.KeepsOrders) := by
  exact ⟨_, productTailCoreOf_spec T₁ T₂ hπ hπ' control⟩

end Hilbert16.OwningSymbols
