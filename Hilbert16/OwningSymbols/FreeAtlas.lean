import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.FreeOwningDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Tail atlases of free-node symbols

At a free node `i = F.freeNode l` the current scale `Z_{i,i}` is the
independent free coordinate `x_{n+l}` on every current room, so
`D log W_i = -D Z_{i,i}` is the constant `freeSymbolValue slot l`. Its tail
atlas carries the actual symbol at its band root, constants elsewhere and the
single exponent zero. Source: 04-calculus.tex:356–363.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The owning derivative of a free node: minus the slot derivative of the free
coordinate `x_{n+l}`. Source: 04-calculus.tex:362–363. -/
def freeSymbolValue (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) : ℂ :=
  -((Pi.single slot.1 (if slot.2 then Complex.I else 1) : ComplexSpace (n + k))
    (Fin.natAdd n l))

open Classical in
/-- A tail atlas of a free-node symbol: the actual symbol function at the band
root `⟨i, 0⟩`, globally defined constants at every other label (the symbol on
zero prefixes, zero otherwise), every child set `{0}` and the single exponent
zero. Source: 04-calculus.tex:356–363. -/
structure FreeSymbolAtlas (C : PacketCore Tag F n b) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) (c : ℂ) where
  atlas : PacketAtlas Tag F n b
  root : ∀ sign, atlas.raw sign ⟨i.castSucc, 0⟩ = owningDerivativeFunction C sign i slot
  children : ∀ sign (j : Fin m) (α : Space j.val), atlas.tree.children sign j α = {0}
  array_support : ∀ sign ν, (atlas.tree.array sign).coeff ν ≠ 0 → ν = 0
  other_cover : ∀ sign (α : PacketLabel m), α ≠ ⟨i.castSucc, 0⟩ → ∀ t : Tag,
    ∃ r : (atlas.raw sign α).Representative,
      (atlas.raw sign α).tag r = t ∧ (atlas.raw sign α).domain r = Set.univ
  other_value : ∀ sign (α : PacketLabel m), α ≠ ⟨i.castSucc, 0⟩ →
    ∀ r x, (atlas.raw sign α).value r x = if α.2 = 0 then c else 0
  other_domain : ∀ sign (α : PacketLabel m), α ≠ ⟨i.castSucc, 0⟩ →
    ∀ r : (atlas.raw sign α).Representative, (atlas.raw sign α).domain r = Set.univ

end Hilbert16.OwningSymbols
