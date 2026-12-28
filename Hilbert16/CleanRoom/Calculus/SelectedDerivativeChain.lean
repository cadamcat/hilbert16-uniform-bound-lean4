import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeWord
import Hilbert16.CleanRoom.Calculus.SymbolChildren
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Derivative chains on their selected packet data -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The chosen data along retained derivative words. Each output core is
formed with the symbols of the actual preceding datum. Source:
`04-calculus.tex:245–313,356–402`. -/
structure SelectedDerivativePackets (hm : 0 < m) (D : PacketData C) where
  packet : List (ComplexDerivativeSlot (n + k)) → PacketCore Tag F n b
  data : ∀ w, PacketData (packet w)
  root : (⟨packet [], data []⟩ : (Q : PacketCore Tag F n b) × PacketData Q) = ⟨C, D⟩
  kept : ∀ w slot, (retainedKept hm (packet w) (data w) slot).core = packet (slot :: w)

namespace SelectedDerivativePackets

variable {hm : 0 < m} {D : PacketData C} (P : SelectedDerivativePackets hm D)

private def step {w : List (ComplexDerivativeSlot (n + k))} {Q : PacketCore Tag F n b} {A : PacketData Q}
    (prior : SelectedDerivativeWord hm D w Q A) (slot : ComplexDerivativeSlot (n + k))
    {R : PacketCore Tag F n b} (same : (retainedKept hm Q A slot).core = R) (next : PacketData R) :
    SelectedDerivativeWord hm D (slot :: w) R next := by
  subst R
  exact prior.cons slot next

/-- Each word reads the compositions from the exact selected packets and
data of its suffixes. -/
def word : ∀ w, SelectedDerivativeWord hm D w (P.packet w) (P.data w)
  | [] => by
    have same := congrArg (fun T : (Q : PacketCore Tag F n b) × PacketData Q =>
      SelectedDerivativeWord hm D [] T.1 T.2) P.root
    exact same.symm ▸ SelectedDerivativeWord.nil
  | slot :: w => step (word w) slot (P.kept w slot) (P.data (slot :: w))

/-- The selected cores and their symbols give the derivative identities
and positivity used in the decay induction. -/
def chain (positive : C.tree.array.IsPositive) : DerivativeChain C hm where
  packet := P.packet
  empty := congrArg Sigma.fst P.root
  data := P.data
  positive w := (P.word w).positive positive
  logarithm w := (P.word w).logarithm
  symbols w slot j := (retainedSymbols (P.packet w) (P.data w) j slot).atlas
  raw_step w slot sign α := by
    rw [← P.kept w slot]
    exact retainedKept_raw hm _ _ slot sign α
  children_step w slot sign i π c hc := by
    rw [← P.kept w slot, retainedKept_children hm _ _ slot]
    exact Set.mem_union_left _ hc
  symbol_nonneg w slot j sign c hc := retainedSymbols_children_nonneg _ _ j slot sign hc

#print axioms word
#print axioms chain

end SelectedDerivativePackets

end Hilbert16.CleanRoom.JointGrowth
