import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Derivative fibers before the symbol's owning band

Source: 04-calculus.tex:245–268,315–354,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Before the contributing symbol can take a nonzero raw child, its
mixed fiber has the output's own tail prefix at the read depth. -/
theorem mixedFiber_tail_agrees_before_symbol (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p q : Fin m) (π : Space p.val)
    {sign : Bool} {d e : Fin (m + 1)} {α : Space d.val} {f : Space d.val × Space d.val}
    (before : e.val ≤ d.val) (owning : e.val ≤ q.val)
    (zero : ∀ (i : Fin m), i < q → ∀ x : Space i.val,
      (S q).tree.children sign i x ⊆ ({0} : Set ℝ))
    (member : f ∈ mixedFiber V S p π q sign d α) :
    f.1 ∘ Fin.castLE before = α ∘ Fin.castLE before := by
  have fiber := (finite_rawPrefixProductFiber V.tree (S q).tree sign (Nat.le_of_lt_succ d.isLt) α).mem_toFinset.mp member
  funext a
  let b := Fin.castLE before a
  let i : Fin m := ⟨b.val, a.isLt.trans_le (owning.trans q.isLt.le)⟩
  have earlier : i < q := Fin.lt_def.mpr (a.isLt.trans_le owning)
  have fixed : f.2 b = 0 := Set.mem_singleton_iff.mp
    (zero i earlier (fun x => f.2 ⟨x.val, x.isLt.trans b.isLt⟩) (fiber.2.1 b))
  simpa only [Function.comp_apply, Pi.add_apply, fixed, add_zero] using congrFun fiber.2.2 b

#print axioms mixedFiber_tail_agrees_before_symbol

end Hilbert16.OwningSymbols
