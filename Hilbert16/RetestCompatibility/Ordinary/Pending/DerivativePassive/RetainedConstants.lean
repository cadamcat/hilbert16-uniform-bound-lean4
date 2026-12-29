import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OwningSymbols.Pending.TailConst
/-! # Constant coefficient tails with their formal single term retained -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols

open private constTailAtlas from Hilbert16.OwningSymbols.Pending.TailConst

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Retain the constant tail itself with its formal coefficient and empty list of sources.
Source: 04-calculus.tex:245–313,356–365,407–415. -/
def retainedConstTail (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) :
    PacketTailCore C D p π (fun _ => liftedConstant Tag (n + k) c) :=
  constTailCoreOf C D p π c

theorem retainedConstTail_keeps (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) :
    (retainedConstTail C D p π c).KeepsOrders :=
  constTailCoreOf_keepsOrders C D p π c

end Hilbert16.RetestCompatibility.DerivativePassive
