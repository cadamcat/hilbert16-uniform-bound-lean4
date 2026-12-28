import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Constant coefficient tails with their formal single term retained -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols

open private constTailAtlas from Hilbert16.OwningSymbols.Pending.TailConst

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At the extended prefix keep the constant atlas and its single coefficient.
Source: 04-calculus.tex:245–313,362–365. -/
theorem retainedConstTail_exists (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) :
    ∃ T : PacketTailCore C D p π (fun _ => liftedConstant Tag (n + k) c),
      T.KeepsOrders ∧ T.atlas = constTailAtlas p π c ∧ ∀ sign, (T.atlas.tree.array sign).toHahnSeries =
        HahnSeries.single
          (exponentOfCoordinates m (fun j => if h : j.val < p.val then π ⟨j.val, h⟩ else 0))
          (ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const) := by
  refine ⟨constTailCoreOf C D p π c, constTailCoreOf_keepsOrders C D p π c, rfl, ?_⟩
  intro sign
  apply HahnSeries.ext
  funext ν
  rfl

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

theorem retainedConstTail_array (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) (sign : Bool) :
    ((retainedConstTail C D p π c).atlas.tree.array sign).toHahnSeries =
      HahnSeries.single
        (exponentOfCoordinates m (fun j => if h : j.val < p.val then π ⟨j.val, h⟩ else 0))
        (ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const) := by
  apply HahnSeries.ext
  funext ν
  rfl

end Hilbert16.RetestCompatibility.DerivativePassive
