import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ScaleProduct
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.ScaleTail
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-! # Scale tails retaining the product of the exponential and monomial arrays -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Hilbert16.ExponentialMonomial Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Changing the proof of a tail's prefix does not change its array. -/
theorem tail_array_cast {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (h : π = π') (T : PacketTailCore C D p π g) :
    ((h ▸ T).atlas.tree.array) = T.atlas.tree.array := by
  subst π'
  rfl

/-- Multiply the given exponential and later monomial tails at the zero prefix.
The scale formula replaces the root by its germ-equivalent expression.
Source: 04-calculus.tex:245–313,315–354,362–365. -/
def retainedScaleProduct (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode)
    (Texp : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)))
    (Tmon : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p (laterShiftExponent F l 1)))
    (control : TailProductControl Texp Tmon) :
    PacketTailCore C D p 0 (fun sign => bandScale C sign p l) :=
  let M := productTailCoreOf Texp Tmon (fun _ => le_rfl) (fun _ => le_rfl) control
  let h00 : (0 : Space p.val) + 0 = 0 := add_zero 0
  congrTailCoreOf (h00 ▸ M) hp
    (fun sign => (scaleProduct_spec C sign p l hdep hl).1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.2)

/-- The retained scale tail has the actual product atlas and the product array.
Source: 04-calculus.tex:245–313,315–354,362–365. -/
theorem retainedScaleProduct_spec (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode)
    (Texp : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)))
    (hexp : Texp.KeepsOrders)
    (Tmon : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p (laterShiftExponent F l 1)))
    (hmon : Tmon.KeepsOrders) (control : TailProductControl Texp Tmon) :
    (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).KeepsOrders ∧
    (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).atlas.tree.array =
      Texp.atlas.tree.array * Tmon.atlas.tree.array := by
  let M := productTailCoreOf Texp Tmon (fun _ => le_rfl) (fun _ => le_rfl) control
  have hM := productTailCoreOf_spec Texp Tmon (fun _ => le_rfl) (fun _ => le_rfl) control
  have h00 : (0 : Space p.val) + 0 = 0 := add_zero 0
  have hT := congrTailCoreOf_spec (g' := fun sign => bandScale C sign p l) (h00 ▸ M) hp
    (fun sign => (scaleProduct_spec C sign p l hdep hl).1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.2)
  refine ⟨hT.2 (PacketTailCore.keepsOrders_cast h00 M (hM.2 hexp hmon)), ?_⟩
  exact (congrArg (fun V : PacketTree m n b => V.array) hT.1).trans
    ((tail_array_cast h00 M).trans hM.1)

/-- The retained scale tail has the actual product atlas and the product array.
Source: 04-calculus.tex:245–313,315–354,362–365. -/
theorem retainedScaleTail_exists (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode)
    (Texp : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)))
    (hexp : Texp.KeepsOrders)
    (Tmon : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p (laterShiftExponent F l 1)))
    (hmon : Tmon.KeepsOrders) (control : TailProductControl Texp Tmon) :
    ∃ T : PacketTailCore C D p 0 (fun sign => bandScale C sign p l),
      T.KeepsOrders ∧ T.atlas = (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).atlas ∧
        T.atlas.tree.array = Texp.atlas.tree.array * Tmon.atlas.tree.array := by
  have spec := retainedScaleProduct_spec C D p l hp hl hdep Texp hexp Tmon hmon control
  exact ⟨retainedScaleProduct C D p l hp hl hdep Texp Tmon control, spec.1, rfl, spec.2⟩

end Hilbert16.RetestCompatibility.DerivativePassive
