import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedConstants
/-! # Constant coefficient tails with a fixed formal array -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A constant coefficient with its formal single term retained. -/
def retainedConstCoef (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) : CoefTail C D p π :=
  ⟨_, retainedConstTail C D p π c, retainedConstTail_keeps C D p π c⟩

theorem retainedConstCoef_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) :
    (retainedConstCoef C D p π c).fn = (CoefTail.const C D p π c).fn := rfl

theorem retainedConstCoef_array (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) (sign : Bool) :
    ((retainedConstCoef C D p π c).tail.atlas.tree.array sign).toHahnSeries =
      HahnSeries.single
        (exponentOfCoordinates m (fun j => if h : j.val < p.val then π ⟨j.val, h⟩ else 0))
        (ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const) :=
  retainedConstTail_array C D p π c sign

/-- Equality of coefficient functions is preserved by finite tail sums. -/
theorem coefSum_fn_congr {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {α : Type*} (xs : List α) (f g : α → CoefTail C D p π)
    (h : ∀ a ∈ xs, (f a).fn = (g a).fn) :
    (CoefTail.sum (xs.map f)).fn = (CoefTail.sum (xs.map g)).fn := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have hs := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change (fun sign => liftedAdd ((f a).fn sign)
      ((CoefTail.sum (xs.map f)).fn sign)) =
      (fun sign => liftedAdd ((g a).fn sign) ((CoefTail.sum (xs.map g)).fn sign))
    rw [ha, hs]

/-- The function of a finite coefficient sum, without its tail choices. -/
def coefficientFnSum : List (Bool → LiftedFunction Tag (n + k)) →
    Bool → LiftedFunction Tag (n + k)
  | [] => fun _ => liftedConstant Tag (n + k) 0
  | f :: fs => fun sign => liftedAdd (f sign) (coefficientFnSum fs sign)

theorem coefSum_fn {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (xs : List (CoefTail C D p π)) :
    (CoefTail.sum xs).fn = coefficientFnSum (xs.map CoefTail.fn) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (fun sign => liftedAdd (x.fn sign) ((CoefTail.sum xs).fn sign)) = _
    rw [ih]
    rfl

/-- Membership proofs in a coefficient sum do not affect its function. -/
theorem coefSum_attach_fn {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {α : Type*} (xs : List α)
    (f : {a // a ∈ xs} → CoefTail C D p π)
    (g : α → Bool → LiftedFunction Tag (n + k)) (h : ∀ a, (f a).fn = g a.val) :
    (CoefTail.sum (xs.attach.map f)).fn = coefficientFnSum (xs.map g) := by
  rw [coefSum_fn, List.map_map]
  congr 1
  calc
    xs.attach.map (fun a => (f a).fn) = xs.attach.map (fun a => g a.val) := by
      apply List.map_congr_left
      exact fun a _ => h a
    _ = (xs.attach.map Subtype.val).map g := (List.map_map ..).symm
    _ = xs.map g := by rw [List.attach_map_subtype_val]

end Hilbert16.RetestCompatibility.DerivativePassive
