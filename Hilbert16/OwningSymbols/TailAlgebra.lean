import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Pending.TailZero
/-!
# Finite algebra of packet tails

Constants, sums and products of tails are tails; the product of tails under
the prefixes `π` and `π'` lies under `π + π'`. The current scales `Z_{l,p}` of
the dependent nodes `l ≥ p - 1` are tails at band `p`: by the dependent-power
reduction `Z_l = e^{b_l} ∏_{q>l} W_q^{-a_lq}` and the later shifts
`e^{-γ Z_{q,p}} = e^{-γ Z_{q,p+1}} (1 + strict positive increments)`, their
expansions have finite coefficients, with possibly negative later exponents.
Source: 04-calculus.tex:245–313,315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A sign-indexed band function together with a tail at `⟨p, π⟩`. -/
structure CoefTail (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (π : Space p.val) where
  fn : Bool → LiftedFunction Tag (n + k)
  tail : PacketTailCore C D p π fn
  keeps : tail.KeepsOrders

/-- Transport of a tail along an equality of prefixes. -/
def CoefTail.cast {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} (h : π = π') (x : CoefTail C D p π) : CoefTail C D p π' :=
  h ▸ x

theorem CoefTail.cast_fn {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} (h : π = π') (x : CoefTail C D p π) : (x.cast h).fn = x.fn := by
  subst h; rfl

theorem CoefTail.cast_array {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} (h : π = π') (x : CoefTail C D p π) :
    (x.cast h).tail.atlas.tree.array = x.tail.atlas.tree.array := by
  subst h; rfl

/-- The zero coefficient tail. -/
def CoefTail.zero (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (π : Space p.val) : CoefTail C D p π :=
  ⟨_, zeroTailCoreOf C D p π, zeroTailCoreOf_keepsOrders C D p π⟩

theorem CoefTail.zero_array (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (π : Space p.val) : (CoefTail.zero C D p π).tail.atlas.tree.array = 0 :=
  zeroTailCoreOf_array C D p π

/-- A constant coefficient tail. -/
def CoefTail.const (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (π : Space p.val) (c : ℂ) : CoefTail C D p π :=
  ⟨_, constTailCoreOf C D p π c, constTailCoreOf_keepsOrders C D p π c⟩

/-- The sum of coefficient tails. -/
def CoefTail.add {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (x y : CoefTail C D p π) : CoefTail C D p π :=
  ⟨_, IndependentDerivatives.sumTailCoreOf x.tail y.tail,
    IndependentDerivatives.sumTailCoreOf_keepsOrders x.tail y.tail x.keeps y.keeps⟩

theorem CoefTail.add_array {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (x y : CoefTail C D p π) :
    (x.add y).tail.atlas.tree.array = x.tail.atlas.tree.array + y.tail.atlas.tree.array :=
  by
    change (sumAtlas x.tail.atlas y.tail.atlas).tree.array =
      x.tail.atlas.tree.array + y.tail.atlas.tree.array
    rw [(sumAtlas_spec x.tail.atlas y.tail.atlas).1]
    rfl

/-- The product of the given coefficient tails, with the estimates for
the multipliers of the actual Leibniz terms.
Source: 04-calculus.tex:245–268,407–429. -/
def CoefTail.mul {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} (x : CoefTail C D p π) (y : CoefTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : IndependentDerivatives.TailProductControl x.tail y.tail) : CoefTail C D p (π + π') :=
  ⟨_, IndependentDerivatives.productTailCoreOf x.tail y.tail hπ hπ' control,
    (IndependentDerivatives.productTailCoreOf_spec x.tail y.tail hπ hπ' control).2 x.keeps y.keeps⟩

theorem CoefTail.mul_array {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} (x : CoefTail C D p π) (y : CoefTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : IndependentDerivatives.TailProductControl x.tail y.tail) :
    (x.mul y hπ hπ' control).tail.atlas.tree.array = x.tail.atlas.tree.array * y.tail.atlas.tree.array :=
  (IndependentDerivatives.productTailCoreOf_spec x.tail y.tail hπ hπ' control).1

/-- A finite sum of coefficient tails, as a right fold from zero. -/
def CoefTail.sum {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (xs : List (CoefTail C D p π)) : CoefTail C D p π :=
  xs.foldr CoefTail.add (CoefTail.zero C D p π)

theorem CoefTail.sum_array {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (xs : List (CoefTail C D p π)) :
    (CoefTail.sum xs).tail.atlas.tree.array = (xs.map fun x => x.tail.atlas.tree.array).sum := by
  induction xs with
  | nil => exact CoefTail.zero_array C D p π
  | cons x xs ih =>
    simp only [CoefTail.sum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [CoefTail.add_array, ih]

end Hilbert16.OwningSymbols
