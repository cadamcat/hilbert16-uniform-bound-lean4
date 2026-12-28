import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.Pending.TailZero
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailAlgebraItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # Coefficient tails and tail series whose side needs read only data before the ceiling

The zero and constant tails need no side weight, the sum and product tails need the side weights of their summands or factors at
the summand or factor requests and the transition need fixed by their shapes, and every tail series builds its coefficients from
these by casts, sums and products. So all of them have side needs which read only the data of a request fixed before the ceiling
of the angles, when their parts do.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:157–158,245–313,315–354,407–429,458–481`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The side need of a tail reads only the data of its request fixed before the ceiling. -/
def PacketTailCore.SideBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {root : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π root) : Prop :=
  NeedBeforeCeiling T.sideNeed

section TailsS

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}

theorem zeroTailCoreOf_sideBeforeCeiling (π : Space p.val) : (zeroTailCoreOf C D p π).SideBeforeCeiling :=
  fun _ _ _ _ => rfl

theorem constTailCoreOf_sideBeforeCeiling (π : Space p.val) (c : ℂ) : (constTailCoreOf C D p π c).SideBeforeCeiling :=
  fun _ _ _ _ => rfl

theorem sumTailCoreOf_sideBeforeCeiling {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π g'} (h₁ : T₁.SideBeforeCeiling)
    (h₂ : T₂.SideBeforeCeiling) : (sumTailCoreOf T₁ T₂).SideBeforeCeiling := by
  intro R R' e K
  have hs := sameBeforeCeiling_summandRequest T₁.atlas T₂.atlas e
  change max (max (T₁.sideNeed (summandRequest T₁.atlas T₂.atlas R) K) (T₂.sideNeed (summandRequest T₁.atlas T₂.atlas R) K))
      (sumTailNeed T₁ T₂ R K) =
    max (max (T₁.sideNeed (summandRequest T₁.atlas T₂.atlas R') K) (T₂.sideNeed (summandRequest T₁.atlas T₂.atlas R') K))
      (sumTailNeed T₁ T₂ R' K)
  rw [h₁ _ _ hs K, h₂ _ _ hs K, sumTailNeed_beforeCeiling T₁ T₂ R R' e K]

theorem productTailCoreOf_sideBeforeCeiling {π π' : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π' g'} {hπ : ∀ l, 0 ≤ π l} {hπ' : ∀ l, 0 ≤ π' l}
    {control : TailProductControl T₁ T₂} (h₁ : T₁.SideBeforeCeiling) (h₂ : T₂.SideBeforeCeiling) :
    (productTailCoreOf T₁ T₂ hπ hπ' control).SideBeforeCeiling := by
  intro R R' e K
  have h₁' : NeedBeforeCeiling (normalTailCoreOf T₁).sideNeed := h₁
  have h₂' : NeedBeforeCeiling (normalTailCoreOf T₂).sideNeed := h₂
  have hl := sameBeforeCeiling_factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas true e
  have hr := sameBeforeCeiling_factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas false e
  change max (max ((normalTailCoreOf T₁).sideNeed
        (factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas true R) K)
      ((normalTailCoreOf T₂).sideNeed (factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas false R) K))
      (normalProductTailNeed (normalTailCoreOf T₁) (normalTailCoreOf T₂) (normalTailCoreOf_spec T₁).2.1
        (normalTailCoreOf_spec T₂).2.1 hπ hπ' R K) =
    max (max ((normalTailCoreOf T₁).sideNeed
        (factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas true R') K)
      ((normalTailCoreOf T₂).sideNeed (factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas false R') K))
      (normalProductTailNeed (normalTailCoreOf T₁) (normalTailCoreOf T₂) (normalTailCoreOf_spec T₁).2.1
        (normalTailCoreOf_spec T₂).2.1 hπ hπ' R' K)
  rw [h₁' _ _ hl K, h₂' _ _ hr K, normalProductTailNeed_beforeCeiling _ _ _ _ hπ hπ' R R' e K]

/-- A coefficient tail whose side need reads only the data before the ceiling. -/
def CoefTail.SideBeforeCeiling {π : Space p.val} (x : CoefTail C D p π) : Prop := x.tail.SideBeforeCeiling

theorem CoefTail.zero_sideBeforeCeiling {π : Space p.val} : (CoefTail.zero C D p π).SideBeforeCeiling := zeroTailCoreOf_sideBeforeCeiling π

theorem CoefTail.const_sideBeforeCeiling {π : Space p.val} {c : ℂ} : (CoefTail.const C D p π c).SideBeforeCeiling :=
  constTailCoreOf_sideBeforeCeiling π c

theorem CoefTail.cast_sideBeforeCeiling {π π' : Space p.val} {h : π = π'} {x : CoefTail C D p π} (hx : x.SideBeforeCeiling) :
    (CoefTail.cast h x).SideBeforeCeiling := by
  subst h
  exact hx

theorem CoefTail.add_sideBeforeCeiling {π : Space p.val} {x y : CoefTail C D p π} (hx : x.SideBeforeCeiling) (hy : y.SideBeforeCeiling) :
    (x.add y).SideBeforeCeiling := sumTailCoreOf_sideBeforeCeiling hx hy

theorem CoefTail.mul_sideBeforeCeiling {π π' : Space p.val} {x : CoefTail C D p π} {y : CoefTail C D p π'} {hπ : ∀ l, 0 ≤ π l}
    {hπ' : ∀ l, 0 ≤ π' l} {control : TailProductControl x.tail y.tail} (hx : x.SideBeforeCeiling) (hy : y.SideBeforeCeiling) :
    (x.mul y hπ hπ' control).SideBeforeCeiling :=
  productTailCoreOf_sideBeforeCeiling (hπ := hπ) (hπ' := hπ') (control := control) hx hy

theorem CoefTail.sum_sideBeforeCeiling {π : Space p.val} (xs : List (CoefTail C D p π)) (h : ∀ x ∈ xs, x.SideBeforeCeiling) :
    (CoefTail.sum xs).SideBeforeCeiling := by
  induction xs with
  | nil => exact CoefTail.zero_sideBeforeCeiling
  | cons x xs ih => exact CoefTail.add_sideBeforeCeiling (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

end TailsS

section SeriesS

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- A tail series whose coefficient tails have side needs before the ceiling. -/
def TailSeries.SideBeforeCeiling (x : TailSeries C D i hi) : Prop := ∀ a, (x.coef a).SideBeforeCeiling

namespace TailSeries

theorem zero_sideBeforeCeiling : (zero C D i hi).SideBeforeCeiling := fun _ => CoefTail.zero_sideBeforeCeiling

theorem add_sideBeforeCeiling {x y : TailSeries C D i hi} (hx : x.SideBeforeCeiling) (hy : y.SideBeforeCeiling) : (x.add y).SideBeforeCeiling :=
  fun a => CoefTail.add_sideBeforeCeiling (hx a) (hy a)

theorem listSum_sideBeforeCeiling (xs : List (TailSeries C D i hi)) (h : ∀ x ∈ xs, x.SideBeforeCeiling) :
    (listSum C D i hi xs).SideBeforeCeiling := by
  induction xs with
  | nil => exact zero_sideBeforeCeiling
  | cons x xs ih => exact add_sideBeforeCeiling (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem later_sideBeforeCeiling {y : CoefTail C D ⟨i.val + 1, hi⟩ 0} (hy : y.SideBeforeCeiling) : (later y).SideBeforeCeiling := by
  intro a
  dsimp only [later]
  split
  · exact CoefTail.cast_sideBeforeCeiling hy
  · exact CoefTail.zero_sideBeforeCeiling

theorem constant_sideBeforeCeiling (c : ℂ) : (constant C D i hi c).SideBeforeCeiling := later_sideBeforeCeiling CoefTail.const_sideBeforeCeiling

theorem scale_sideBeforeCeiling (c : ℂ) {x : TailSeries C D i hi} (hx : x.SideBeforeCeiling) : (scale c x).SideBeforeCeiling := by
  intro a
  dsimp only [scale]
  split
  · exact CoefTail.cast_sideBeforeCeiling (CoefTail.mul_sideBeforeCeiling CoefTail.const_sideBeforeCeiling (hx a))
  · exact CoefTail.zero_sideBeforeCeiling

theorem posPart_sideBeforeCeiling {x : TailSeries C D i hi} (hx : x.SideBeforeCeiling) : x.posPart.SideBeforeCeiling := by
  intro a
  dsimp only [posPart]
  split
  · exact CoefTail.zero_sideBeforeCeiling
  · exact hx a

theorem euler_sideBeforeCeiling {x : TailSeries C D i hi} (hx : x.SideBeforeCeiling) : x.euler.SideBeforeCeiling := by
  intro a
  dsimp only [euler]
  split
  · exact CoefTail.cast_sideBeforeCeiling (CoefTail.mul_sideBeforeCeiling CoefTail.const_sideBeforeCeiling (hx a))
  · exact CoefTail.zero_sideBeforeCeiling

theorem mul_sideBeforeCeiling {x y : TailSeries C D i hi} {control : x.ProductControl y} (hx : x.SideBeforeCeiling)
    (hy : y.SideBeforeCeiling) : (x.mul y control).SideBeforeCeiling := by
  intro a
  apply CoefTail.sum_sideBeforeCeiling
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact CoefTail.cast_sideBeforeCeiling (CoefTail.mul_sideBeforeCeiling (hx _) (hy _))

theorem pow_sideBeforeCeiling {x : TailSeries C D i hi} (hx : x.SideBeforeCeiling) :
    ∀ (n : ℕ) (control : x.PowerControl n), (x.pow n control).SideBeforeCeiling := by
  intro n
  induction n with
  | zero => exact fun _ => constant_sideBeforeCeiling 1
  | succ n ih => exact fun control => mul_sideBeforeCeiling (control := control.2 control.1) (ih control.1) hx

theorem locSum_sideBeforeCeiling {s : ℕ → TailSeries C D i hi} {δ : ℝ} {hδ : 0 < δ}
    {hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a} (h : ∀ n, (s n).SideBeforeCeiling) : (locSum s δ hδ hs).SideBeforeCeiling := by
  intro a
  apply CoefTail.sum_sideBeforeCeiling
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact h q a

theorem geom_sideBeforeCeiling {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.SideBeforeCeiling) : (x.geom hx control).SideBeforeCeiling :=
  locSum_sideBeforeCeiling fun n => pow_sideBeforeCeiling h n (control n)

theorem exp_sideBeforeCeiling {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.SideBeforeCeiling) : (x.exp hx control).SideBeforeCeiling :=
  locSum_sideBeforeCeiling fun n => scale_sideBeforeCeiling _ (pow_sideBeforeCeiling h n (control n))

end TailSeries

end SeriesS

#print axioms productTailCoreOf_sideBeforeCeiling
#print axioms TailSeries.exp_sideBeforeCeiling

end Hilbert16.OwningSymbols
