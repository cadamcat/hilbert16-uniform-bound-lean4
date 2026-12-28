import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.FactorsBeforeCeiling
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSeriesTransport
import Hilbert16.IndependentDerivatives.SourceControls.SumTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailAlgebraItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Source factors of tail series before the angular ceiling

At a fixed exponent the series operations use finitely many coefficient
tails, each at requests fixed up to their numerical controls. Their sums
and products therefore retain positive factors before the angular ceiling.
Source: `04-calculus.tex:245–313,315–354,407–432`. -/

set_option autoImplicit false

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}

theorem TailFactorsBeforeCeiling.cast {x : CoefTail C D p π} {e : π = π'}
    (fixed : TailFactorsBeforeCeiling x.tail) : TailFactorsBeforeCeiling (x.cast e).tail := by
  subst π'
  exact fixed

theorem TailFactorsBeforeCeiling.add {x y : CoefTail C D p π}
    (left : TailFactorsBeforeCeiling x.tail) (right : TailFactorsBeforeCeiling y.tail) :
    TailFactorsBeforeCeiling (x.add y).tail := by
  obtain ⟨f, fPositive, fFixed, fBounds⟩ := left
  obtain ⟨g, gPositive, gFixed, gBounds⟩ := right
  refine ⟨_, fun _ => lt_min (fPositive _) (gPositive _), ?_,
    sumTail_factorTransport x.tail y.tail f g fBounds gBounds⟩
  intro R R' same
  have summands := sameBeforeCeiling_summandRequest x.tail.atlas y.tail.atlas same
  dsimp only
  rw [fFixed _ _ summands, gFixed _ _ summands]

end Hilbert16.IndependentDerivatives

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

namespace TailSeries

/-- Each actual coefficient has a positive source factor fixed before the ceiling. -/
def FactorsBeforeCeiling (x : TailSeries C D i hi) : Prop :=
  ∀ a, TailFactorsBeforeCeiling (x.coef a).tail

theorem zero_factorsBeforeCeiling : (zero C D i hi).FactorsBeforeCeiling :=
  fun _ => TailFactorsBeforeCeiling.zero C D _ _

theorem add_factorsBeforeCeiling {x y : TailSeries C D i hi}
    (hx : x.FactorsBeforeCeiling) (hy : y.FactorsBeforeCeiling) : (x.add y).FactorsBeforeCeiling :=
  fun a => (hx a).add (hy a)

theorem listSum_factorsBeforeCeiling (xs : List (TailSeries C D i hi))
    (fixed : ∀ x ∈ xs, x.FactorsBeforeCeiling) : (listSum C D i hi xs).FactorsBeforeCeiling := by
  induction xs with
  | nil => exact zero_factorsBeforeCeiling
  | cons x xs ih =>
    exact add_factorsBeforeCeiling (fixed x List.mem_cons_self)
      (ih fun y hy => fixed y (List.mem_cons_of_mem _ hy))

theorem later_factorsBeforeCeiling {y : CoefTail C D ⟨i.val + 1, hi⟩ 0}
    (hy : TailFactorsBeforeCeiling y.tail) : (later y).FactorsBeforeCeiling := by
  intro a
  dsimp only [later]
  by_cases ha : a = 0
  · rw [dif_pos ha]
    exact hy.cast
  · rw [dif_neg ha]
    exact TailFactorsBeforeCeiling.zero C D _ _

theorem constant_factorsBeforeCeiling (c : ℂ) : (constant C D i hi c).FactorsBeforeCeiling :=
  later_factorsBeforeCeiling (TailFactorsBeforeCeiling.const C D _ _ c)

theorem scale_factorsBeforeCeiling (c : ℂ) {x : TailSeries C D i hi}
    (hx : x.FactorsBeforeCeiling) : (scale c x).FactorsBeforeCeiling := by
  intro a
  dsimp only [scale]
  by_cases ha : a ∈ x.support
  · rw [dif_pos ha]
    exact (TailFactorsBeforeCeiling.mul _ _ _ _ _
      (TailFactorsBeforeCeiling.const C D _ _ c) (hx a)).cast
  · rw [dif_neg ha]
    exact TailFactorsBeforeCeiling.zero C D _ _

theorem posPart_factorsBeforeCeiling {x : TailSeries C D i hi}
    (hx : x.FactorsBeforeCeiling) : x.posPart.FactorsBeforeCeiling := by
  intro a
  dsimp only [posPart]
  by_cases ha : a = 0
  · rw [if_pos ha]
    exact TailFactorsBeforeCeiling.zero C D _ _
  · rw [if_neg ha]
    exact hx a

theorem euler_factorsBeforeCeiling {x : TailSeries C D i hi}
    (hx : x.FactorsBeforeCeiling) : x.euler.FactorsBeforeCeiling := by
  intro a
  dsimp only [euler]
  by_cases ha : a ∈ x.support \ {0}
  · rw [dif_pos ha]
    exact (TailFactorsBeforeCeiling.mul _ _ _ _ _
      (TailFactorsBeforeCeiling.const C D _ _ _) (hx a)).cast
  · rw [dif_neg ha]
    exact TailFactorsBeforeCeiling.zero C D _ _

theorem mul_factorsBeforeCeiling {x y : TailSeries C D i hi} {control : x.ProductControl y}
    (hx : x.FactorsBeforeCeiling) (hy : y.FactorsBeforeCeiling) : (x.mul y control).FactorsBeforeCeiling := by
  intro a
  apply TailFactorsBeforeCeiling.sum
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact (TailFactorsBeforeCeiling.mul _ _ _ _ _ (hx _) (hy _)).cast

theorem pow_factorsBeforeCeiling {x : TailSeries C D i hi} (hx : x.FactorsBeforeCeiling) :
    ∀ (degree : ℕ) (control : x.PowerControl degree), (x.pow degree control).FactorsBeforeCeiling := by
  intro degree
  induction degree with
  | zero => exact fun _ => constant_factorsBeforeCeiling 1
  | succ degree ih =>
    exact fun control => mul_factorsBeforeCeiling (control := control.2 control.1) (ih control.1) hx

theorem locSum_factorsBeforeCeiling {s : ℕ → TailSeries C D i hi} {δ : ℝ} {hδ : 0 < δ}
    {hs : ∀ j, ∀ a ∈ (s j).support, j * δ ≤ a} (fixed : ∀ j, (s j).FactorsBeforeCeiling) :
    (locSum s δ hδ hs).FactorsBeforeCeiling := by
  intro a
  apply TailFactorsBeforeCeiling.sum
  intro z hz
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
  exact fixed j a

theorem geom_factorsBeforeCeiling {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ j, x.PowerControl j}
    (fixed : x.FactorsBeforeCeiling) : (x.geom hx control).FactorsBeforeCeiling :=
  locSum_factorsBeforeCeiling fun j => pow_factorsBeforeCeiling fixed j (control j)

theorem exp_factorsBeforeCeiling {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ j, x.PowerControl j}
    (fixed : x.FactorsBeforeCeiling) : (x.exp hx control).FactorsBeforeCeiling :=
  locSum_factorsBeforeCeiling fun j => scale_factorsBeforeCeiling _ (pow_factorsBeforeCeiling fixed j (control j))

end TailSeries

theorem backgroundSeries_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) : (backgroundSeries C D i hi l).FactorsBeforeCeiling :=
  fun a => TailFactorsBeforeCeiling.of_constant one_pos (backgroundSeries_factorTransport C D i hi l a)

theorem derivativeSeries_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (sources : LaterSlotSources C D i hi slot σ) (l : Fin m)
    (fixed : ∀ q h, TailFactorsBeforeCeiling (σ q h slot).toPacketTailCore) :
    (derivativeSeries C D i hi slot σ sources l).FactorsBeforeCeiling :=
  fun a => derivativeSeriesOf_factorsBeforeCeiling C D i hi slot σ sources l a fixed

#print axioms TailSeries.zero_factorsBeforeCeiling
#print axioms TailSeries.geom_factorsBeforeCeiling
#print axioms TailSeries.exp_factorsBeforeCeiling
#print axioms backgroundSeries_factorsBeforeCeiling
#print axioms derivativeSeries_factorsBeforeCeiling

end Hilbert16.OwningSymbols
