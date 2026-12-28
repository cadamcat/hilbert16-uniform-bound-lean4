import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
/-!
# The value of a Taylor raw as a series value

The actual value of a list of Taylor terms at one point, in a Taylor room, is
the value of the series of those terms at exponent zero, for the valuation by
the room's factor, background and scale values at that point. This is the
bridge from the actual Taylor raws to the formal band expansion.
Source: 04-calculus.tex:315–354.
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The valuation of a Taylor room at one point: its factor values (zero off
the listed factors), the current backgrounds and the current scales. -/
def TaylorRoom.valuation {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)
    (x : ComplexSpace (n + k)) : TermValuation m band.val where
  factor f := if h : f ∈ termFactors terms then R.factorValue x ⟨f, h⟩ else 0
  background l := (C.background sign band l).value (R.room.background l) x
  scale l := Complex.exp ((C.logarithm sign band l).value (R.room.logarithm l) x)

/-- Leaf: the value of a Taylor room is the value of its terms as a series at
exponent zero. -/
theorem TaylorRoom.value_eq_seriesValue {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (R : TaylorRoom C sign band terms) (x : ComplexSpace (n + k)) :
    R.value x = TaylorSeries.value (R.valuation x) 0 (terms.map fun τ => (0, τ)) := by
  let v : TermValuation m band.val := R.valuation x
  have hterm : ∀ (τ : TaylorTerm m band.val) (hτ : τ ∈ terms),
      R.termValue x τ hτ = TaylorSeries.weight (0 : ℂ) 0 * τ.value v := by
    intro τ hτ
    have hw : TaylorSeries.weight (0 : ℂ) 0 = 1 := by simp [TaylorSeries.weight]
    have hprod : (τ.factors.attach.map
          (fun f => R.factorValue x ⟨f.1, mem_termFactors hτ f.2⟩)).prod =
        (τ.factors.map v.factor).prod := by
      rw [← List.attach_map_val (l := τ.factors) (f := v.factor)]
      congr 1
      exact List.map_congr_left fun f _ => by
        show R.factorValue x ⟨f.1, _⟩ =
          (if h : (f.1 : Fin m × Space band.val) ∈ termFactors terms then
            R.factorValue x ⟨f.1, h⟩ else 0)
        rw [dite_eq_left (mem_termFactors hτ f.2)]
    rw [hw, one_mul]
    unfold TaylorRoom.termValue TaylorTerm.value
    rw [hprod]
    rfl
  have hseries : TaylorSeries.value v 0 (terms.map fun τ => (0, τ)) =
      (terms.attach.map (fun τ => TaylorSeries.weight (0 : ℂ) 0 * τ.1.value v)).sum := by
    unfold TaylorSeries.value
    simp only [List.map_map, Function.comp_def]
    rw [← List.attach_map_val (l := terms)
      (f := fun τ => TaylorSeries.weight (0 : ℂ) 0 * τ.value v)]
  rw [hseries]
  unfold TaylorRoom.value
  refine congrArg List.sum (List.map_congr_left ?_)
  intro τ _
  exact hterm τ.1 τ.2

end Hilbert16.ExponentialMonomial
