import Hilbert16.IndependentDerivatives.SourceControls.LeafTailItems
import Hilbert16.OwningSymbols.TailSideAlgebra
/-! # Leaf tails whose side needs read only data before the ceiling

The background tail needs no side weight, the prefix and congruent tails keep the side need of their tail, and the displayed
monomial tail needs the side weight of its displayed plan, which reads the labels, uses, words and transitions of its request.
Source: `04-calculus.tex:141–158,245–261,288–306,314–354`. -/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem backgroundTailCoreOf_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m)
    (π : Space p.val) : (backgroundTailCoreOf C D l p π).SideBeforeCeiling :=
  fun _ _ _ _ => rfl

theorem prefixTailCoreOf_sideBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {root : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π root} (h : T.SideBeforeCeiling) :
    (prefixTailCoreOf T).SideBeforeCeiling := h

theorem backgroundReachableTailCoreOf_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m)
    (π : Space p.val) : (backgroundReachableTailCoreOf C D l p π).SideBeforeCeiling :=
  prefixTailCoreOf_sideBeforeCeiling (backgroundTailCoreOf_sideBeforeCeiling C D l p π)

theorem congrTailCoreOf_sideBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {g g' : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f} (h : T.SideBeforeCeiling) :
    (congrTailCoreOf T hp hg hind hform).SideBeforeCeiling := h

theorem backgroundCoef_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (a : ℝ) : (backgroundCoef C D i hi l a).SideBeforeCeiling :=
  backgroundReachableTailCoreOf_sideBeforeCeiling C D l _ _

theorem backgroundCoefOf_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (a : ℝ) : (backgroundCoefOf C D i hi l a).SideBeforeCeiling :=
  backgroundReachableTailCoreOf_sideBeforeCeiling C D l _ _

theorem backgroundSeries_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) : (backgroundSeries C D i hi l).SideBeforeCeiling := by
  intro a
  dsimp only [backgroundSeries]
  split
  · exact backgroundCoef_sideBeforeCeiling C D i hi l a
  · exact CoefTail.zero_sideBeforeCeiling

/-- The displayed monomial tail has a side need before the ceiling. Source: `04-calculus.tex:245–261,288–306,314–350`. -/
theorem displayedMonomialTailCoreOf_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (hp : 0 < p.val) (gamma : Space m) (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)) :
    (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).SideBeforeCeiling := by
  intro R R' h K
  cases R; cases R'; cases h; dsimp only at *; subst_vars; rfl

end Hilbert16.IndependentDerivatives
