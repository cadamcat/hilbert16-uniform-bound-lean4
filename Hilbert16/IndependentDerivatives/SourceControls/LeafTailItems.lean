import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundReachable
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTail
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.IndependentDerivatives.SourceControls.PrefixTail
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailAlgebraItems
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Leaf tails whose demands read only items

The background tail cuts the room of its request at the coefficient domains of the background atlas, the displayed monomial
tail prepares its request by the displayed source request, and the prefix and congruent tails keep the demand of their tail. All
of them read only the items of their requests, and only the data fixed before the ceiling.
Source: `03-separation.tex:91–112`; `04-calculus.tex:141–158,245–261,314–354`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The background tail reads only the items of its request. Source: `04-calculus.tex:141–158`. -/
theorem backgroundTailCoreOf_readsItems (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m) (π : Space p.val) :
    (backgroundTailCoreOf C D l p π).ReadsItems := by
  intro R R' _ _ h
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem prefixTailCoreOf_readsItems {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {root : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π root} (h : T.ReadsItems) :
    (prefixTailCoreOf T).ReadsItems := h

theorem backgroundReachableTailCoreOf_readsItems (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m)
    (π : Space p.val) : (backgroundReachableTailCoreOf C D l p π).ReadsItems :=
  prefixTailCoreOf_readsItems (backgroundTailCoreOf_readsItems C D l p π)

theorem congrTailCoreOf_readsItems {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {g g' : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f} (h : T.ReadsItems) :
    (congrTailCoreOf T hp hg hind hform).ReadsItems := h

theorem backgroundCoef_readsItems (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (a : ℝ) : (backgroundCoef C D i hi l a).ReadsItems :=
  backgroundReachableTailCoreOf_readsItems C D l _ _

theorem backgroundCoefOf_readsItems (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (a : ℝ) : (backgroundCoefOf C D i hi l a).ReadsItems :=
  backgroundReachableTailCoreOf_readsItems C D l _ _

theorem backgroundSeries_readsItems (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) : (backgroundSeries C D i hi l).ReadsItems := by
  intro a
  dsimp only [backgroundSeries]
  split
  · exact backgroundCoef_readsItems C D i hi l a
  · exact CoefTail.zero_readsItems

/-- The displayed monomial tail reads only the items of its request. Source: `04-calculus.tex:245–261,314–350`. -/
theorem displayedMonomialTailCoreOf_readsItems (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : 0 < p.val)
    (gamma : Space m) (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)) :
    (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).ReadsItems := by
  intro R R' _ _ h
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

/-- The background tail reads only the data of its request fixed before the ceiling. Source: `04-calculus.tex:141–158`. -/
theorem backgroundTailCoreOf_readsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m) (π : Space p.val) :
    (backgroundTailCoreOf C D l p π).ReadsBeforeCeiling := by
  intro R R' _ _ h
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

theorem prefixTailCoreOf_readsBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {root : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π root} (h : T.ReadsBeforeCeiling) :
    (prefixTailCoreOf T).ReadsBeforeCeiling := h

theorem backgroundReachableTailCoreOf_readsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m)
    (π : Space p.val) : (backgroundReachableTailCoreOf C D l p π).ReadsBeforeCeiling :=
  prefixTailCoreOf_readsBeforeCeiling (backgroundTailCoreOf_readsBeforeCeiling C D l p π)

theorem congrTailCoreOf_readsBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {g g' : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f} (h : T.ReadsBeforeCeiling) :
    (congrTailCoreOf T hp hg hind hform).ReadsBeforeCeiling := h

theorem backgroundCoef_readsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (a : ℝ) : (backgroundCoef C D i hi l a).ReadsBeforeCeiling :=
  backgroundReachableTailCoreOf_readsBeforeCeiling C D l _ _

theorem backgroundCoefOf_readsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (a : ℝ) : (backgroundCoefOf C D i hi l a).ReadsBeforeCeiling :=
  backgroundReachableTailCoreOf_readsBeforeCeiling C D l _ _

theorem backgroundSeries_readsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) : (backgroundSeries C D i hi l).ReadsBeforeCeiling := by
  intro a
  dsimp only [backgroundSeries]
  split
  · exact backgroundCoef_readsBeforeCeiling C D i hi l a
  · exact CoefTail.zero_readsBeforeCeiling

/-- The displayed monomial tail reads only the data of its request fixed before the ceiling. Source: `04-calculus.tex:245–261,314–350`. -/
theorem displayedMonomialTailCoreOf_readsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : 0 < p.val)
    (gamma : Space m) (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)) :
    (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).ReadsBeforeCeiling := by
  intro R R' _ _ h
  cases R; cases R'; cases h; dsimp only at *; subst_vars; constructor <;> rfl

/-- The background tail names only the domains of its request. Source: `04-calculus.tex:141–158`. -/
theorem backgroundTailCoreOf_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m) (π : Space p.val) :
    (backgroundTailCoreOf C D l p π).KeepsNamed := by
  intro R _ U hU
  cases R
  exact hU

theorem prefixTailCoreOf_keepsNamed {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {root : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π root} (h : T.KeepsNamed) :
    (prefixTailCoreOf T).KeepsNamed := h

theorem backgroundReachableTailCoreOf_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m)
    (π : Space p.val) : (backgroundReachableTailCoreOf C D l p π).KeepsNamed :=
  prefixTailCoreOf_keepsNamed (backgroundTailCoreOf_keepsNamed C D l p π)

theorem congrTailCoreOf_keepsNamed {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {g g' : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f} (h : T.KeepsNamed) :
    (congrTailCoreOf T hp hg hind hform).KeepsNamed := h

theorem backgroundCoef_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (a : ℝ) : (backgroundCoef C D i hi l a).KeepsNamed :=
  backgroundReachableTailCoreOf_keepsNamed C D l _ _

theorem backgroundCoefOf_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) (a : ℝ) : (backgroundCoefOf C D i hi l a).KeepsNamed :=
  backgroundReachableTailCoreOf_keepsNamed C D l _ _

theorem backgroundSeries_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (l : Fin m) : (backgroundSeries C D i hi l).KeepsNamed := by
  intro a
  dsimp only [backgroundSeries]
  split
  · exact backgroundCoef_keepsNamed C D i hi l a
  · exact CoefTail.zero_keepsNamed

/-- The displayed monomial tail names only the domains of its request. Source: `04-calculus.tex:245–261,314–350`. -/
theorem displayedMonomialTailCoreOf_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : 0 < p.val)
    (gamma : Space m) (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)) :
    (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).KeepsNamed := by
  intro R _ U hU
  cases R
  exact hU

#print axioms backgroundSeries_readsItems
#print axioms displayedMonomialTailCoreOf_readsBeforeCeiling
#print axioms backgroundSeries_keepsNamed
#print axioms displayedMonomialTailCoreOf_keepsNamed

end Hilbert16.IndependentDerivatives
