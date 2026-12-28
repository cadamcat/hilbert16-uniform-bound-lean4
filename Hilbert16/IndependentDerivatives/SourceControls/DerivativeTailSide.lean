import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailItems
import Hilbert16.IndependentDerivatives.SourceControls.LeafTailSide
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Derivative tails whose side needs read only data before the ceiling

The side need of a derivative tail is the largest of the side need of its tail at the tail request, the sum of the side needs of
the symbols at their requests, and the transition need fixed by the growth shape. These requests agree before the ceiling for
requests which agree before the ceiling, so the derivative tail has a side need before the ceiling when its tail and its symbols do.
Source: `04-calculus.tex:245–313,356–402,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The side need of an owning symbol reads only the data of its request fixed before the ceiling. -/
def _root_.Hilbert16.Blueprint.OwningDerivativeSymbol.SideBeforeCeiling {C : PacketCore Tag F n b} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (s : OwningDerivativeSymbol C i slot) : Prop :=
  NeedBeforeCeiling s.sideNeed

theorem SymbolTail.toSymbol_sideBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} {T : SymbolTail C D i slot} (h : T.toPacketTailCore.SideBeforeCeiling) :
    T.toSymbol.SideBeforeCeiling := h

section TailS

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

theorem derivativeTailCoreOf_sideBeforeCeiling
    (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) (hT : T.SideBeforeCeiling) (hσ : ∀ q h, (σ q h).SideBeforeCeiling) :
    (derivativeTailCoreOf T slot σ hroot control).SideBeforeCeiling := by
  intro R R' e K
  have ht := sameBeforeCeiling_derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot e
  have hs : ∀ q, symSideNeed T slot σ R K q = symSideNeed T slot σ R' K q := by
    intro q
    unfold symSideNeed
    by_cases h : p ≤ q
    · simp only [dif_pos h]
      exact hσ q h _ _ (sameBeforeCeiling_derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q e) K
    · simp only [dif_neg h]
  change max (max (T.sideNeed (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K)
      (∑ q : Fin m, |symSideNeed T slot σ R K q|)) (derivativeTailNeed T slot σ R K) =
    max (max (T.sideNeed (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R') K)
      (∑ q : Fin m, |symSideNeed T slot σ R' K q|)) (derivativeTailNeed T slot σ R' K)
  rw [hT _ _ ht K, derivativeTailNeed_beforeCeiling T slot σ R R' e K]
  simp only [hs]

end TailS

section BandS

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)

theorem derivativeCoefOf_sideBeforeCeiling (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.SideBeforeCeiling) :
    (derivativeCoefOf C D i hi slot σ hsource l a).SideBeforeCeiling :=
  derivativeTailCoreOf_sideBeforeCeiling _ slot _ (backgroundCoefOf_spec C D i hi l a).2.1
    (derivativeCoefControl C D i hi slot σ l a hsource) (backgroundCoefOf_sideBeforeCeiling C D i hi l a)
    (fun q h => SymbolTail.toSymbol_sideBeforeCeiling (hσ q h))

theorem derivativeSeries_sideBeforeCeiling (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.SideBeforeCeiling) :
    (derivativeSeries C D i hi slot σ hsource l).SideBeforeCeiling := by
  intro a
  dsimp only [derivativeSeries]
  split
  · exact derivativeCoefOf_sideBeforeCeiling C D i hi slot σ hsource l a hσ
  · exact CoefTail.zero_sideBeforeCeiling

end BandS

#print axioms derivativeSeries_sideBeforeCeiling

end Hilbert16.IndependentDerivatives
