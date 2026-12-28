import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeMultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SharedTailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.DerivDemandSpec
import Hilbert16.OwningSymbols.Pending.DerivEvaluation
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Early source factors for independent derivatives of tails

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

/-- The finite minimum uses the actual derivative tail and symbol requests.
It is fixed before any controlled family or differentiated bounds. -/
def derivativeSourceMinimum
    (thetaT : PacketRequest m n k b → ℝ)
    (thetaS : ∀ q : Fin m, p ≤ q → PacketRequest m n k b → ℝ)
    (R : PacketRequest m n k b) : ℝ :=
  (Finset.univ : Finset (Option (Fin m))).inf' Finset.univ_nonempty
    (fun o => match o with
      | none => thetaT (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)
      | some q => if h : p ≤ q then
          thetaS q h (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
        else thetaT (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))

/-- The original sources of the chosen tail and the same later symbols
supply both multiplier estimates, 03-separation.tex:174–205 and
04-calculus.tex:356–402,407–429. -/
theorem derivativeProductControl_of_origins
    {thetaT : PacketRequest m n k b → ℝ}
    {thetaS : ∀ q : Fin m, p ≤ q → PacketRequest m n k b → ℝ}
    (hT : TailFactorTransport T thetaT)
    (hS : ∀ q h, OwningSymbolFactorTransport (σ q h) (thetaS q h)) :
    DerivativeProductControl T slot σ := by
  intro R hR hG W hW ι A E B K hK hside
  have DRS := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  have hsymL : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (q : Fin m) (h : p ≤ q),
      ((σ q h).demand (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
        (DRS.symbol q h R)).Refines (derivLeafDemand T slot σ R hR) :=
    fun R hR q h => ((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
      (derivDemand_refines_leaf T slot σ R hR)
  obtain ⟨TB, hTB⟩ := hT _ (DRS.tail R hR) (DRS.guarded R hG).1 W
    ((derivTailLeafDemand_refines T slot σ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (derivTailLeafDemand_refines T slot σ R hR) hK)
    ((le_max_left _ _).trans hside)
  have hsupplier := fun q (h : p ≤ q) => hS q h _ (DRS.symbol q h R) ((DRS.guarded R hG).2 q) W
    ((hsymL R hR q h).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (hsymL R hR q h) hK)
    ((symSideNeed_le T slot σ R K q h).trans
      ((le_max_right _ _).trans hside))
  let TBs := fun q (h : p ≤ q) => (hsupplier q h).choose
  have hTBs := fun q (h : p ≤ q) => (hsupplier q h).choose_spec
  exact ⟨TB, TBs, fun q h => derivativeMultiplierControl_of_origins _ _ _ _ _ hTB (hTBs q h)⟩

/-- Choose full certified bounds on the original tail and every actual owning
symbol. Their paired derivative label and canonical transition suppliers
produce one full output witness with the early half minimum. -/
theorem derivativeTail_source_controls
    (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (thetaT : PacketRequest m n k b → ℝ)
    (thetaS : ∀ q : Fin m, p ≤ q → PacketRequest m n k b → ℝ)
    (hposT : ∀ R, 0 < thetaT R)
    (hposS : ∀ q h R, 0 < thetaS q h R)
    (hT : TailFactorTransport T thetaT)
    (hS : ∀ q h, OwningSymbolFactorTransport (σ q h) (thetaS q h)) :
    (∀ R, 0 < derivativeSourceMinimum T slot σ thetaT thetaS R / 2) ∧
      SourceTruncatedTailFactorTransport (derivativeTailCoreOf T slot σ hroot
        (derivativeProductControl_of_origins T slot σ hT hS))
        (fun R => derivativeSourceMinimum T slot σ thetaT thetaS R / 2) := by
  have hpos : ∀ R, 0 < derivativeSourceMinimum T slot σ thetaT thetaS R := by
    intro R
    apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    intro o ho
    cases o with
    | none => exact hposT _
    | some q =>
      dsimp only
      split
      · exact hposS q _ _
      · exact hposT _
  refine ⟨fun R => div_pos (hpos R) (by norm_num), ?_⟩
  intro R hR hG W hW ι A E B K hK hside
  have DRS := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  have hsymL : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (q : Fin m) (h : p ≤ q),
      ((σ q h).demand (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
        (DRS.symbol q h R)).Refines (derivLeafDemand T slot σ R hR) :=
    fun R hR q h => ((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
      (derivDemand_refines_leaf T slot σ R hR)
  obtain ⟨TB, hTB⟩ := hT _ (DRS.tail R hR) (DRS.guarded R hG).1 W
    ((derivTailLeafDemand_refines T slot σ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (derivTailLeafDemand_refines T slot σ R hR) hK)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hside))
  have hsupplier := fun q (h : p ≤ q) => hS q h _ (DRS.symbol q h R) ((DRS.guarded R hG).2 q) W
    ((hsymL R hR q h).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (hsymL R hR q h) hK)
    ((symSideNeed_le T slot σ R K q h).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hside)))
  let TBs := fun q (h : p ≤ q) => (hsupplier q h).choose
  have hTBs := fun q (h : p ≤ q) => (hsupplier q h).choose_spec
  have hminT : derivativeSourceMinimum T slot σ thetaT thetaS R ≤
      thetaT (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) :=
    Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin m)))
  have hminS : ∀ q (h : p ≤ q), derivativeSourceMinimum T slot σ thetaT thetaS R ≤
      thetaS q h (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) := by
    intro q h
    have hle := Finset.inf'_le
      (fun o : Option (Fin m) => match o with
        | none => thetaT (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)
        | some q => if h : p ≤ q then
            thetaS q h (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
          else thetaT (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      (Finset.mem_univ (some q))
    simpa only [derivativeSourceMinimum, dif_pos h] using hle
  have paid := fun q (h : p ≤ q) =>
    derivativeMultiplierControl_of_origins (symAtlas T.atlas σ) p π q (tailRequested p π R)
      hTB (hTBs q h)
  let out := derivativeTailBoundsFromInputs T slot σ R hR W hW ι A E B TB TBs paid K hK
    ((le_max_right _ _).trans hside)
  refine ⟨out.val, ?_, out.property⟩
  exact derivativeTailBoundsFromInputs_factor_output T slot σ R hR W hW ι A E B TB TBs paid K hK
    ((le_max_right _ _).trans hside) _
    (hTB.mono (hpos R).le hminT)
    (fun q h => (hTBs q h).mono (hpos R).le (hminS q h))

end

end Hilbert16.IndependentDerivatives
