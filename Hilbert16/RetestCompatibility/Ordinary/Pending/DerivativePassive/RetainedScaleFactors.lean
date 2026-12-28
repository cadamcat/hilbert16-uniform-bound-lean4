import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialBandControls
import Hilbert16.IndependentDerivatives.SourceControls.FactorsBeforeCeiling
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.OrdinaryCongruenceTransport
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SeriesFactorsBeforeCeiling
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandFactorsBeforeCeiling
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.Pending.ScaleProduct
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedMonomials
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
/-! # Source factors of the retained scale series

The background exponential has a fixed root factor, both at the last
band and at an earlier band with the retained later coefficient. A scale
combines this exponential with the displayed monomial, and passes its
factor through the scale identity on the same determination.
Source: `04-calculus.tex:141–158,315–402,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.IndependentDerivatives
open Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem expBackgroundSeries_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next) (fixed : TailFactorsBeforeCeiling next.tail) :
    (expBackgroundSeries C D p hp l next control).FactorsBeforeCeiling :=
  TailSeries.mul_factorsBeforeCeiling (control := control) (TailSeries.later_factorsBeforeCeiling fixed)
    (TailSeries.exp_factorsBeforeCeiling (hx := TailSeries.posPart_positive _)
      (control := expBackgroundPowerControl C D p hp l)
      (TailSeries.posPart_factorsBeforeCeiling (backgroundSeries_factorsBeforeCeiling C D p hp l)))

private theorem retainedExpStep_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0) (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (fixed : TailFactorsBeforeCeiling next.tail) :
    TailFactorsBeforeCeiling (retainedExpStep C D p hp hp0 l next control hnext) := by
  let atlas := graftBand (expBackgroundBandData C D p hp hp0 l next control)
  let root := expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext atlas
  exact TailFactorsBeforeCeiling.band atlas root.choose (fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (fun _ _ _ => rfl) root.choose_spec.1.1
    (expBackgroundSeries_factorsBeforeCeiling C D p hp l next control fixed)

/-- The retained background exponential has positive source factors
fixed before the angles, on its actual recursive choice of tails. -/
theorem retainedExpCoef_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) :
    TailFactorsBeforeCeiling (retainedExpCoef C D p hp0 l).tail := by
  by_cases hlast : p.val + 1 = m
  · change TailFactorsBeforeCeiling (retainedExpWithSources C D p hp0 l).val
    rw [retainedExpWithSources.eq_def, dite_eq_left hlast]
    exact TailFactorsBeforeCeiling.of_constant (by norm_num : 0 < (1 / 2 : ℝ))
      (expBackgroundLastTailCoreOf_factorTransport C D p hp0 hlast l)
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    have later := retainedExpCoef_factorsBeforeCeiling C D (nextBand p hp) (Nat.succ_pos _) l
    rw [retainedExpCoef_step_tail C D p hp0 hp l]
    exact retainedExpStep_factorsBeforeCeiling C D p hp hp0 l _ _ rfl later
termination_by m - p.val

private theorem castTail_factorsBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (e : π = π')
    {T : PacketTailCore C D p π g} (fixed : TailFactorsBeforeCeiling T) :
    TailFactorsBeforeCeiling (e ▸ T : PacketTailCore C D p π' g) := by
  subst π'
  exact fixed

/-- The selected scale uses the factors of its exponential and monomial
tails, with the germ congruence preserving the resulting product factor. -/
theorem retainedScaleCoef_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode) :
    TailFactorsBeforeCeiling (retainedScaleCoef C D p l hp hl hdep).tail := by
  let E := retainedExpCoef C D p hp l
  let M := retainedScaleMonomial C D p l hp hl
  let control := retainedScaleControl C D p l hp hl
  have expFixed : TailFactorsBeforeCeiling E.tail := retainedExpCoef_factorsBeforeCeiling C D p hp l
  have monomialFixed : TailFactorsBeforeCeiling M.tail :=
    TailFactorsBeforeCeiling.of_constant (by norm_num : 0 < (1 / 2 : ℝ))
      (retainedMonomialCore_sources C D p hp (laterShiftExponent F l 1)
        (fun j hj => laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega))))
  have productFixed := TailFactorsBeforeCeiling.mul E M (fun _ => le_rfl) (fun _ => le_rfl) control
    expFixed monomialFixed
  obtain ⟨factor, positive, fixed, bounds⟩ :=
    castTail_factorsBeforeCeiling (add_zero (0 : Space p.val)) productFixed
  exact ⟨factor, positive, fixed, congrTail_factorTransport _ hp
    (fun sign => (scaleProduct_spec C sign p l hdep hl).1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.2) factor bounds⟩

theorem retainedScaleSeries_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleSeries C D i hi l hl hdep).FactorsBeforeCeiling :=
  TailSeries.later_factorsBeforeCeiling (retainedScaleCoef_factorsBeforeCeiling C D (nextBand i hi) l
    (Nat.succ_pos _) (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl)) hdep)

theorem retainedSymbolSeries_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (sources : LaterSlotSources C D i hi slot σ)
    (fixed : ∀ q h, TailFactorsBeforeCeiling (σ q h slot).toPacketTailCore) :
    (retainedSymbolSeries C D i hi slot σ sources).FactorsBeforeCeiling :=
  symbolDescent_factorsBeforeCeiling C D i hi slot σ sources (retainedScaleInput C D i hi)
    (retainedScaleSeries_factorsBeforeCeiling C D i hi) fixed

#print axioms retainedExpCoef_factorsBeforeCeiling
#print axioms retainedScaleCoef_factorsBeforeCeiling
#print axioms retainedSymbolSeries_factorsBeforeCeiling

end Hilbert16.RetestCompatibility.DerivativePassive
