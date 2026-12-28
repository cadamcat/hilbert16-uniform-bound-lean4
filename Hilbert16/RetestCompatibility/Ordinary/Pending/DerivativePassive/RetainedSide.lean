import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialBandControls
import Hilbert16.IndependentDerivatives.SourceControls.LeafTailSide
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.BandTailSide
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.SymbolBandSide
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedMonomials
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSeriesItems
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
/-! # The retained exponentials and the retained symbol series have side needs before the ceiling

The terminal exponential needs no side weight; an earlier exponential is a band tail whose root estimates need the side weight
of the background approximation, and whose children are the coefficients of the background exponential series. A retained scale
coefficient is the congruent product of a retained exponential and a displayed monomial, and the retained symbol series descends
from the retained scales by the series algebra. So all of them have side needs which read only the data before the ceiling, when
the later symbols at the slot do.
Source: `04-calculus.tex:141–158,245–313,314–402,407–429,458–481`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem expBackgroundLastTailCoreOf_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (expBackgroundLastTailCoreOf C D p hp0 hlast l).SideBeforeCeiling :=
  fun _ _ _ _ => rfl

theorem expBackgroundSeries_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next) (h : next.tail.SideBeforeCeiling) :
    (expBackgroundSeries C D p hp l next control).SideBeforeCeiling := by
  dsimp only [expBackgroundSeries]
  generalize_proofs
  exact TailSeries.mul_sideBeforeCeiling (control := by assumption) (TailSeries.later_sideBeforeCeiling h)
    (TailSeries.exp_sideBeforeCeiling (hx := by assumption) (control := by assumption)
      (TailSeries.posPart_sideBeforeCeiling (backgroundSeries_sideBeforeCeiling C D p hp l)))

/-- The step tail has a side need before the ceiling when the later coefficient does. Source: `04-calculus.tex:141–158,315–354`. -/
theorem retainedExpStep_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (h : next.tail.SideBeforeCeiling) :
    (retainedExpStep C D p hp hp0 l next control hnext).SideBeforeCeiling := by
  have root := (expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext
    (graftBand (expBackgroundBandData C D p hp hp0 l next control))).choose_spec.2.2.2.1
  have series := expBackgroundSeries_sideBeforeCeiling C D p hp l next control h
  exact bandTailCoreOf_sideBeforeCeiling _ _ root (fun a => series a)

theorem retainedExpCoef_last_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail.SideBeforeCeiling := by
  change (retainedExpWithSources C D p hp0 l).val.SideBeforeCeiling
  rw [retainedExpWithSources.eq_def, dif_pos hlast]
  exact expBackgroundLastTailCoreOf_sideBeforeCeiling C D p hp0 hlast l

/-- Every retained exponential coefficient has a side need before the ceiling. Source: `04-calculus.tex:141–158,315–354`. -/
theorem retainedExpCoef_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail.SideBeforeCeiling := by
  by_cases hlast : p.val + 1 = m
  · exact retainedExpCoef_last_sideBeforeCeiling C D p hp0 hlast l
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    have ih := retainedExpCoef_sideBeforeCeiling C D (nextBand p hp) (Nat.succ_pos _) l
    rw [retainedExpCoef_step_tail C D p hp0 hp l]
    exact retainedExpStep_sideBeforeCeiling C D p hp hp0 l _ _ rfl ih
termination_by m - p.val

theorem tailCore_cast_sideBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
    {g : Bool → LiftedFunction Tag (n + k)} (h : π = π') {T : PacketTailCore C D p π g}
    (hT : T.SideBeforeCeiling) : (h ▸ T : PacketTailCore C D p π' g).SideBeforeCeiling := by
  subst h
  exact hT

theorem retainedMonomialCoef_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : 0 < p.val)
    (γ : Space m) (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) :
    (retainedMonomialCoef C D p hp γ hγ).tail.SideBeforeCeiling :=
  displayedMonomialTailCoreOf_sideBeforeCeiling C D p hp γ hγ _ _

theorem retainedScaleMonomial_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) :
    (retainedScaleMonomial C D p l hp hl).tail.SideBeforeCeiling :=
  retainedMonomialCoef_sideBeforeCeiling C D p hp (laterShiftExponent F l 1)
    (fun j hj => laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega)))

theorem retainedScaleProduct_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode)
    (Texp : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)))
    (Tmon : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p (laterShiftExponent F l 1)))
    (control : TailProductControl Texp Tmon)
    (hE : Texp.SideBeforeCeiling) (hM : Tmon.SideBeforeCeiling) :
    (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).SideBeforeCeiling := by
  have hP := tailCore_cast_sideBeforeCeiling (add_zero (0 : Space p.val))
    (productTailCoreOf_sideBeforeCeiling (hπ := fun _ => le_rfl) (hπ' := fun _ => le_rfl) (control := control) hE hM)
  dsimp only [retainedScaleProduct]
  generalize_proofs
  exact congrTailCoreOf_sideBeforeCeiling (hp := by assumption) (hg := by assumption) (hind := by assumption)
    (hform := by assumption) hP

theorem retainedScaleCoef_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleCoef C D p l hp hl hdep).tail.SideBeforeCeiling := by
  change (retainedScaleProduct C D p l hp hl hdep (retainedExpCoef C D p hp l).tail (retainedScaleMonomial C D p l hp hl).tail
      (retainedScaleControl C D p l hp hl)).SideBeforeCeiling
  exact retainedScaleProduct_sideBeforeCeiling C D p l hp hl hdep _ _ (retainedScaleControl C D p l hp hl)
    (retainedExpCoef_sideBeforeCeiling C D p hp l) (retainedScaleMonomial_sideBeforeCeiling C D p l hp hl)

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem retainedScaleSeries_sideBeforeCeiling (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleSeries C D i hi l hl hdep).SideBeforeCeiling := by
  have h := retainedScaleCoef_sideBeforeCeiling C D (nextBand i hi) l (Nat.succ_pos _)
    (by have := Fin.le_iff_val_le_val.mp hl; change i.val + 1 ≤ l.val + 1; omega) hdep
  exact TailSeries.later_sideBeforeCeiling h

theorem retainedScaleInput_sideBeforeCeiling (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleInput C D i hi l hl hdep).val.SideBeforeCeiling :=
  retainedScaleSeries_sideBeforeCeiling C D i hi l hl hdep

variable (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)

/-- The retained symbol series has side needs before the ceiling when the later symbols at the slot do.
Source: `04-calculus.tex:315–354,356–402`. -/
theorem retainedSymbolSeries_sideBeforeCeiling (hσ : ∀ q h, (σ q h slot).toPacketTailCore.SideBeforeCeiling) :
    (retainedSymbolSeries C D i hi slot σ hsource).SideBeforeCeiling :=
  symbolDescent_sideBeforeCeiling C D i hi slot σ hsource _
    (fun l hl hdep => retainedScaleInput_sideBeforeCeiling C D i hi l hl hdep) hσ

end

#print axioms retainedExpCoef_sideBeforeCeiling
#print axioms retainedSymbolSeries_sideBeforeCeiling

end Hilbert16.RetestCompatibility.DerivativePassive
