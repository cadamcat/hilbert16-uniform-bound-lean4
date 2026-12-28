import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReserve
import Hilbert16.CleanRoom.Calculus.AngularEarlierExponentialReserve
import Hilbert16.CleanRoom.Calculus.AngularExpBackgroundReserve
import Hilbert16.CleanRoom.Calculus.AngularMonomialReserve
import Hilbert16.CleanRoom.Calculus.AngularProductReserveTransport
import Hilbert16.CleanRoom.Calculus.AngularSeriesReserve
import Hilbert16.CleanRoom.Calculus.AngularSeriesReserveOperators
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialBandControls
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSeriesTransport
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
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
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
/-! # The source reserve of the original later scales

The background exponential descends through the same earlier band grafts.
The later scale is the product of that exponential with the selected
monomial, followed by its original change of root formula.
Source: 04-calculus.tex:315–354,356–402,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem backgroundSeries_hasReserve (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) :
    TailSeriesHasReserve (backgroundSeries C D i hi l) :=
  fun a => ⟨_, tailReserveTransport_of_unit (backgroundSeries_factorTransport C D i hi l a)⟩

/-- At each step, the original finite convolution and power series keep
the reserve on their own literal coefficients. -/
theorem retainedExpStep_hasReserve (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : p.val + 1 < m) (hp0 : 0 < p.val) (l : Fin m)
    (next : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l next)
    (hnext : next.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (previous : CoefTailHasReserve next) :
    ∃ depth, TailReserveTransport (retainedExpStep C D p hp hp0 l next control hnext) depth := by
  let BA := graftBand (expBackgroundBandData C D p hp hp0 l next control)
  let root := expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext BA
  have coeff : TailSeriesHasReserve (expBackgroundSeries C D p hp l next control) :=
    tailSeriesMul_hasReserve _ _ control (tailSeriesLater_hasReserve next previous)
      (tailSeriesExp_hasReserve _ (tailSeriesPosPart_hasReserve _ (backgroundSeries_hasReserve C D p hp l))
        _ (expBackgroundPowerControl C D p hp l))
  choose depth hdepth using coeff
  exact ⟨_, bandTail_reserveTransport BA root.choose (fun _ => 1) depth
    (expBackgroundRoot_reserveTransport C D p hp hp0 l next control BA root.choose root.choose_spec.2.2.2.2)
    hdepth⟩

/-- The selected exponential retains the original reserve through all
bands of its finite coefficient calculation. -/
theorem retainedExpCoef_hasReserve (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) :
    CoefTailHasReserve (retainedExpCoef C D p hp0 l) := by
  by_cases hlast : p.val + 1 = m
  · change ∃ depth, TailReserveTransport (retainedExpWithSources C D p hp0 l).val depth
    rw [retainedExpWithSources.eq_def, dite_eq_left hlast]
    exact ⟨_, expBackgroundLastTailCoreOf_reserveTransport C D p hp0 hlast l⟩
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    have later := retainedExpCoef_hasReserve C D (nextBand p hp) (Nat.succ_pos _) l
    unfold CoefTailHasReserve
    rw [retainedExpCoef_step_tail C D p hp0 hp l]
    exact retainedExpStep_hasReserve C D p hp hp0 l _ _ rfl later
termination_by m - p.val

private theorem reserve_cast {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (h : π = π') (T : PacketTailCore C D p π g) (depth : PacketRequest m n k b → ℕ)
    (source : TailReserveTransport T depth) :
    TailReserveTransport (h ▸ T : PacketTailCore C D p π' g) depth := by
  subst π'
  exact source

/-- The selected dependent scale uses the sources of its own exponential
and monomial factors on the same formal product. -/
theorem retainedScaleCoef_hasReserve (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode) :
    CoefTailHasReserve (retainedScaleCoef C D p l hp hl hdep) := by
  let E := retainedExpCoef C D p hp l
  let M := retainedScaleMonomial C D p l hp hl
  obtain ⟨depth, exp⟩ := retainedExpCoef_hasReserve C D p hp l
  have mon : TailReserveTransport M.tail (fun _ => 1) :=
    retainedMonomialCore_reserveTransport C D p hp (laterShiftExponent F l 1)
      (fun j hj => laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega)))
  let T := productTailCoreOf E.tail M.tail (fun _ => le_rfl) (fun _ => le_rfl)
    (retainedScaleControl C D p l hp hl)
  let h00 : (0 : Space p.val) + 0 = 0 := add_zero 0
  have product := productTail_reserveTransport E.tail M.tail (fun _ => le_rfl) (fun _ => le_rfl)
    (retainedScaleControl C D p l hp hl) depth (fun _ => 1) exp mon
  let T' := Eq.rec (motive := fun π _ =>
    PacketTailCore C D p π (fun sign => liftedMul (E.fn sign) (M.fn sign))) T h00
  have retained := congrTail_reserveTransport (g' := fun sign => bandScale C sign p l)
    T' hp
    (fun sign => (scaleProduct_spec C sign p l hdep hl).1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.2)
    (reserve_cast h00 T _ product)
  exact ⟨_, retained⟩

theorem retainedScaleSeries_hasReserve (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l)
    (hdep : l ∉ Set.range F.freeNode) :
    TailSeriesHasReserve (retainedScaleSeries C D i hi l hl hdep) :=
  tailSeriesLater_hasReserve _ (retainedScaleCoef_hasReserve C D (nextBand i hi) l
    (Nat.succ_pos _) (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl)) hdep)

#print axioms retainedExpStep_hasReserve
#print axioms retainedExpCoef_hasReserve
#print axioms retainedScaleCoef_hasReserve
#print axioms retainedScaleSeries_hasReserve

end Hilbert16.CleanRoom
