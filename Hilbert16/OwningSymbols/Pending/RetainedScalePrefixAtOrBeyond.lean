import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ArithmeticPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RetainedExponentialPrefixes
import Hilbert16.OwningSymbols.Pending.SeriesPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.SymbolSeriesPrefixAtOrBeyond
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
/-! # Common zero prefixes of the retained scale product and symbol series

Source: 04-calculus.tex:141–158,245–268,280–304,315–390.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem tailCore_cast_preservesRequestPrefixAtOrBeyond
    {C : PacketCore Tag F n b} {D : PacketData C} {p j : Fin m}
    {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (same : π = π') (T : PacketTailCore C D p π g) {μ : Space j.val}
    (kept : T.PreservesRequestPrefixAtOrBeyond j μ) :
    (same ▸ T : PacketTailCore C D p π' g).PreservesRequestPrefixAtOrBeyond j μ := by
  subst π'
  exact kept

theorem retainedScaleCoef_preservesZeroRequestPrefixAtOrBeyond (C : PacketCore Tag F n b)
    (D : PacketData C) {j p : Fin m} (earlier : j ≤ p) (l : Fin m)
    (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (dep : l ∉ Set.range F.freeNode)
    (monomial : (retainedScaleMonomial C D p l hp hl).tail.PreservesRequestPrefixAtOrBeyond j 0) :
    (retainedScaleCoef C D p l hp hl dep).tail.PreservesRequestPrefixAtOrBeyond j 0 := by
  let exponential := (retainedExpCoef C D p hp l).tail
  let monomialTail := (retainedScaleMonomial C D p l hp hl).tail
  let control := retainedScaleControl C D p l hp hl
  let product := productTailCoreOf exponential monomialTail (fun _ => le_rfl) (fun _ => le_rfl) control
  have kept : product.PreservesRequestPrefixAtOrBeyond j 0 :=
    productTailCoreOf_preservesZeroRequestPrefixAtOrBeyond exponential monomialTail
      (fun _ => le_rfl) (fun _ => le_rfl) control earlier (fun _ => rfl) (fun _ => rfl)
      (retainedExpCoef_preservesZeroRequestPrefix C D hp earlier l).atOrBeyond monomial
  exact tailCore_cast_preservesRequestPrefixAtOrBeyond (add_zero (0 : Space p.val)) product kept

theorem retainedScaleSeries_preservesZeroRequestPrefixAtOrBeyond (C : PacketCore Tag F n b)
    (D : PacketData C) {i j : Fin m} (hi : i.val + 1 < m) (earlier : j ≤ i)
    (l : Fin m) (hl : i ≤ l) (dep : l ∉ Set.range F.freeNode)
    (monomial : (retainedScaleMonomial C D (nextBand i hi) l (Nat.succ_pos _)
      (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl))).tail.PreservesRequestPrefixAtOrBeyond j 0) :
    (retainedScaleSeries C D i hi l hl dep).PreservesZeroRequestPrefixAtOrBeyond j := by
  have next : j ≤ nextBand i hi := Fin.le_iff_val_le_val.mpr
    ((Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ i.val))
  exact TailSeries.later_preservesZeroRequestPrefixAtOrBeyond earlier
    (retainedScaleCoef_preservesZeroRequestPrefixAtOrBeyond C D next l _ _ dep monomial)

theorem retainedSymbolSeries_preservesZeroRequestPrefixAtOrBeyond (C : PacketCore Tag F n b)
    (D : PacketData C) {i j : Fin m} (hi : i.val + 1 < m) (earlier : j ≤ i)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)
    (monomial : ∀ l (hl : i ≤ l), (retainedScaleMonomial C D (nextBand i hi) l (Nat.succ_pos _)
      (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl))).tail.PreservesRequestPrefixAtOrBeyond j 0)
    (derivative : ∀ l, (derivativeSeries C D i hi slot σ hsource l).PreservesZeroRequestPrefixAtOrBeyond j) :
    (retainedSymbolSeries C D i hi slot σ hsource).PreservesZeroRequestPrefixAtOrBeyond j :=
  symbolDescent_preservesZeroRequestPrefixAtOrBeyond C D earlier slot σ hsource _
    (fun l hl dep => retainedScaleSeries_preservesZeroRequestPrefixAtOrBeyond C D hi earlier l hl dep (monomial l hl))
    derivative

#print axioms retainedScaleCoef_preservesZeroRequestPrefixAtOrBeyond
#print axioms retainedSymbolSeries_preservesZeroRequestPrefixAtOrBeyond

end Hilbert16.RetestCompatibility.DerivativePassive
