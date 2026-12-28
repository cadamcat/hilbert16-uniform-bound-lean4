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
import Hilbert16.OwningSymbols.Pending.ArithmeticHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.SeriesHeldWithZeros
import Hilbert16.OwningSymbols.Pending.SymbolSeriesHeldWithZeros
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
/-! # Held requests of the retained scale product and symbol series

Source: 04-calculus.tex:245–268,280–304,315–390.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem castTail_heldWithZeros {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (same : π = π') (T : PacketTailCore C D p π g) (kept : T.HeldWithZeros) :
    (same ▸ T : PacketTailCore C D p π' g).HeldWithZeros := by
  subst π'
  exact kept

theorem retainedScaleCoef_heldWithZeros (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (positive : 0 < p.val) (depth : p.val ≤ l.val + 1)
    (dependent : l ∉ Set.range F.freeNode)
    (exponential : (retainedExpCoef C D p positive l).HeldWithZeros)
    (monomial : (retainedScaleMonomial C D p l positive depth).HeldWithZeros) :
    (retainedScaleCoef C D p l positive depth dependent).HeldWithZeros := by
  let e := (retainedExpCoef C D p positive l).tail
  let mon := (retainedScaleMonomial C D p l positive depth).tail
  let control := retainedScaleControl C D p l positive depth
  let product := productTailCoreOf e mon (fun _ => le_rfl) (fun _ => le_rfl) control
  have kept : product.HeldWithZeros :=
    productTailCoreOf_heldWithZeros e mon (fun _ => le_rfl) (fun _ => le_rfl) control exponential monomial
  have cast := castTail_heldWithZeros (add_zero (0 : Space p.val)) product kept
  exact ⟨cast.covered, cast.entries, cast.earlierLabels, cast.terminal, cast.earlierUses⟩

theorem retainedScaleSeries_heldWithZeros (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (depth : i ≤ l)
    (dependent : l ∉ Set.range F.freeNode)
    (exponential : (retainedExpCoef C D (nextBand i hi) (Nat.succ_pos _) l).HeldWithZeros)
    (monomial : (retainedScaleMonomial C D (nextBand i hi) l (Nat.succ_pos _)
      (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp depth))).HeldWithZeros) :
    (retainedScaleSeries C D i hi l depth dependent).HeldWithZeros :=
  TailSeries.later_heldWithZeros (retainedScaleCoef_heldWithZeros C D _ l _ _ dependent exponential monomial)

theorem retainedSymbolSeries_heldWithZeros (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)
    (exponential : ∀ l, (retainedExpCoef C D (nextBand i hi) (Nat.succ_pos _) l).HeldWithZeros)
    (monomial : ∀ l (depth : i ≤ l), (retainedScaleMonomial C D (nextBand i hi) l (Nat.succ_pos _)
      (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp depth))).HeldWithZeros)
    (derivative : ∀ l, (derivativeSeries C D i hi slot σ hsource l).HeldWithZeros) :
    (retainedSymbolSeries C D i hi slot σ hsource).HeldWithZeros :=
  symbolDescent_heldWithZeros C D i hi slot σ hsource _
    (fun l depth dependent => retainedScaleSeries_heldWithZeros C D i hi l depth dependent
      (exponential l) (monomial l depth)) derivative

#print axioms retainedSymbolSeries_heldWithZeros

end Hilbert16.RetestCompatibility.DerivativePassive
