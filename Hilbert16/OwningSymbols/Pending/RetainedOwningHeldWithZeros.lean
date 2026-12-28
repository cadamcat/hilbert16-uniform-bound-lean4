import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.BackgroundRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.CoefficientTailPrefixes
import Hilbert16.OwningSymbols.Pending.DisplayedTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.FreeSymbolTailHeld
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.RetainedDependentHeldWithZeros
import Hilbert16.OwningSymbols.Pending.RetainedDerivativeCoefficientHeldWithZeros
import Hilbert16.OwningSymbols.Pending.RetainedDerivativePrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RetainedExponentialHeldWithZeros
import Hilbert16.OwningSymbols.Pending.RetainedOwningRootPadding
import Hilbert16.OwningSymbols.Pending.RetainedScaleHeldWithZeros
import Hilbert16.OwningSymbols.Pending.RetainedScalePrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RetainedSymbolRawPrefixes
import Hilbert16.OwningSymbols.Pending.SeriesHeldWithZeros
import Hilbert16.OwningSymbols.Pending.SeriesPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.SeriesRequestPrefixes
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
/-! # Held demands of recursively selected owning symbols

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,315–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C)

private theorem retainedScaleMonomial_receipts (p l : Fin m) (positive : 0 < p.val)
    (depth : p.val ≤ l.val + 1) :
    let monomial := (retainedScaleMonomial C D p l positive depth).tail
    monomial.HeldWithZeros ∧ ∀ j ≤ p, monomial.PreservesRequestPrefixAtOrBeyond j 0 := by
  let γ := laterShiftExponent F l 1
  let scale := (monomialScaleData C γ).choose
  let scaleRep := (monomialScaleData C γ).choose_spec.choose
  have zero : ∀ a : Fin m, a.val < p.val → γ a = 0 := fun a ha =>
    laterShiftExponent_early F l a 1 (Fin.le_iff_val_le_val.mpr (by omega))
  exact ⟨displayedMonomialTailCoreOf_heldWithZeros C D p positive γ zero scale scaleRep,
    fun j earlier => displayedMonomialTailCoreOf_preservesZeroAtOrBeyond C D earlier positive γ zero scale scaleRep⟩

private theorem selectedFreeTail_receipts (i : Fin m) (slot : ComplexDerivativeSlot (n + k))
    (free : i ∈ Set.range F.freeNode) :
    let T := (selectedFreeTail C D i slot free).toPacketTailCore
    T.HeldWithZeros ∧ ∀ j ≤ i, T.PreservesRequestPrefixAtOrBeyond j 0 := by
  refine ⟨freeSymbolTailOfAtlas_heldWithZeros C D i slot free.choose free.choose_spec _, ?_⟩
  intro j earlier R hR input
  exact (tailRequested_underPrefix input
    (⟨Fin.le_iff_val_le_val.mp earlier, fun _ => rfl⟩ : UnderPrefix j 0 ⟨i.castSucc, 0⟩)).atOrBeyond

/-- The selected owning tail inherits the two held demand laws and the
common prefix from its actual recursive derivative coefficients. -/
theorem retainedOwningTail_receipts
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    let T := (retainedOwningTail C D i slot).toPacketTailCore
    T.HeldWithZeros ∧ ∀ j ≤ i, T.PreservesRequestPrefixAtOrBeyond j 0 := by
  classical
  by_cases free : i ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D i slot free]
    exact selectedFreeTail_receipts C D i slot free
  · have hi := dependent_has_next i free
    let σ := fun q (_ : nextBand i hi ≤ q) s => retainedOwningTail C D q s
    let sources := retainedLaterSources C D i hi slot
    have later (q : Fin m) (after : nextBand i hi ≤ q) :=
      retainedOwningTail_receipts q slot
    have atCoefficient (l : Fin m) (a : ℝ) :
        let c := (derivativeSeries C D i hi slot σ sources l).coef a
        c.HeldWithZeros ∧ ∀ j ≤ i, c.tail.PreservesRequestPrefixAtOrBeyond j 0 := by
      let receipt (c : CoefTail C D (nextBand i hi) (childPrefix i a)) : Prop :=
        c.HeldWithZeros ∧ ∀ j ≤ i, c.tail.PreservesRequestPrefixAtOrBeyond j 0
      change receipt (if a ∈ (backgroundSeries C D i hi l).support then
        derivativeCoef C D i hi slot σ sources l a else CoefTail.zero C D _ _)
      by_cases supported : a ∈ (backgroundSeries C D i hi l).support
      · rw [if_pos supported]
        refine ⟨derivativeCoefOf_heldWithZeros C D hi slot σ sources l a
          (fun q after => (later q after).1) (fun q _ => retainedOwningTail_rootPaddingItems C D q slot)
          (fun q after => (later q after).2)
          (fun q _ sign t earlier x => retainedOwningTail_children_zero_before C D q t earlier slot sign x), ?_⟩
        intro j earlier
        have next : j ≤ nextBand i hi := Fin.le_iff_val_le_val.mpr
          ((Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ i.val))
        exact derivativeCoefOf_preservesZeroAtOrBeyond C D hi earlier slot σ sources l a
          (fun q after => (later q after).2 j (next.trans after))
      · rw [if_neg supported]
        exact ⟨CoefTail.zero_heldWithZeros, fun j earlier =>
          (coefTailZero_preservesRequestPrefix (TailSeries.childRoot_underZeroPrefix (hi := hi) earlier a)).atOrBeyond⟩
    have within {j : Fin m} (earlier : j ≤ i) :
        (retainedSymbolSeries C D i hi slot σ sources).PreservesZeroRequestPrefixAtOrBeyond j := by
      apply retainedSymbolSeries_preservesZeroRequestPrefixAtOrBeyond C D hi earlier slot σ sources
      · intro l depth
        have next : j ≤ nextBand i hi := Fin.le_iff_val_le_val.mpr
          ((Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ i.val))
        exact (retainedScaleMonomial_receipts C D _ l _ (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp depth))).2 j next
      · exact fun l a => (atCoefficient l a).2 j earlier
    have held := retainedSymbolSeries_heldWithZeros C D i hi slot σ sources
      (fun l => retainedExpCoef_heldWithZeros C D _ _ l)
      (fun l depth => (retainedScaleMonomial_receipts C D _ l _ (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp depth))).1)
      (fun l a => (atCoefficient l a).1)
    rw [retainedOwningTail_dependent C D i slot hi free]
    exact ⟨retainedDependent_heldWithZeros C D i slot hi free σ sources (within le_rfl) held,
      fun j earlier => retainedDependent_preservesZeroAtOrBeyond C D earlier slot hi free σ sources (within earlier)⟩
termination_by m - i.val
decreasing_by
  have depth := Fin.le_iff_val_le_val.mp after
  change i.val + 1 ≤ q.val at depth
  have := i.isLt
  have := q.isLt
  omega

#print axioms retainedOwningTail_receipts

end Hilbert16.RetestCompatibility.DerivativePassive
