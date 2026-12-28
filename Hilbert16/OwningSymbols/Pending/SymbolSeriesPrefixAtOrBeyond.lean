import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Pending.BackgroundSeriesPrefixes
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.SeriesPrefixAtOrBeyond
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
/-! # Common zero prefixes in the owning symbol's descending series

Source: 04-calculus.tex:141–158,280–304,315–390.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section
variable (C : PacketCore Tag F n b) (D : PacketData C) {i j : Fin m} {hi : i.val + 1 < m}
    (earlier : j ≤ i)

include earlier

theorem rateIncrement_preservesZeroRequestPrefixAtOrBeyond (Z : Fin m → TailSeries C D i hi)
    (terms : ∀ q, (Z q).PreservesZeroRequestPrefixAtOrBeyond j) (l : Fin m) :
    (rateIncrement C D i hi Z l).PreservesZeroRequestPrefixAtOrBeyond j := by
  refine TailSeries.add_preservesZeroRequestPrefixAtOrBeyond earlier
    (TailSeries.listSum_preservesZeroRequestPrefixAtOrBeyond earlier _ ?_)
    (TailSeries.posPart_preservesZeroRequestPrefixAtOrBeyond earlier
      (fun a => (backgroundSeries_preservesZeroRequestPrefix earlier l a).atOrBeyond))
  intro x mem
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
  exact TailSeries.scale_preservesZeroRequestPrefixAtOrBeyond earlier _
    (TailSeries.posPart_preservesZeroRequestPrefixAtOrBeyond earlier (terms q))

theorem scaleDescent_preservesZeroRequestPrefixAtOrBeyond (later : LaterScaleSeries C D i hi)
    (base : ∀ l hl hdep, (later l hl hdep).val.PreservesZeroRequestPrefixAtOrBeyond j) :
    ∀ d l, (scaleDescent C D i hi later d l).val.PreservesZeroRequestPrefixAtOrBeyond j := by
  intro d
  induction d with
  | zero => exact fun _ => TailSeries.zero_preservesZeroRequestPrefixAtOrBeyond earlier
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_preservesZeroRequestPrefixAtOrBeyond earlier (by assumption) (base _ _ _)
        (TailSeries.exp_preservesZeroRequestPrefixAtOrBeyond earlier
          (rateIncrement_preservesZeroRequestPrefixAtOrBeyond C D earlier _ ih l) (by assumption) (by assumption))
    · exact TailSeries.zero_preservesZeroRequestPrefixAtOrBeyond earlier

variable (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)

theorem affineDescent_preservesZeroRequestPrefixAtOrBeyond (later : LaterScaleSeries C D i hi)
    (base : ∀ l hl hdep, (later l hl hdep).val.PreservesZeroRequestPrefixAtOrBeyond j)
    (derivative : ∀ l, (derivativeSeries C D i hi slot σ hsource l).PreservesZeroRequestPrefixAtOrBeyond j) :
    ∀ d l, (affineDescent C D i hi slot σ hsource later d l).val.1.PreservesZeroRequestPrefixAtOrBeyond j ∧
      (affineDescent C D i hi slot σ hsource later d l).val.2.PreservesZeroRequestPrefixAtOrBeyond j := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨TailSeries.zero_preservesZeroRequestPrefixAtOrBeyond earlier,
      TailSeries.zero_preservesZeroRequestPrefixAtOrBeyond earlier⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨TailSeries.constant_preservesZeroRequestPrefixAtOrBeyond earlier _,
        TailSeries.zero_preservesZeroRequestPrefixAtOrBeyond earlier⟩
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.1),
          x.PreservesZeroRequestPrefixAtOrBeyond j := by
        intro x mem
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
        exact TailSeries.scale_preservesZeroRequestPrefixAtOrBeyond earlier _ (ih q).1
      have hB : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.2),
          x.PreservesZeroRequestPrefixAtOrBeyond j := by
        intro x mem
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
        exact TailSeries.scale_preservesZeroRequestPrefixAtOrBeyond earlier _ (ih q).2
      have scale := scaleDescent_preservesZeroRequestPrefixAtOrBeyond C D earlier later base m l
      generalize_proofs
      exact ⟨TailSeries.mul_preservesZeroRequestPrefixAtOrBeyond earlier (by assumption) scale
          (TailSeries.add_preservesZeroRequestPrefixAtOrBeyond earlier
            (TailSeries.listSum_preservesZeroRequestPrefixAtOrBeyond earlier _ hA) (derivative l)),
        TailSeries.mul_preservesZeroRequestPrefixAtOrBeyond earlier (by assumption) scale
          (TailSeries.add_preservesZeroRequestPrefixAtOrBeyond earlier
            (TailSeries.listSum_preservesZeroRequestPrefixAtOrBeyond earlier _ hB)
            (TailSeries.scale_preservesZeroRequestPrefixAtOrBeyond earlier (-1)
              (TailSeries.euler_preservesZeroRequestPrefixAtOrBeyond earlier
                (fun a => (backgroundSeries_preservesZeroRequestPrefix earlier l a).atOrBeyond))))⟩

theorem symbolDescent_preservesZeroRequestPrefixAtOrBeyond (later : LaterScaleSeries C D i hi)
    (base : ∀ l hl hdep, (later l hl hdep).val.PreservesZeroRequestPrefixAtOrBeyond j)
    (derivative : ∀ l, (derivativeSeries C D i hi slot σ hsource l).PreservesZeroRequestPrefixAtOrBeyond j) :
    (symbolDescent C D i hi slot σ hsource later).val.PreservesZeroRequestPrefixAtOrBeyond j := by
  have affine := affineDescent_preservesZeroRequestPrefixAtOrBeyond C D earlier slot σ hsource later base derivative m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_preservesZeroRequestPrefixAtOrBeyond earlier _
    (TailSeries.mul_preservesZeroRequestPrefixAtOrBeyond earlier (by assumption) affine.1
      (TailSeries.geom_preservesZeroRequestPrefixAtOrBeyond earlier affine.2 (by assumption) (by assumption)))

#print axioms symbolDescent_preservesZeroRequestPrefixAtOrBeyond

end

end Hilbert16.OwningSymbols
