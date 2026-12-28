import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.FactorsBeforeCeiling
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesFactorsBeforeCeiling
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Source factors of the dependent owning-symbol series

The descending scales and the affine derivative equation preserve the
positive factors of their later scales and derivative coefficients. So
does the final product with the geometric series of the slope.
Source: `04-calculus.tex:141–158,315–402,407–432`. -/

set_option autoImplicit false

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem rateIncrement_factorsBeforeCeiling (Z : Fin m → TailSeries C D i hi)
    (fixed : ∀ q, (Z q).FactorsBeforeCeiling) (l : Fin m) :
    (rateIncrement C D i hi Z l).FactorsBeforeCeiling := by
  refine TailSeries.add_factorsBeforeCeiling (TailSeries.listSum_factorsBeforeCeiling _ ?_)
    (TailSeries.posPart_factorsBeforeCeiling (backgroundSeries_factorsBeforeCeiling C D i hi l))
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_factorsBeforeCeiling _ (TailSeries.posPart_factorsBeforeCeiling (fixed q))

theorem scaleDescent_factorsBeforeCeiling (later : LaterScaleSeries C D i hi)
    (fixed : ∀ l hl hdep, (later l hl hdep).val.FactorsBeforeCeiling) :
    ∀ d l, (scaleDescent C D i hi later d l).val.FactorsBeforeCeiling := by
  intro d
  induction d with
  | zero => exact fun _ => TailSeries.zero_factorsBeforeCeiling
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_factorsBeforeCeiling (control := by assumption) (fixed _ _ _)
        (TailSeries.exp_factorsBeforeCeiling (hx := by assumption) (control := by assumption)
          (rateIncrement_factorsBeforeCeiling C D i hi _ ih l))
    · exact TailSeries.zero_factorsBeforeCeiling

private theorem laterLinear_factorsBeforeCeiling (l : Fin m) (Z : Fin m → TailSeries C D i hi)
    (fixed : ∀ q, (Z q).FactorsBeforeCeiling) :
    (TailSeries.listSum C D i hi ((Finset.univ.filter (l < ·)).toList.map fun q =>
      TailSeries.scale (F.coefficient l q : ℂ) (Z q))).FactorsBeforeCeiling := by
  apply TailSeries.listSum_factorsBeforeCeiling
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_factorsBeforeCeiling _ (fixed q)

variable (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (sources : LaterSlotSources C D i hi slot σ)

theorem affineDescent_factorsBeforeCeiling (later : LaterScaleSeries C D i hi)
    (scaleFixed : ∀ l hl hdep, (later l hl hdep).val.FactorsBeforeCeiling)
    (symbolFixed : ∀ q h, TailFactorsBeforeCeiling (σ q h slot).toPacketTailCore) :
    ∀ d l, (affineDescent C D i hi slot σ sources later d l).val.1.FactorsBeforeCeiling ∧
      (affineDescent C D i hi slot σ sources later d l).val.2.FactorsBeforeCeiling := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨TailSeries.zero_factorsBeforeCeiling, TailSeries.zero_factorsBeforeCeiling⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨TailSeries.constant_factorsBeforeCeiling _, TailSeries.zero_factorsBeforeCeiling⟩
    · have scale := scaleDescent_factorsBeforeCeiling C D i hi later scaleFixed m l
      have intercept := laterLinear_factorsBeforeCeiling C D i hi l _ (fun q => (ih q).1)
      have slope := laterLinear_factorsBeforeCeiling C D i hi l _ (fun q => (ih q).2)
      have background := TailSeries.scale_factorsBeforeCeiling (-1)
        (TailSeries.euler_factorsBeforeCeiling (backgroundSeries_factorsBeforeCeiling C D i hi l))
      generalize_proofs
      exact ⟨TailSeries.mul_factorsBeforeCeiling (control := by assumption) scale
          (TailSeries.add_factorsBeforeCeiling intercept
            (derivativeSeries_factorsBeforeCeiling C D i hi slot σ sources l symbolFixed)),
        TailSeries.mul_factorsBeforeCeiling (control := by assumption) scale
          (TailSeries.add_factorsBeforeCeiling slope background)⟩

theorem symbolDescent_factorsBeforeCeiling (later : LaterScaleSeries C D i hi)
    (scaleFixed : ∀ l hl hdep, (later l hl hdep).val.FactorsBeforeCeiling)
    (symbolFixed : ∀ q h, TailFactorsBeforeCeiling (σ q h slot).toPacketTailCore) :
    (symbolDescent C D i hi slot σ sources later).val.FactorsBeforeCeiling := by
  have affine := affineDescent_factorsBeforeCeiling C D i hi slot σ sources later scaleFixed symbolFixed m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_factorsBeforeCeiling _ (TailSeries.mul_factorsBeforeCeiling (control := by assumption) affine.1
    (TailSeries.geom_factorsBeforeCeiling (hx := by assumption) (control := by assumption) affine.2))

#print axioms scaleDescent_factorsBeforeCeiling
#print axioms affineDescent_factorsBeforeCeiling
#print axioms symbolDescent_factorsBeforeCeiling

end Hilbert16.OwningSymbols
