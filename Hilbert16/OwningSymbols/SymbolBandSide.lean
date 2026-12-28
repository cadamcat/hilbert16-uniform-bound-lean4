import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailSide
import Hilbert16.IndependentDerivatives.SourceControls.LeafTailSide
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # The series of a symbol band have side needs before the ceiling

The rate increments, the descending scales, the affine pair and the final product of a symbol band are built by the series
algebra from the later scales, the background series and the derivative series. So their coefficient tails have side needs which
read only the data before the ceiling, when the later scales and the later symbols at the slot do.
Source: `04-calculus.tex:141–158,245–313,314–402,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section SectS

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem rateIncrement_sideBeforeCeiling (Z : Fin m → TailSeries C D i hi) (hZ : ∀ q, (Z q).SideBeforeCeiling) (l : Fin m) :
    (rateIncrement C D i hi Z l).SideBeforeCeiling := by
  refine TailSeries.add_sideBeforeCeiling (TailSeries.listSum_sideBeforeCeiling _ ?_)
    (TailSeries.posPart_sideBeforeCeiling (backgroundSeries_sideBeforeCeiling C D i hi l))
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_sideBeforeCeiling _ (TailSeries.posPart_sideBeforeCeiling (hZ q))

theorem scaleDescent_sideBeforeCeiling (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.SideBeforeCeiling) :
    ∀ d l, (scaleDescent C D i hi later d l).val.SideBeforeCeiling := by
  intro d
  induction d with
  | zero => exact fun _ => TailSeries.zero_sideBeforeCeiling
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_sideBeforeCeiling (control := by assumption) (hlater _ _ _)
        (TailSeries.exp_sideBeforeCeiling (hx := by assumption) (control := by assumption)
          (rateIncrement_sideBeforeCeiling C D i hi _ ih l))
    · exact TailSeries.zero_sideBeforeCeiling

variable (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

theorem affineDescent_sideBeforeCeiling (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.SideBeforeCeiling) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.SideBeforeCeiling) :
    ∀ d l, (affineDescent C D i hi slot σ hsource later d l).val.1.SideBeforeCeiling ∧
      (affineDescent C D i hi slot σ hsource later d l).val.2.SideBeforeCeiling := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨TailSeries.zero_sideBeforeCeiling, TailSeries.zero_sideBeforeCeiling⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨TailSeries.constant_sideBeforeCeiling _, TailSeries.zero_sideBeforeCeiling⟩
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.1),
          x.SideBeforeCeiling := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_sideBeforeCeiling _ (ih q).1
      have hB : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.2),
          x.SideBeforeCeiling := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_sideBeforeCeiling _ (ih q).2
      generalize_proofs
      exact ⟨TailSeries.mul_sideBeforeCeiling (control := by assumption) (scaleDescent_sideBeforeCeiling C D i hi later hlater m l)
          (TailSeries.add_sideBeforeCeiling (TailSeries.listSum_sideBeforeCeiling _ hA)
            (derivativeSeries_sideBeforeCeiling C D i hi slot σ hsource l hσ)),
        TailSeries.mul_sideBeforeCeiling (control := by assumption) (scaleDescent_sideBeforeCeiling C D i hi later hlater m l)
          (TailSeries.add_sideBeforeCeiling (TailSeries.listSum_sideBeforeCeiling _ hB)
            (TailSeries.scale_sideBeforeCeiling _ (TailSeries.euler_sideBeforeCeiling (backgroundSeries_sideBeforeCeiling C D i hi l))))⟩

theorem symbolDescent_sideBeforeCeiling (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.SideBeforeCeiling) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.SideBeforeCeiling) :
    (symbolDescent C D i hi slot σ hsource later).val.SideBeforeCeiling := by
  have h := affineDescent_sideBeforeCeiling C D i hi slot σ hsource later hlater hσ m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_sideBeforeCeiling _ (TailSeries.mul_sideBeforeCeiling (control := by assumption) h.1
    (TailSeries.geom_sideBeforeCeiling (hx := by assumption) (control := by assumption) h.2))

end SectS

#print axioms symbolDescent_sideBeforeCeiling

end Hilbert16.OwningSymbols
