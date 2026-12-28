import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailItems
import Hilbert16.IndependentDerivatives.SourceControls.LeafTailItems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebraItems
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # The series of a symbol band read only items

The rate increments, the descending scales, the affine pair and the final product of a symbol band are built by the series
algebra from the later scales, the background series and the derivative series. So their coefficient tails read only items, or
only the data before the ceiling, when the later scales and the later symbols at the slot do.
Source: `04-calculus.tex:141–158,245–313,314–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section SectI

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem rateIncrement_readsItems (Z : Fin m → TailSeries C D i hi) (hZ : ∀ q, (Z q).ReadsItems) (l : Fin m) :
    (rateIncrement C D i hi Z l).ReadsItems := by
  refine TailSeries.add_readsItems (TailSeries.listSum_readsItems _ ?_)
    (TailSeries.posPart_readsItems (backgroundSeries_readsItems C D i hi l))
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_readsItems _ (TailSeries.posPart_readsItems (hZ q))

theorem scaleDescent_readsItems (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.ReadsItems) :
    ∀ d l, (scaleDescent C D i hi later d l).val.ReadsItems := by
  intro d
  induction d with
  | zero => exact fun _ => TailSeries.zero_readsItems
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_readsItems (control := by assumption) (hlater _ _ _)
        (TailSeries.exp_readsItems (hx := by assumption) (control := by assumption)
          (rateIncrement_readsItems C D i hi _ ih l))
    · exact TailSeries.zero_readsItems

variable (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

theorem affineDescent_readsItems (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.ReadsItems) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ReadsItems) :
    ∀ d l, (affineDescent C D i hi slot σ hsource later d l).val.1.ReadsItems ∧
      (affineDescent C D i hi slot σ hsource later d l).val.2.ReadsItems := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨TailSeries.zero_readsItems, TailSeries.zero_readsItems⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨TailSeries.constant_readsItems _, TailSeries.zero_readsItems⟩
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.1),
          x.ReadsItems := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_readsItems _ (ih q).1
      have hB : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.2),
          x.ReadsItems := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_readsItems _ (ih q).2
      generalize_proofs
      exact ⟨TailSeries.mul_readsItems (control := by assumption) (scaleDescent_readsItems C D i hi later hlater m l)
          (TailSeries.add_readsItems (TailSeries.listSum_readsItems _ hA)
            (derivativeSeries_readsItems C D i hi slot σ hsource l hσ)),
        TailSeries.mul_readsItems (control := by assumption) (scaleDescent_readsItems C D i hi later hlater m l)
          (TailSeries.add_readsItems (TailSeries.listSum_readsItems _ hB)
            (TailSeries.scale_readsItems _ (TailSeries.euler_readsItems (backgroundSeries_readsItems C D i hi l))))⟩

theorem symbolDescent_readsItems (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.ReadsItems) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ReadsItems) :
    (symbolDescent C D i hi slot σ hsource later).val.ReadsItems := by
  have h := affineDescent_readsItems C D i hi slot σ hsource later hlater hσ m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_readsItems _ (TailSeries.mul_readsItems (control := by assumption) h.1
    (TailSeries.geom_readsItems (hx := by assumption) (control := by assumption) h.2))

end SectI

section SectN

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem rateIncrement_keepsNamed (Z : Fin m → TailSeries C D i hi) (hZ : ∀ q, (Z q).KeepsNamed) (l : Fin m) :
    (rateIncrement C D i hi Z l).KeepsNamed := by
  refine TailSeries.add_keepsNamed (TailSeries.listSum_keepsNamed _ ?_)
    (TailSeries.posPart_keepsNamed (backgroundSeries_keepsNamed C D i hi l))
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_keepsNamed _ (TailSeries.posPart_keepsNamed (hZ q))

theorem scaleDescent_keepsNamed (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.KeepsNamed) :
    ∀ d l, (scaleDescent C D i hi later d l).val.KeepsNamed := by
  intro d
  induction d with
  | zero => exact fun _ => TailSeries.zero_keepsNamed
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_keepsNamed (control := by assumption) (hlater _ _ _)
        (TailSeries.exp_keepsNamed (hx := by assumption) (control := by assumption)
          (rateIncrement_keepsNamed C D i hi _ ih l))
    · exact TailSeries.zero_keepsNamed

variable (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

theorem affineDescent_keepsNamed (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.KeepsNamed) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.KeepsNamed) :
    ∀ d l, (affineDescent C D i hi slot σ hsource later d l).val.1.KeepsNamed ∧
      (affineDescent C D i hi slot σ hsource later d l).val.2.KeepsNamed := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨TailSeries.zero_keepsNamed, TailSeries.zero_keepsNamed⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨TailSeries.constant_keepsNamed _, TailSeries.zero_keepsNamed⟩
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.1),
          x.KeepsNamed := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_keepsNamed _ (ih q).1
      have hB : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.2),
          x.KeepsNamed := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_keepsNamed _ (ih q).2
      generalize_proofs
      exact ⟨TailSeries.mul_keepsNamed (control := by assumption) (scaleDescent_keepsNamed C D i hi later hlater m l)
          (TailSeries.add_keepsNamed (TailSeries.listSum_keepsNamed _ hA)
            (derivativeSeries_keepsNamed C D i hi slot σ hsource l hσ)),
        TailSeries.mul_keepsNamed (control := by assumption) (scaleDescent_keepsNamed C D i hi later hlater m l)
          (TailSeries.add_keepsNamed (TailSeries.listSum_keepsNamed _ hB)
            (TailSeries.scale_keepsNamed _ (TailSeries.euler_keepsNamed (backgroundSeries_keepsNamed C D i hi l))))⟩

theorem symbolDescent_keepsNamed (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.KeepsNamed) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.KeepsNamed) :
    (symbolDescent C D i hi slot σ hsource later).val.KeepsNamed := by
  have h := affineDescent_keepsNamed C D i hi slot σ hsource later hlater hσ m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_keepsNamed _ (TailSeries.mul_keepsNamed (control := by assumption) h.1
    (TailSeries.geom_keepsNamed (hx := by assumption) (control := by assumption) h.2))

end SectN

section SectC

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem rateIncrement_readsBeforeCeiling (Z : Fin m → TailSeries C D i hi) (hZ : ∀ q, (Z q).ReadsBeforeCeiling) (l : Fin m) :
    (rateIncrement C D i hi Z l).ReadsBeforeCeiling := by
  refine TailSeries.add_readsBeforeCeiling (TailSeries.listSum_readsBeforeCeiling _ ?_)
    (TailSeries.posPart_readsBeforeCeiling (backgroundSeries_readsBeforeCeiling C D i hi l))
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_readsBeforeCeiling _ (TailSeries.posPart_readsBeforeCeiling (hZ q))

theorem scaleDescent_readsBeforeCeiling (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.ReadsBeforeCeiling) :
    ∀ d l, (scaleDescent C D i hi later d l).val.ReadsBeforeCeiling := by
  intro d
  induction d with
  | zero => exact fun _ => TailSeries.zero_readsBeforeCeiling
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_readsBeforeCeiling (control := by assumption) (hlater _ _ _)
        (TailSeries.exp_readsBeforeCeiling (hx := by assumption) (control := by assumption)
          (rateIncrement_readsBeforeCeiling C D i hi _ ih l))
    · exact TailSeries.zero_readsBeforeCeiling

variable (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

theorem affineDescent_readsBeforeCeiling (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.ReadsBeforeCeiling) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ReadsBeforeCeiling) :
    ∀ d l, (affineDescent C D i hi slot σ hsource later d l).val.1.ReadsBeforeCeiling ∧
      (affineDescent C D i hi slot σ hsource later d l).val.2.ReadsBeforeCeiling := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨TailSeries.zero_readsBeforeCeiling, TailSeries.zero_readsBeforeCeiling⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨TailSeries.constant_readsBeforeCeiling _, TailSeries.zero_readsBeforeCeiling⟩
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.1),
          x.ReadsBeforeCeiling := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_readsBeforeCeiling _ (ih q).1
      have hB : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.2),
          x.ReadsBeforeCeiling := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_readsBeforeCeiling _ (ih q).2
      generalize_proofs
      exact ⟨TailSeries.mul_readsBeforeCeiling (control := by assumption) (scaleDescent_readsBeforeCeiling C D i hi later hlater m l)
          (TailSeries.add_readsBeforeCeiling (TailSeries.listSum_readsBeforeCeiling _ hA)
            (derivativeSeries_readsBeforeCeiling C D i hi slot σ hsource l hσ)),
        TailSeries.mul_readsBeforeCeiling (control := by assumption) (scaleDescent_readsBeforeCeiling C D i hi later hlater m l)
          (TailSeries.add_readsBeforeCeiling (TailSeries.listSum_readsBeforeCeiling _ hB)
            (TailSeries.scale_readsBeforeCeiling _ (TailSeries.euler_readsBeforeCeiling (backgroundSeries_readsBeforeCeiling C D i hi l))))⟩

theorem symbolDescent_readsBeforeCeiling (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.ReadsBeforeCeiling) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.ReadsBeforeCeiling) :
    (symbolDescent C D i hi slot σ hsource later).val.ReadsBeforeCeiling := by
  have h := affineDescent_readsBeforeCeiling C D i hi slot σ hsource later hlater hσ m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_readsBeforeCeiling _ (TailSeries.mul_readsBeforeCeiling (control := by assumption) h.1
    (TailSeries.geom_readsBeforeCeiling (hx := by assumption) (control := by assumption) h.2))

end SectC

#print axioms symbolDescent_readsItems
#print axioms symbolDescent_readsBeforeCeiling

end Hilbert16.OwningSymbols
