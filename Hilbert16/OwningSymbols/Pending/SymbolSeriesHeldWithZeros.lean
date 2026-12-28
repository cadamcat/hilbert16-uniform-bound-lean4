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
import Hilbert16.OwningSymbols.Pending.BackgroundSeriesHeldWithZeros
import Hilbert16.OwningSymbols.Pending.SeriesHeldPreparation
import Hilbert16.OwningSymbols.Pending.SeriesHeldWithZeros
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
/-! # Held owning-symbol series with the fixed zero items

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,315–390.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem rateIncrement_heldWithZeros (Z : Fin m → TailSeries C D i hi)
    (terms : ∀ q, (Z q).HeldWithZeros) (l : Fin m) :
    (rateIncrement C D i hi Z l).HeldWithZeros := by
  refine TailSeries.add_heldWithZeros (TailSeries.listSum_heldWithZeros _ ?_)
    (TailSeries.posPart_heldWithZeros (backgroundSeries_heldWithZeros C D i hi l))
  intro x mem
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
  exact TailSeries.scale_heldWithZeros _ (TailSeries.posPart_heldWithZeros (terms q))

theorem scaleDescent_heldWithZeros (later : LaterScaleSeries C D i hi)
    (base : ∀ l hl hdep, (later l hl hdep).val.HeldWithZeros) :
    ∀ d l, (scaleDescent C D i hi later d l).val.HeldWithZeros := by
  intro d
  induction d with
  | zero => exact fun _ => (TailSeries.zero_heldPreparation.withFixedZeros)
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_heldWithZeros (by assumption) (base _ _ _)
        (TailSeries.exp_heldWithZeros (rateIncrement_heldWithZeros C D i hi _ ih l)
          (by assumption) (by assumption))
    · exact (TailSeries.zero_heldPreparation.withFixedZeros)

variable (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

theorem affineDescent_heldWithZeros (later : LaterScaleSeries C D i hi)
    (base : ∀ l hl hdep, (later l hl hdep).val.HeldWithZeros)
    (derivative : ∀ l, (derivativeSeries C D i hi slot σ hsource l).HeldWithZeros) :
    ∀ d l, (affineDescent C D i hi slot σ hsource later d l).val.1.HeldWithZeros ∧
      (affineDescent C D i hi slot σ hsource later d l).val.2.HeldWithZeros := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨(TailSeries.zero_heldPreparation.withFixedZeros), (TailSeries.zero_heldPreparation.withFixedZeros)⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨(TailSeries.constant_heldPreparation _).withFixedZeros, (TailSeries.zero_heldPreparation.withFixedZeros)⟩
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.1),
          x.HeldWithZeros := by
        intro x mem
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
        exact TailSeries.scale_heldWithZeros _ (ih q).1
      have hB : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.2),
          x.HeldWithZeros := by
        intro x mem
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
        exact TailSeries.scale_heldWithZeros _ (ih q).2
      have scale := scaleDescent_heldWithZeros C D i hi later base m l
      generalize_proofs
      exact ⟨TailSeries.mul_heldWithZeros (by assumption) scale
          (TailSeries.add_heldWithZeros (TailSeries.listSum_heldWithZeros _ hA) (derivative l)),
        TailSeries.mul_heldWithZeros (by assumption) scale
          (TailSeries.add_heldWithZeros (TailSeries.listSum_heldWithZeros _ hB)
            (TailSeries.scale_heldWithZeros (-1)
              (TailSeries.euler_heldWithZeros (backgroundSeries_heldWithZeros C D i hi l))))⟩

theorem symbolDescent_heldWithZeros (later : LaterScaleSeries C D i hi)
    (base : ∀ l hl hdep, (later l hl hdep).val.HeldWithZeros)
    (derivative : ∀ l, (derivativeSeries C D i hi slot σ hsource l).HeldWithZeros) :
    (symbolDescent C D i hi slot σ hsource later).val.HeldWithZeros := by
  have affine := affineDescent_heldWithZeros C D i hi slot σ hsource later base derivative m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_heldWithZeros _
    (TailSeries.mul_heldWithZeros (by assumption) affine.1
      (TailSeries.geom_heldWithZeros affine.2 (by assumption) (by assumption)))

#print axioms symbolDescent_heldWithZeros

end Hilbert16.OwningSymbols
