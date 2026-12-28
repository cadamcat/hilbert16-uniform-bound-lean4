import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.ScaleTailProduction
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BackgroundChildArray
import Hilbert16.OwningSymbols.Pending.FormalDerivativeZero
import Hilbert16.OwningSymbols.Pending.OwningFirstCentral
import Hilbert16.OwningSymbols.Pending.OwningIndependence
import Hilbert16.OwningSymbols.ScaleTail
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Input series for the descending scale equations

Source: 04-calculus.tex:141–158,315–354,363–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

/-- The derivative `D β^l_a` with its tail, from the later symbols.
See 04-calculus.tex:351–402,407–429. -/
def derivativeCoef (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
      SymbolTail C D q slot') (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ) :
    CoefTail C D (nextBand i hi) (childPrefix i a) :=
  IndependentDerivatives.derivativeCoefOf C D i hi slot σ hsource l a

open Classical in
/-- The band-`i` series `∑_a W^a D β^l_a`; outside the support the coefficient is the zero
tail.
See 04-calculus.tex:351–402,407–429. -/
def derivativeSeries (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
      SymbolTail C D q slot') (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) : TailSeries C D i hi where
  support := (backgroundSeries C D i hi l).support
  left_finite := (backgroundSeries C D i hi l).left_finite
  nonneg := (backgroundSeries C D i hi l).nonneg
  coef := fun a => if a ∈ (backgroundSeries C D i hi l).support then
      derivativeCoef C D i hi slot σ hsource l a
    else CoefTail.zero C D _ _
  absent_value := by
    intro a ha sign r x hx
    revert r
    rw [if_neg ha]
    intro r _
    rfl
  absent_array := by
    intro a ha
    rw [if_neg ha]
    exact CoefTail.zero_array C D _ _

/-- The band-`i` series of the later-band scale `Z_{l,i+1}` of a dependent
node `l ≥ i`.
See 04-calculus.tex:141–158,314–350. -/
def scaleSeries (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    TailSeries C D i hi :=
  let x := IndependentDerivatives.scaleCoefOf C D (nextBand i hi) l (Nat.succ_pos _)
    (by have := Fin.le_iff_val_le_val.mp hl; simp only [nextBand]; omega) hdep
  TailSeries.later ⟨fun sign => bandScale C sign (nextBand i hi) l, x.tail, x.keeps⟩

/-- The rate increment `∑_{q>l} a_lq (Z_{q,i} - Z_{q,i+1}) + (b_l - b_{l,i+1})`,
given series `Z q` of the later scales.
See 04-calculus.tex:141–158,314–350. -/
def rateIncrement (Z : Fin m → TailSeries C D i hi) (l : Fin m) : TailSeries C D i hi :=
  TailSeries.add
    (TailSeries.listSum C D i hi ((Finset.univ.filter (l < ·)).toList.map fun q =>
      TailSeries.scale (F.coefficient l q : ℂ) (Z q).posPart))
    (backgroundSeries C D i hi l).posPart

/-- The change of background and each later scale increment have strictly positive order.
See 04-calculus.tex:141–158,314–350. -/
theorem rateIncrement_positive (Z : Fin m → TailSeries C D i hi) (l : Fin m) :
    (rateIncrement C D i hi Z l).Positive := by
  refine TailSeries.add_positive (TailSeries.listSum_positive _ ?_)
    (TailSeries.posPart_positive _)
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_positive _ (TailSeries.posPart_positive _)

end

end Hilbert16.OwningSymbols
