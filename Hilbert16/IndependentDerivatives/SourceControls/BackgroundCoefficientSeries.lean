import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTail
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.ElementaryBackstep
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTail
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTailTransport
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Background series whose actual coefficients retain source controls

Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:141–158,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical in
/-- The original background support with literal background coefficients on
the support and literal source-bearing zero coefficients elsewhere.
Source: 03-separation.tex:62–76; 04-calculus.tex:141–158. -/
def backgroundSeriesOf (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) : TailSeries C D i hi where
  support := (C.backgroundAtlas l).tree.children true i 0 ∪
    (C.backgroundAtlas l).tree.children false i 0
  left_finite := fun M => by
    rw [Set.union_inter_distrib_right]
    exact ((C.backgroundAtlas l).tree.children_left_finite true i 0 M).union
      ((C.backgroundAtlas l).tree.children_left_finite false i 0 M)
  nonneg := fun a ha => ha.elim (C.background_nonnegative_children l true i a)
    (C.background_nonnegative_children l false i a)
  coef := fun a => if a ∈ (C.backgroundAtlas l).tree.children true i 0 ∪
      (C.backgroundAtlas l).tree.children false i 0 then backgroundCoefOf C D i hi l a
    else zeroCoefOf C D _ _
  absent_value := by
    intro a ha sign r x hx
    revert r
    rw [if_neg ha]
    intro r _
    rfl
  absent_array := by
    intro a ha
    rw [if_neg ha]
    exact (zeroTailCoreOf_spec C D _ _).1

/-- Each actual coefficient supplies factor one before every request and
family. Both support branches construct their source suppliers internally.
Source: 03-separation.tex:174–204; 04-calculus.tex:141–158,403–489. -/
theorem backgroundSeriesOf_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) :
    TailFactorTransport ((backgroundSeriesOf C D i hi l).coef a).tail (fun _ => 1) := by
  classical
  change TailFactorTransport
    (if a ∈ (C.backgroundAtlas l).tree.children true i 0 ∪
        (C.backgroundAtlas l).tree.children false i 0 then backgroundCoefOf C D i hi l a
      else zeroCoefOf C D (nextBand i hi) (childPrefix i a)).tail (fun _ => 1)
  by_cases ha : a ∈ (C.backgroundAtlas l).tree.children true i 0 ∪
      (C.backgroundAtlas l).tree.children false i 0
  · rw [if_pos ha]
    exact (backgroundCoefOf_spec C D i hi l a).2.2.2.2
  · rw [if_neg ha]
    exact zeroTail_factorTransport C D (nextBand i hi) (childPrefix i a)

/-- The actual background child retains its evaluation at the same prefix.
Source: 04-calculus.tex:46–77,95–109,141–158. -/
theorem backgroundCoef_backstep (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) :
    TailBackstepStable (backgroundCoefOf C D i hi l a).tail :=
  prefixTail_backstep _ (backgroundTail_backstep C D l (nextBand i hi) (childPrefix i a))

/-- The background series has the selected prefix on its support and
the global zero function elsewhere. Source: 04-calculus.tex:46–77,141–158,315–354. -/
theorem backgroundSeries_backstep (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) :
    TailBackstepStable ((backgroundSeries C D i hi l).coef a).tail := by
  classical
  let stable := fun x : CoefTail C D (nextBand i hi) (childPrefix i a) =>
    TailBackstepStable x.tail
  change stable (if a ∈ (C.backgroundAtlas l).tree.children true i 0 ∪
        (C.backgroundAtlas l).tree.children false i 0 then backgroundCoef C D i hi l a
      else CoefTail.zero C D (nextBand i hi) (childPrefix i a))
  split
  · exact backgroundCoef_backstep C D i hi l a
  · exact zeroTail_backstep C D (nextBand i hi) (childPrefix i a)

end Hilbert16.IndependentDerivatives
