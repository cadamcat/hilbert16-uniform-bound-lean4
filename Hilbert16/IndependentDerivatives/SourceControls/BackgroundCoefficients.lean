import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundReachable
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTail
import Hilbert16.IndependentDerivatives.SourceControls.PrefixTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Background coefficients with reachable source-bearing tails

Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:141–158,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual background child with its literal reachable tail. Its full
bounds supplier constructs the original input source controls internally.
Source: 03-separation.tex:62–76; 04-calculus.tex:141–158,403–489. -/
def backgroundCoefOf (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) :
    CoefTail C D (nextBand i hi) (childPrefix i a) where
  fn := fun sign => (C.backgroundAtlas l).raw sign ⟨(nextBand i hi).castSucc, childPrefix i a⟩
  tail := backgroundReachableTailCoreOf C D l (nextBand i hi) (childPrefix i a)
  keeps := (backgroundTailCoreOf_spec C D l (nextBand i hi) (childPrefix i a)).2

/-- This coefficient retains its own reachable path, the original restricted
coefficient array and both orders, together with factor one before all families.
Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:141–158,403–489. -/
theorem backgroundCoefOf_spec (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) :
    (backgroundCoefOf C D i hi l a).fn =
      (fun sign => (C.backgroundAtlas l).raw sign ⟨(nextBand i hi).castSucc, childPrefix i a⟩) ∧
    (∀ sign, reachableRawPrefix (backgroundCoefOf C D i hi l a).tail.atlas.tree sign
      (Nat.le_of_lt (nextBand i hi).isLt) (childPrefix i a)) ∧
    (∀ sign ν, ((backgroundCoefOf C D i hi l a).tail.atlas.tree.array sign).coeff ν =
      if ∀ (j : Fin m) (hj : j.val < (nextBand i hi).val),
          exponentCoordinates m ν j = childPrefix i a ⟨j.val, hj⟩ then
        ((C.backgroundAtlas l).tree.array sign).coeff ν else 0) ∧
    (backgroundCoefOf C D i hi l a).tail.KeepsOrders ∧
    TailFactorTransport (backgroundCoefOf C D i hi l a).tail (fun _ => 1) := by
  refine ⟨rfl,
    (prefixTailCoreOf_spec (backgroundTailCoreOf C D l (nextBand i hi) (childPrefix i a))).1,
    (backgroundTailCoreOf_spec C D l (nextBand i hi) (childPrefix i a)).1,
    (backgroundCoefOf C D i hi l a).keeps,
    backgroundReachableTail_factorTransport C D l (nextBand i hi) (childPrefix i a)⟩

end Hilbert16.IndependentDerivatives
