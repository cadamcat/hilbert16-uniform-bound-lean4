import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTail
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.PrefixTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.PrefixTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Reachable background tails with their original source controls

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:141–158,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Prefix augmentation transports the very full bounds selected by the
input supplier, retaining its factor before every family.
Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:141–158,403–489. -/
theorem prefixTail_factorTransport {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {root : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π root) (theta : PacketRequest m n k b → ℝ)
    (hT : TailFactorTransport T theta) :
    TailFactorTransport (prefixTailCoreOf T) theta := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, hTB⟩ := hT R hR hG W hW ι A E B K hK hside
  exact ⟨prefixTailBoundsOf p π (fun t ht => (hR.2 t ht).1) TB,
    (prefixTailBoundsOf_factor_output (S := tailRequested p π R) p π
      (fun t ht => (hR.2 t ht).1) TB hTB).1⟩

/-- The actual background tail with its fixed prefix path retained.
Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:141–158. -/
def backgroundReachableTailCoreOf (C : PacketCore Tag F n b) (D : PacketData C)
    (l p : Fin m) (π : Space p.val) :
    PacketTailCore C D p π (fun sign => (C.backgroundAtlas l).raw sign ⟨p.castSucc, π⟩) :=
  prefixTailCoreOf (backgroundTailCoreOf C D l p π)

/-- The actual background supplier fixes factor one before the requests and
families. Prefix augmentation retains the same selected source terms.
Source: 03-separation.tex:174–204; 04-calculus.tex:141–158,403–489. -/
theorem backgroundReachableTail_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (l p : Fin m) (π : Space p.val) :
    TailFactorTransport (backgroundReachableTailCoreOf C D l p π) (fun _ => 1) :=
  prefixTail_factorTransport (backgroundTailCoreOf C D l p π) (fun _ => 1)
    (backgroundTail_factorTransport C D l p π)

/-- Construct a reachable background tail with its coefficient support,
derivative orders and full factor-one source supplier together. The background
supplier is supplied by its actual constructor from the original inputs.
Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:141–158,403–489. -/
theorem backgroundTail_reachable_with_source_controls (C : PacketCore Tag F n b)
    (D : PacketData C) (l p : Fin m) (π : Space p.val) :
    ∃ T : PacketTailCore C D p π (fun sign => (C.backgroundAtlas l).raw sign ⟨p.castSucc, π⟩),
      (∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π) ∧
      (∀ sign ν, (T.atlas.tree.array sign).coeff ν =
        if ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
          ((C.backgroundAtlas l).tree.array sign).coeff ν else 0) ∧
      T.KeepsOrders ∧ TailFactorTransport T (fun _ => 1) := by
  refine ⟨backgroundReachableTailCoreOf C D l p π,
    (prefixTailCoreOf_spec (backgroundTailCoreOf C D l p π)).1, ?_, ?_,
    backgroundReachableTail_factorTransport C D l p π⟩
  · exact (backgroundTailCoreOf_spec C D l p π).1
  · exact (backgroundTailCoreOf_spec C D l p π).2

end Hilbert16.IndependentDerivatives
