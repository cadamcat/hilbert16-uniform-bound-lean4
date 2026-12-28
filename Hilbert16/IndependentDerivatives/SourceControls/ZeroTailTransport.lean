import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ZeroTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTail
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-! # Literal zero coefficients with their original source controls

Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:101–127,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Factor one and every canonical transition refer to the same literal full
bounds, with the factor fixed before all requests and families.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,403–489. -/
theorem zeroTail_truncatedFactorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) :
    SourceTruncatedTailFactorTransport (zeroTailCoreOf C D p π) (fun _ => 1) := by
  intro R hR hG W hW ι A E B K hK hside
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨zeroTailBoundsOf C p π R A E B back, zeroTailBoundsOf_factor_output C p π R A E B back⟩

/-- The actual zero-tail source supplier uses the same input precision and
reserve. Source: 03-separation.tex:174–204; 04-calculus.tex:403–489. -/
theorem zeroTail_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) :
    TailFactorTransport (zeroTailCoreOf C D p π) (fun _ => 1) := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, hTB, _⟩ := zeroTail_truncatedFactorTransport C D p π
    R hR hG W hW ι A E B K hK hside
  exact ⟨TB, hTB⟩

/-- The actual zero coefficient uses the literal source-bearing zero core.
Source: 03-separation.tex:62–76; 04-calculus.tex:101–127. -/
def zeroCoefOf (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) : CoefTail C D p π where
  fn := fun _ => liftedConstant Tag (n + k) 0
  tail := zeroTailCoreOf C D p π
  keeps := (zeroTailCoreOf_spec C D p π).2

/-- The zero coefficient retains its zero array, both orders and the paired
source-factor and canonical-transition supplier internally.
Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:101–127,403–489. -/
theorem zeroCoefOf_spec (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) :
    (zeroCoefOf C D p π).tail.atlas.tree.array = 0 ∧
    (zeroCoefOf C D p π).tail.KeepsOrders ∧
    SourceTruncatedTailFactorTransport (zeroCoefOf C D p π).tail (fun _ => 1) :=
  ⟨(zeroTailCoreOf_spec C D p π).1, (zeroCoefOf C D p π).keeps,
    zeroTail_truncatedFactorTransport C D p π⟩

end Hilbert16.IndependentDerivatives
