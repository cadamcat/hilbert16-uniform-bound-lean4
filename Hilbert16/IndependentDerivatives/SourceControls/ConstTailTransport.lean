import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ConstTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
/-! # Constant coefficients with their original source controls

Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Full constant-tail bounds retain the same differentiated input, common
precision and reserve, with factor one fixed before requests and families. -/
theorem constTail_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) :
    TailFactorTransport (constTailCoreOf C D p π c) (fun _ => 1) := by
  intro R hR hG W hW ι A E B K hK hside
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨constTailBoundsOf C p π c R hR A E B back,
    constTailBoundsOf_factor_output C p π c R hR A E B back⟩

/-- The installed constant coefficient uses the literal source-bearing core,
so its full source supplier retains the same input metadata and factor one. -/
theorem constCoef_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) :
    TailFactorTransport (CoefTail.const C D p π c).tail (fun _ => 1) :=
  constTail_factorTransport C D p π c

end Hilbert16.IndependentDerivatives

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

theorem constTailCoreOf_readsWords (c : ℂ) :
    TailDemandReadsWords (constTailCoreOf C D p π c) :=
  fun _ _ sub => sub

end Hilbert16.OwningSymbols
