import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.NormalTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ConstTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-! # Constant multiples of coefficient tails

Source: 04-calculus.tex:245–268,356–363,407–415.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

open private constTail_jet_log_le logPlusNorm_nonneg
  from Hilbert16.OwningSymbols.Pending.TailConst

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Scalar multiplication uses the constant's own empty list of sources
and the uniform jet bound of a constant on the other side. The right
operand need only supply its ordinary tail bounds.
Source: 04-calculus.tex:245–268,356–363,407–415. -/
theorem constantProductControl {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π' : Space p.val} {h : Bool → LiftedFunction Tag (n+k)}
    (π : Space p.val) (c : ℂ) (Y : PacketTailCore C D p π' h) :
    TailProductControl (constTailCoreOf C D p π c) Y := by
  let X := constTailCoreOf C D p π c
  have origin : TailFactorTransport X (fun _ => 1) := by
    intro R hR _ W hW ι A E B _ _ _
    have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨constTailBoundsOf C p π c R hR A E B back,
      constTailBoundsOf_factor_output C p π c R hR A E B back⟩
  apply normalProductControl_of_bounded_left (normalTailCoreOf Y)
    (normalTailCoreOf_spec X).2.1 (normalTailCoreOf_spec Y).2.1
    (normalTail_factorTransport X _ origin) (logPlusNorm_nonneg c)
  intro R hR W hW T E sign j α w z
  exact normalTailCoreOf_jet_bound X (logPlusNorm_nonneg c) hR hW T E sign
    ⟨j.castSucc, α⟩ w z (constTail_jet_log_le p π c ⟨j.castSucc, α⟩ w)

end Hilbert16.IndependentDerivatives
