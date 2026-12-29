import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.ScaleTailProduction
/-!
# Tails of the current scales

The current scale `Z_{l,p}` of a dependent node `l ≥ p - 1` is a tail at band `p`: by the
dependent-power reduction `Z_l = e^{b_l} ∏_{q>l} W_q^{-a_lq}` it is the product of the
background exponential, a tail by the band recursion `e^{b_{l,p}} = e^{b_{l,p+1}}
exp(b_{l,p} - b_{l,p+1})`, and a monomial in the rates from band `p` on, whose tail is that of
the exponential monomial packet; its expansion may have negative later exponents.
Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem PacketTailCore.keepsOrders_cast {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (h : π = π')
    (T : PacketTailCore C D p π g) (hT : T.KeepsOrders) : (h ▸ T).KeepsOrders := by
  subst h
  exact hT

end Hilbert16.OwningSymbols
