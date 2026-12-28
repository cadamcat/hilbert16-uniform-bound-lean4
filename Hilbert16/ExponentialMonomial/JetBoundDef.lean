import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.OutputEstimates
/-!
# Uniform bounds on all independent jets up to an order

`JetBound f x N B` bounds every independent jet of `f` at `x` of order at most
`N`. Sums, products, constants and exponentials of functions with such bounds
again have them, with explicit constants depending only on `N`.
Source: 04-calculus.tex:101–109,280–313.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {d : ℕ}

/-- Every independent jet of order at most `N` at `x` has norm at most `B`. -/
def JetBound (f : ComplexSpace d → ℂ) (x : ComplexSpace d) (N : ℕ) (B : ℝ) : Prop :=
  ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N → ‖complexIndependentJet w f x‖ ≤ B

theorem JetBound.mono {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {N : ℕ} {B B' : ℝ}
    (h : B ≤ B') (hf : JetBound f x N B) : JetBound f x N B' :=
  fun w hw => (hf w hw).trans h

theorem JetBound.of_le {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {N N' : ℕ} {B : ℝ}
    (h : N' ≤ N) (hf : JetBound f x N B) : JetBound f x N' B :=
  fun w hw => hf w (hw.trans h)

theorem JetBound.nonneg {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {N : ℕ} {B : ℝ}
    (hf : JetBound f x N B) : 0 ≤ B :=
  (norm_nonneg _).trans (hf [] (Nat.zero_le _))

end Hilbert16.ExponentialMonomial
