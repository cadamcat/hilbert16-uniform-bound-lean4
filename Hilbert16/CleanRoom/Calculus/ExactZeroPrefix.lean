import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CompletePacketLabel
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
/-! # The exact retained chain from a packet whose raws vanish at the first-negative labels

At a zero label of band `j` the mixed part of the derivative raw sums, over the bands `q < j` and the reachable pairs
`λ + μ = 0` with the symbol label `μ` under the zero prefix of band `q`, the weighted raws `λ_q f_λ` times the symbol raws
`s_{q,μ}`. The symbol children at their own band under the zero prefix are nonnegative, so `μ_q ≥ 0`, and a weight
`λ_q ≠ 0` makes the first nonzero coordinate of `λ` negative. So when the raws of the packet vanish at the first-negative
labels (as values, on every representative), the mixed part vanishes at the zero labels and the zero-prefix function of the
derivative is the slot derivative of that of the packet, whatever the children of the packet at its zero prefixes are. The
same count at a first-negative label shows that the raws of the derivative vanish at the first-negative labels again. Along
the retained chain the zero-prefix functions of the packet of every word are therefore the word jets of those of the packet,
from the one condition on the packet itself.
Source: `04-calculus.tex:245–313,356–402,494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A label coordinate vector whose first nonzero coordinate is negative. -/
def FirstNegative {d : ℕ} (α : Space d) : Prop :=
  ∃ r : Fin d, (∀ i < r, α i = 0) ∧ α r < 0

/-- Every independent jet of the zero function vanishes. -/
theorem complexIndependentJet_zero_function {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons _ rest ih =>
    funext x
    simp only [complexIndependentJet, ih, fderiv_const_apply, ContinuousLinearMap.zero_apply]

variable (hm : 0 < m)

variable (C : PacketCore Tag F n b) (D : PacketData C)

end Hilbert16.CleanRoom.Cleanup
