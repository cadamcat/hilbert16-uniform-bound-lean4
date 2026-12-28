import Hilbert16.PacketCalculus.SourceRequirements
/-! # A fixed margin for the growth of two source factors -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

/-- The allowance for two source factors with the same growth coefficient.
It leaves a positive part of the source margin for the combined weight.
Source: 04-calculus.tex:299–309. -/
def polySourcePairAllowance (G δ : ℝ) : ℝ := δ * (2 * G + 1) / (2 * (G + 1))

end Hilbert16.PacketCalculus.SourceAlgebra
