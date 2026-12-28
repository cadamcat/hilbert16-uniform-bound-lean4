import Hilbert16.AdditiveB.TerminalData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The outer clock of a residual additive substitution is primary -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint

/- Proof sketch. Copy `Hilbert16.AdditiveA.additiveA_outer_primary`
(`AdditiveA/TerminalDescent.lean:249`): the first conjunct of `A.large_clock_regime` (the
additive branch of the match covers `.additiveB`) says `(A.clockExpression 1).IsPrimary`; case on
`A.clockExpression 1`. -/
/-- The outer clock of a residual additive substitution is primary.
Source: `06-additive.tex:22–33,129–135`. -/
theorem additiveB_outer_primary {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    (A : PrimitiveFlagMap (.additiveB S C) D) : ∃ r, A.clockExpression 1 = .primary r := by
  obtain ⟨h1, -⟩ := A.large_clock_regime
  revert h1
  cases A.clockExpression 1 with
  | primary r => exact fun _ => ⟨r, rfl⟩
  | ordinary v => exact fun h1 => h1.elim

end Hilbert16.AdditiveB
