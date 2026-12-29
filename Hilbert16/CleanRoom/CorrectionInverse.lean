import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticZeroCoefficient
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.OrdinaryBox
/-! # The inverse of a relative Taylor unit

Evaluate the regular inverse at the computed unit. Its real
values are bounded on an ordinary neighborhood and its argument
has limiting germ one. The inverse therefore has constant
coefficient one on each determination.
Source: `04-calculus.tex:197–209,245–285,607–652`,
`05-elimination.tex:295–317,451–462`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Z : Endpoint source}
  {f : PacketFormula (Z.d + 1) Z.n Z.m Z.k}

def PacketFormula.unitInverse (g : PacketFormula d n m k) : PacketFormula d n m k :=
  .analytic 1 (fun t => (t 0)⁻¹) {t | t 0 ≠ 0} (fun _ => g)

theorem PacketFormula.eval_unitInverse (g : PacketFormula d n m k)
    (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m) (x : Space (n + k)) :
    g.unitInverse.eval base scale x = (g.eval base scale x)⁻¹ := by
  simp only [unitInverse, eval, ← Complex.ofReal_inv, Complex.ofReal_re]

end Hilbert16.CleanRoom
