import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

/-!
# `PolynomialPacket`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace PacketPolynomial

end PacketPolynomial

/-- The finite polynomial has actual raw functions, full differentiated
estimates, exactly the stated finite formal algebra, and the original
independent free domain.
Source: 04-calculus.tex:245–313. -/
structure PolynomialPacket {s : ℕ} {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) where
  core : PacketCore Tag F n b
  data : PacketData core
  path_supply : PacketPathSupply core data
  evaluationMap : PreparedPacketEvaluationMap C core
  free_domain : core.freeDomain = C.freeDomain
  actual : PacketCentralOperation A core p.eval
  formal : ∀ sign, (core.tree.array sign).toHahnSeries =
    p.series (fun i => (A.core i).tree.array sign)
