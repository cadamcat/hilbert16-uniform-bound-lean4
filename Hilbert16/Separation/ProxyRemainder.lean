import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.ProxyIdentities
/-!
The actual analytic triangular remainder is uniformly bounded on a
common forward tail. Cauchy estimates therefore apply on every admitted
disk, with its real start margin retained explicitly.
Source: §3, lines 321–433 and 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The analytic remainder after removing the strict later triangular sum. -/
noncomputable def proxyTriangularRemainder (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (z : ℂ) : ℂ :=
  B.logarithm i r z -
    ∑ l ∈ Finset.univ.filter (r < ·), (F.coefficient r l : ℂ) * B.scale i l z

end Hilbert16.Separation
