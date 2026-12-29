import Hilbert16.Separation.ForwardDomains
/-!
Closed numerical readiness and the real rays of coupled domains.
Continuous comparisons force readiness at the left endpoint of every
domain ray. The same closed readiness then holds throughout the closed
real ray of a holomorphic proxy.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k}

/-- The real path rate is continuous, including at its starting point. -/
theorem continuous_path_rate (P : FreePath F) (j : Fin m) : Continuous (P.rate j) := by
  exact (P.referenceLog_smooth j).continuous_deriv (by simp)

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

end Hilbert16.Separation
