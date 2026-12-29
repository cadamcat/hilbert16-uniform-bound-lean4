import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.NormalizationSizes
/-! # The normalization at a unit exit is moderate -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem strict_monomial_decay (P : RealPacketField T F n b) (A : PacketRegimeWitness P.core)
    {ν : Retest.FlagExponent m} (hn : 0 < ν) :
    Tendsto (P.monomial ν ∘ A.point) atTop (𝓝 0) := by
  refine (Hilbert16.EliminationCenterPackages.flag_monomial_tendsto_zero A.flag ν hn).congr ?_
  intro a
  have eq : P.scale (A.point a) = A.flag.scale a := by
    funext j
    rw [RealPacketField.scale, dite_eq_left (A.admissible a)]
    exact (A.flag_scale a j).symm
  rw [Function.comp_apply, RealPacketField.monomial, eq]

namespace Endpoint

variable (X : Endpoint source) (i : Fin (X.d + 1))

end Endpoint
end Hilbert16.CleanRoom
