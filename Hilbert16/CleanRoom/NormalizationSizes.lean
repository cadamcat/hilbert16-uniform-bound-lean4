import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Unit
/-! # Visibility and negligibility under leading normalization -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A nonnegative-order monomial is bounded by one on a tail.
The order-zero case is identically one.
Source: `02-flags.tex:17–49`, `05-elimination.tex:687–705`. -/
theorem monomial_eventually_le (P : RealPacketField T F n b) (A : PacketRegimeWitness P.core)
    {ν : Retest.FlagExponent m} (hn : 0 ≤ ν) :
    ∀ᶠ a in atTop, |P.monomial ν (A.point a)| ≤ 1 := by
  rcases hn.eq_or_lt with he | hp
  · have eq : exponentCoordinates m ν = 0 := by
      rw [← he, ← exponentOfCoordinates_zero m, exponentCoordinates_ofCoordinates]
    exact Eventually.of_forall fun a => by simp [RealPacketField.monomial, eq]
  · have decay := Hilbert16.EliminationCenterPackages.flag_monomial_tendsto_zero A.flag ν hp
    filter_upwards [decay.eventually (gt_mem_nhds zero_lt_one)] with a ha
    have eq : P.scale (A.point a) = A.flag.scale a := by
      funext i
      rw [RealPacketField.scale, dite_eq_left (A.admissible a)]
      exact (A.flag_scale a i).symm
    rw [RealPacketField.monomial, eq, abs_of_pos (Real.exp_pos _)]
    exact le_of_lt ha

namespace Endpoint

variable (X : Endpoint source) (i : Fin (X.d + 1)) (h : ¬ (X.slots i).core.tree.array.IsZero)

end Endpoint
end Hilbert16.CleanRoom
