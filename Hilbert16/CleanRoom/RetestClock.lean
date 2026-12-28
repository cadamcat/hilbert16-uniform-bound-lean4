import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
/-! # Synchronization of the primitive and terminal clocks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E J : Endpoint source}
  {p : Retention E.first J} {s : ℕ → ℕ}

/-- The revalidation starts on the same cofinal indices of
the original free inputs as the completed calculation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:43–48`. -/
theorem Matched.common_tail (h : Matched (E := E) p s) (N : ℕ) :
    ∃ a b, N ≤ a ∧ N ≤ b ∧ J.index a = E.index b := by
  obtain ⟨_,u,v,hu,hv,agree⟩ := h
  exact ⟨u N, v N, hu.id_le N, hv.id_le N, (agree N).1⟩

theorem incompatible_parity (even : ∀ a, E.index a % 2 = 0)
    (odd : ∀ b, J.index b % 2 = 1) : ¬ Matched (E := E) p s := by
  intro h
  obtain ⟨a,b,_,_,eq⟩ := h.common_tail 0
  have mismatch := (odd a).symm.trans ((congrArg (· % 2) eq).trans (even b))
  exact Nat.one_ne_zero mismatch

#print axioms Matched.common_tail
#print axioms incompatible_parity

end Hilbert16.CleanRoom.Retention
