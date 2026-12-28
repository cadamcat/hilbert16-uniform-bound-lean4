import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The retained numerical reference tuple of a saturation

The ordinary part and all retained free logarithms are exactly the
original reference values on the selected flag subsequence.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount)

/-- The selected saturation's entire independent reference tuple
projects to the original packet anchor on the exact selected clock. -/
theorem project_reference (preserve : ∀ i, S.oldNode (F.freeNode i) = S.signature.freeNode (free i))
    (a : ℕ) : project S free (point S a) = A.point (S.subsequence a) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    simp only [project,point,Fin.append_left]
    exact S.retained_values a j
  | right j =>
    simp only [project,point,Fin.append_right]
    rw [← preserve,S.old_scale]
    change A.flag.scale (S.subsequence a) (F.freeNode j) = _
    rw [A.flag_scale]
    exact packet_real_free_scale _ (A.admissible _) j

#print axioms project_reference

end Hilbert16.CleanRoom.Refinement
