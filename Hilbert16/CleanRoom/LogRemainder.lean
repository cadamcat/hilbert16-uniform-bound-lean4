import Hilbert16.CleanRoom.PlanValues
/-! # The bounded analytic factor of a numerical floor -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem PacketFormula.bounded_ordinary {v : Space n → ℝ} (cont : ContinuousAt v b)
    (x : ℕ → Space (n + k)) :
    BoundedNear x b (fun y => v (packetOrdinaryInput y)) := by
  let L := |v b| + 1
  have large := cont.abs.eventually (gt_mem_nhds (show |v b| < L by unfold L; linarith))
  obtain ⟨r, hr, cover⟩ := Metric.mem_nhds_iff.mp large
  refine ⟨r, L, hr, add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos,
    Eventually.of_forall ?_⟩
  intro a t ht
  have ht' : |v t| < L := cover ht
  have eq : packetOrdinaryInput (Fin.append t (fun j => x a (Fin.natAdd n j))) = t := by
    funext j
    exact Fin.append_left _ _ _
  exact (congrArg (fun y => |v y|) eq).trans_le ht'.le

variable (J : Endpoint source)

end Hilbert16.CleanRoom
