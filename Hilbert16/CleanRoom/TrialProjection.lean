import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrialBlock
/-! # The common projection at independent trial points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CommonInputs

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U W : Endpoint source} {extra l l' q : ℕ} (p : CommonInputs U W extra)

/-- The extra ordinary parameters only shift the earlier positions.
Varying the last unknown block therefore commutes with the common projection,
including at points off either root. Source lines `05-elimination.tex:319–332,425–435,528–564`. -/
theorem project_trialPoint (retained : p.retains) (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (x : Space (W.n + W.k)) (v : Space q) :
    p.project (W.trialPoint newSize x v) = U.trialPoint oldSize (p.project x) v := by
  have offset : l' = extra + l := by have := p.count; omega
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have same : (l' ≤ (p.ordinary j).val ∧ (p.ordinary j).val < l' + q) ↔
        (l ≤ j.val ∧ j.val < l + q) := by
      rw [offset, retained j]
      omega
    rw [CommonInputs.project, Fin.append_left]
    unfold Endpoint.trialPoint
    change (if h : l' ≤ (p.ordinary j).val ∧ (p.ordinary j).val < l' + q then
        v ⟨(p.ordinary j).val - l', by omega⟩ else x (Fin.castAdd W.k (p.ordinary j))) =
      (if h : l ≤ j.val ∧ j.val < l + q then
        v ⟨j.val - l, by omega⟩ else p.project x (Fin.castAdd U.k j))
    by_cases unknown : l ≤ j.val ∧ j.val < l + q
    · rw [dite_eq_left (same.mpr unknown), dite_eq_left unknown]
      congr 1
      apply Fin.ext
      change (p.ordinary j).val - l' = j.val - l
      rw [retained j, offset]
      omega
    · rw [dite_eq_right (fun h => unknown (same.mp h)), dite_eq_right unknown,
        CommonInputs.project, Fin.append_left]
  · rw [CommonInputs.project, Fin.append_right, W.trial_free, U.trial_free, CommonInputs.project, Fin.append_right]

#print axioms project_trialPoint

end Hilbert16.CleanRoom.CommonInputs
