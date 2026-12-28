import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.UnchangedSteps
/-! # Exact inputs throughout ordinary selections and corrections

The fields may change their anchor regime by a selection and an
ordinary correction. The actual preceding and final input maps
remain the same on the whole independent chart.
Source: `05-elimination.tex:319–332,383–401,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U E : Endpoint source}

/-- Read the common independent inputs directly along the actual
suffix, whichever anchors the unchanged steps select. -/
theorem Earlier.sameInputs_of_unchanged (h : U.Earlier E) (tail : List Instruction)
    (steps : E.instructions = U.instructions ++ tail) (all : ∀ i ∈ tail, i.keepsInputs) : U.SameInputs E := by
  have length : E.path.length = U.path.length + tail.length := by
    simpa only [Endpoint.instructions,List.length_map,List.length_append] using congrArg List.length steps
  have read (j : ℕ) (hj : j < tail.length) : E.instructions[U.path.length+j]? = some tail[j] := by
    rw [steps,List.getElem?_append_right (by simp [Endpoint.instructions])]
    rw [show U.path.length+j-U.instructions.length = j by simp [Endpoint.instructions]]
    exact List.getElem?_eq_getElem hj
  have keep (j : ℕ) (hj : j ≤ tail.length) : U.SameInputs (E.atStep (U.path.length+j)) := by
    induction j with
    | zero =>
      rw [add_zero,h.atStep_length]
      exact SameInputs.refl _
    | succ j ih =>
      have next := E.each_unchanged (U.path.length+j) tail[j] (read j (by omega)) (all _ (List.getElem_mem (by omega)))
      exact (ih (by omega)).trans next
  simpa only [← length,E.atStep_length] using keep tail.length le_rfl

end Hilbert16.CleanRoom.Endpoint

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E O Z : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {W : Segment X I Z} {ρ : ℕ → ℝ}

/-- The final correction retains the whole independent input map
of the completed ordinary calculation. -/
theorem finalSelection.sameInputs (sel : R.finalSelection V W O ρ pw) (tail : E.Earlier Z) : E.SameInputs Z := by
  rcases sel.1 with same | changed
  · have eq : E.instructions = Z.instructions := by rw [← V.expands,← W.expands,same]
    exact tail.sameInputs_of_unchanged [] (by simpa using eq.symm) (by simp)
  · have eq : Z.instructions = E.instructions ++ [.select,.adjust] := by
      rw [← W.expands,← V.expands,changed,List.flatMap_append,List.append_assoc]
      rfl
    apply tail.sameInputs_of_unchanged _ eq
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl <;> trivial

#print axioms Endpoint.Earlier.sameInputs_of_unchanged
#print axioms finalSelection.sameInputs

end Hilbert16.CleanRoom.LiftRequest
