import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessAssembly
import Hilbert16.CleanRoom.ThicknessPermutation
/-! # Deleting the thickness parameter from independent inputs

The lower input and all exogenous variables form the independent
input of the center chart. The norm on the whole block is bounded
by the maximum of this projection and the one omitted coordinate.
Source: `05-elimination.tex:233–245,319–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {V : Segment X I E} {M : Layout V e r}

def dropPosition (j : Fin (Y.n + e)) : Fin (X.n + e) :=
  Fin.addCases (fun l => Fin.castAdd e (Fin.cast R.center.1.symm l.castSucc))
    (fun l => Fin.natAdd X.n l) j

def dropParameter : Space (X.n + e) →L[ℝ] Space (Y.n + e) :=
  coordinateSelector (𝕜 := ℝ) R.dropPosition

theorem dropParameter_apply (x : Space (X.n + e)) :
    R.dropParameter x = Fin.append (R.lowerVariables x) (unknownBlock x) := by
  funext j
  induction j using Fin.addCases <;>
    simp [dropParameter, dropPosition, lowerVariables, unknownBlock]

theorem norm_split (x : Space (X.n + e)) :
    ‖x‖ ≤ max ‖R.dropParameter x‖ |R.parameter x| := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr fun j => ?_
  induction j using Fin.addCases with
  | left j =>
    obtain ⟨l, rfl⟩ := (finCongr R.center.1.symm).surjective j
    induction l using Fin.lastCases with
    | last =>
      rw [Real.norm_eq_abs]
      exact le_max_right _ _
    | cast l =>
      have bound := norm_le_pi_norm (R.dropParameter x) (Fin.castAdd e l)
      rw [R.dropParameter_apply, Fin.append_left] at bound
      exact bound.trans (by rw [R.dropParameter_apply]; exact le_max_left _ _)
  | right j =>
    have bound := norm_le_pi_norm (R.dropParameter x) (Fin.natAdd Y.n j)
    rw [R.dropParameter_apply, Fin.append_right] at bound
    exact bound.trans (by rw [R.dropParameter_apply]; exact le_max_left _ _)

theorem project_assemble (thick : R.mode.fresh = 1) (p : CommonInputs D E R.mode.fresh)
    (keep : p.retains) (perm : M.perm = thicknessOrder thick p)
    (clock : V.clock = R.clock) {time : ℕ → ℕ}
    (idx : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (i : ℕ) (x : Space (X.n + e)) :
    p.project (M.assemble i x) = L.assemble (time i) (R.dropParameter x) := by
  have eq := thickness_assemble thick keep perm clock idx i
    (R.lowerVariables x) (R.parameter x) (unknownBlock x)
  rw [R.withParameter_recovers] at eq
  rwa [R.dropParameter_apply]

theorem square_position_drop (retain : V.retention = R.retention)
    (extra : ∀ j, M.exogenous j = R.ambientSlot (L.exogenous j)) (j : Fin (Y.n + e)) :
    M.squarePosition (R.dropPosition j) = R.ambientSlot (L.squarePosition j) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Layout.squarePosition, dropPosition, Fin.addCases_left, ambientSlot, retain]
    exact congrArg (Fin.castAdd I.k) (Fin.ext (R.lower_inputs j))
  | right j =>
    simp only [Layout.squarePosition, dropPosition, Fin.addCases_right, extra]

#print axioms dropParameter_apply
#print axioms norm_split
#print axioms project_assemble
#print axioms square_position_drop

end Hilbert16.CleanRoom.LiftRequest
