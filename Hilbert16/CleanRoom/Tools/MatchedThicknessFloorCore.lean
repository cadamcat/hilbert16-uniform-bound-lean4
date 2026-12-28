import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The matched floor of a completed ordinary coordinate

Choose the extension on the exact completed clock. A suffix consisting
of ordinary changes without corrections introduces no new corrected
primitive inputs. The chosen extension therefore uses the same fixed
references as the completed block.
Source: `05-elimination.tex:636–649,710–729,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

theorem first_atStep_zero (E : Endpoint source) : E.first = E.atStep 0 := by
  cases h : E.path <;> simp [Endpoint.first,Endpoint.atStep,h]

theorem Earlier.same_first {D E : Endpoint source} (h : D.Earlier E) : E.first = D.first := by
  rw [first_atStep_zero, first_atStep_zero, h.atStep_le (Nat.zero_le _)]

theorem Earlier.path_length_le {D E : Endpoint source} (h : D.Earlier E) : D.path.length ≤ E.path.length := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · rfl
  · exact (E.ordered.length_before hp).le

/-- A point correction in a later history belongs to the old history
when its continuation contains no adjustment instruction. -/
theorem Earlier.adjust_before {D E C : Endpoint source} (h : D.Earlier E)
    (later : C.Earlier E) (noAdjust : Instruction.adjust ∉ E.instructions.drop D.instructions.length)
    (last : C.path.getLast?.map Position.instruction = some .adjust) : C.Earlier D := by
  by_cases le : C.path.length ≤ D.path.length
  · have prior := E.atStep_mono le h.path_length_le
    rwa [later.atStep_length,h.atStep_length] at prior
  · let j := C.path.length - 1
    have hj : D.path.length ≤ j := by dsimp [j]; omega
    have hj' : j < C.path.length := by dsimp [j]; omega
    have eq : C.instructions[j]? = some .adjust := by
      rw [Endpoint.instructions, List.getElem?_map, ← List.getLast?_eq_getElem?]
      exact last
    have e : E.instructions[j]? = some .adjust := by
      rw [← later.instructions_eq, List.getElem?_take_of_lt hj'] at eq
      exact eq
    have step : (E.instructions.drop D.instructions.length)[j - D.instructions.length]? = some .adjust := by
      rw [List.getElem?_drop]
      have len : D.instructions.length = D.path.length := List.length_map _
      rw [show D.instructions.length + (j - D.instructions.length) = j from by omega]
      exact e
    exact (noAdjust (List.mem_of_getElem? step)).elim

end Endpoint

namespace FloorPlan

/-- A corrected-input receipt with the primitive endpoint named
explicitly, so it can be transported between two continuations of
that same primitive history. -/
def correctedFrom (K V Y : Endpoint source) (g : Retention K Y) (v t : ℕ → ℕ) : Prop :=
  ∀ (C : Endpoint source) (start : K.Earlier C) (later : C.Earlier V),
    C.path.getLast?.map Position.instruction = some .adjust →
    ∃ y : ℕ → Space (Y.n + Y.k),
      (∀ a, g.project (y a) = K.inputAt C start
        (C.anchors.point (C.indexAt V later (v a)))) ∧
      (∀ a i, i ∉ range g.position → y a i = Y.anchors.point (t a) i) ∧
      RegimeAt Y.field.core y ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
        ∀ x, dist (Y.field.ordinaryInput x) Y.b < r →
          dist (Y.field.freeInput x) (Y.field.freeInput (y a)) < ε →
          x ∈ Y.field.core.realDomain ∧ g.project x ∈ K.field.core.realDomain ∧
          Y.input x = K.input (g.project x) ∧ g.matchesAt x

theorem correctedFrom.transport {K V E Y : Endpoint source}
    {g : Retention K Y} {v t u : ℕ → ℕ}
    (old : correctedFrom K E Y g u t)
    (prev : ∀ (C : Endpoint source), C.Earlier V → C.path.getLast?.map Position.instruction = some .adjust → C.Earlier E)
    (clock : ∀ (C : Endpoint source) (hV : C.Earlier V) (hE : C.Earlier E),
      C.indexAt V hV ∘ v = C.indexAt E hE ∘ u) : correctedFrom K V Y g v t := by
  intro C start later last
  have p := prev C later last
  obtain ⟨y,proj,add,reg,r,pos,near⟩ := old C start p last
  refine ⟨y,fun a => ?_,add,reg,r,pos,near⟩
  have same := congrFun (clock C later p) a
  exact (proj a).trans (congrArg (fun q => K.inputAt C start (C.anchors.point q)) same.symm)

/-- Regard the very same saturated extension of a selected sequence
as an extension of the original sequence. All added data and the
numerical width are unchanged. -/
def overSelection (X : Endpoint source) (u : ℕ → ℕ) (hu : StrictMono u)
    (R : FloorPlan (X.select u hu)) : FloorPlan X where
  extension := overOriginal (G := packetOrdinaryFlag X.field.core X.anchors)
    (u := u) (hu := hu) R.extension
  free := R.free
  preserves := R.preserves
  ordinary := R.ordinary
  retained := R.retained
  centered := R.centered
  exponent := R.exponent
  strict := R.strict
  remainder := R.remainder

theorem overSelection_remainder (X : Endpoint source) (u : ℕ → ℕ) (hu : StrictMono u)
    (Q : FloorPlan (X.select u hu)) :
    (overSelection X u hu Q).remainder = Q.remainder := rfl

theorem overSelection_exponent (X : Endpoint source) (u : ℕ → ℕ) (hu : StrictMono u)
    (Q : FloorPlan (X.select u hu)) :
    (overSelection X u hu Q).exponent = Q.exponent := rfl

theorem overSelection_flag (X : Endpoint source) (u : ℕ → ℕ) (hu : StrictMono u)
    (Q : FloorPlan (X.select u hu)) :
    (overSelection X u hu Q).extension.flag = Q.extension.flag := rfl

/-- Only the clock of the extension changes. -/
theorem overSelection_subsequence (X : Endpoint source) (u : ℕ → ℕ) (hu : StrictMono u)
    (Q : FloorPlan (X.select u hu)) :
    (overSelection X u hu Q).extension.subsequence = u ∘ Q.extension.subsequence := rfl

#print axioms Endpoint.Earlier.adjust_before
#print axioms correctedFrom.transport
#print axioms overSelection_remainder
#print axioms overSelection_exponent
#print axioms overSelection_flag
#print axioms overSelection_subsequence

end FloorPlan
end Hilbert16.CleanRoom
