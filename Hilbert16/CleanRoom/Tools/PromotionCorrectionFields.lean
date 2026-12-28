import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
import Hilbert16.CleanRoom.Tools.RegimeIndependentStore
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Transport
/-! # The calculated fields through the final anchor correction

The completed calculation may select and correct its anchors. Its
stored fields and flag are unchanged, so the positivity of a computed
normalization on the ordinary room survives the correction. Source:
`05-elimination.tex:319–332,383–401,439–493,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

variable {U V Z : Endpoint source}

/-- The full calculated field list is literally retained, with a
possibly different regime and history. -/
def SameCalculatedFields (U V : Endpoint source) : Prop :=
  ∃ (B : PacketRegimeWitness U.field.core) (H : StageHistory source U.slots B), H.endpoint = V

theorem SameCalculatedFields.refl (U : Endpoint source) : U.SameCalculatedFields U :=
  ⟨U.anchors,U.history,rfl⟩

theorem SameCalculatedFields.trans (uv : U.SameCalculatedFields V) (vz : V.SameCalculatedFields Z) :
    U.SameCalculatedFields Z := by
  obtain ⟨B,H,rfl⟩ := uv
  exact vz

private theorem move_not_anchor {a b : ℕ} {u : Space a} {v : Space b} (M : Move u v) :
    ¬ (M.instruction = .select ∨ M.instruction = .adjust) := by
  cases M <;> simp [Move.instruction]

theorem SameCalculatedFields.of_anchor_step {i : Instruction} (actual : ActualStep U V i)
    (step : i = .select ∨ i = .adjust) : U.SameCalculatedFields V := by
  cases actual with
  | absorb D f adm ok pos can => simp at step
  | move D M ok points => exact (move_not_anchor M step).elim
  | solve H idx reg ok s strict along => simp at step
  | narrow D O W cut points => simp at step
  | select D s strict => exact ⟨_,_,rfl⟩
  | adjust D offset small fixed ok => exact ⟨_,_,rfl⟩

theorem SameCalculatedFields.of_select (actual : ActualStep U V .select) : U.SameCalculatedFields V :=
  of_anchor_step actual (Or.inl rfl)

theorem SameCalculatedFields.of_adjust (actual : ActualStep U V .adjust) : U.SameCalculatedFields V :=
  of_anchor_step actual (Or.inr rfl)

/-- A new anchor regime selects the same positive calculated
quotient of the same fields. -/
theorem SameCalculatedFields.positive (same : U.SameCalculatedFields V)
    (f : U.Expression) (g : V.Expression) (eq : HEq f g)
    (ok : (U.history.packet f).isSome) (pos : ((U.history.packet f).get ok).Positive) :
    ∃ ok' : (V.history.packet g).isSome, ((V.history.packet g).get ok').Positive := by
  rcases U with ⟨TU, M, K, N, d, G, c, Y, A, H₀⟩
  obtain ⟨B,H,rfl⟩ := same
  obtain rfl := eq_of_heq eq
  have packet := PacketFormula.interpret_regime_irrel Y A B f
  have ok' : (H.packet f).isSome := by
    change (f.interpret Y B).isSome
    rw [← packet]
    exact ok
  refine ⟨ok',?_⟩
  change ((f.interpret Y B).get ok').Positive
  rw [Stage.interpreted_regime_irrel Y B A f ok' ok]
  exact pos

end Endpoint

namespace LiftRequest

variable {X I Y J D E O Z : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {W : Segment X I Z} {ρ : ℕ → ℝ} {pw : ℕ}

/-- The two actual final instructions preserve the full calculated
field list of the preceding lift. -/
theorem finalSelection.sameCalculatedFields (sel : R.finalSelection V W O ρ pw) (tail : E.Earlier Z) :
    E.SameCalculatedFields Z := by
  rcases sel.1 with same | changed
  · have eq : E.instructions = Z.instructions := by rw [← V.expands,← W.expands,same]
    have len : E.path.length = Z.path.length := by simpa only [Endpoint.instructions,List.length_map] using congrArg List.length eq
    have h := tail.atStep_length
    rw [len,Z.atStep_length] at h
    subst Z
    exact Endpoint.SameCalculatedFields.refl _
  · have eq : Z.instructions = E.instructions ++ [.select,.adjust] := by
      rw [← W.expands,← V.expands,changed,List.flatMap_append,List.append_assoc]
      rfl
    let j := E.path.length
    have len : Z.path.length = j+2 := by
      have h := congrArg List.length eq
      simpa only [j,Endpoint.instructions,List.length_map,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using h
    have ei : E.instructions.length = j := by rw [Endpoint.instructions,List.length_map]
    have one : Z.instructions[j]? = some .select := by
      rw [eq,List.getElem?_append_right (by omega),ei,Nat.sub_self]; rfl
    have two : Z.instructions[j+1]? = some .adjust := by
      rw [eq,List.getElem?_append_right (by omega),ei,show j+1-j = 1 by omega]; rfl
    have a := Z.each_actual j .select one
    have c := Z.each_actual (j+1) .adjust two
    rw [show j = E.path.length from rfl,tail.atStep_length] at a
    rw [show j+1+1 = Z.path.length by omega,Z.atStep_length] at c
    exact (Endpoint.SameCalculatedFields.of_select a).trans (Endpoint.SameCalculatedFields.of_adjust c)

end LiftRequest

#print axioms Endpoint.SameCalculatedFields.positive
#print axioms LiftRequest.finalSelection.sameCalculatedFields

end Hilbert16.CleanRoom
