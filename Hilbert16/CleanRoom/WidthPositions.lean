import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RegularPositions
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # The width at the first store of a replacement

Its monomial and its multiplier are determined by the
store. The width charge is made in the flag at the start
of the segment, and transported to the position of the
store by the same identification as its other operands.
Source: `05-elimination.tex:51–66,254–269,283–308,345–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d m' n' k' d' : ℕ}

theorem Instruction.width_slot {f : PacketFormula d n m k}
    {g : PacketFormula d' n' m' k'}
    (same : Instruction.absorb f = .absorb g) (l power : ℕ) :
    d = d' ∧ Instruction.absorb (Replacement.widthEquation d l m k power) =
      Instruction.absorb (Replacement.widthEquation d' l m' k' power) := by
  cases same
  exact ⟨rfl, rfl⟩

private theorem indices {f : PacketFormula d n m k} {g : PacketFormula d' n' m' k'}
    {w : Width d n m k} {v : Width d' n' m' k'}
    (same : Instruction.absorb f = .absorb g) (eq : HEq w v) :
    Instruction.absorb w.formula = .absorb v.formula ∧ HEq w.exponent v.exponent := by
  cases same
  obtain rfl := eq_of_heq eq
  exact ⟨rfl, HEq.rfl⟩

private theorem factor_eq {f g : PacketFormula d n m k} {γ ν : Space m}
    (eq : Instruction.absorb (f.mul (.monomial γ)) = .absorb (g.mul (.monomial ν))) :
    γ = ν ∧ f = g := by
  have inj (a b : PacketFormula d n m k) (h : Instruction.absorb a = .absorb b) :
      a = b := by cases h; rfl
  obtain ⟨a, b⟩ := PacketFormula.mul.inj (inj _ _ eq)
  exact ⟨PacketFormula.monomial.inj b, a⟩

private theorem exponent_cast {γ : Space m} {ν : Space m'} (eq : HEq γ ν) (hm : m = m') :
    γ ∘ Fin.cast hm.symm = ν := by
  subst m'
  exact eq_of_heq eq

theorem Change.cast_width {l : ℕ} (hm : m = m') (hk : k = k')
    (b : Space l) (u : Space 1) (t : ThicknessFloor d l m k) :
    ∃ γ : Space m', HEq γ t.width.exponent ∧
      ((Change.thickness b u t).cast hm hk).shape = some (.thickness b u γ t.power) ∧
      ((Change.thickness b u t).cast hm hk).instructions.head? =
        some (.absorb t.width.formula) ∧
      ¬ ((Change.thickness b u t).cast hm hk).Structural := by
  subst m' k'
  exact ⟨_, HEq.rfl, rfl, rfl, fun h => h⟩

variable {T : Type} {t j : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Y J D U : Endpoint source}
  {C : Segment Y J D} {c : Change J.m J.k} {q : Position source (D.n + D.k)}
  {v : Width d n' J.m J.k}

theorem Change.factor_unique (w : StageWidth U)
    (first : c.instructions.head? = some (.absorb w.formula))
    {γ : Space U.m} {g : U.Expression} (fact : c.factor U γ g) :
    γ = w.exponent ∧ g = w.unit :=
  factor_eq (Option.some.inj (fact.1.symm.trans first))

theorem Change.factor_of_width (c : Change m' k') (w : StageWidth U)
    (first : c.instructions.head? = some (.absorb w.formula)) (active : ¬ c.Structural) :
    c.factor U w.exponent w.unit := by
  refine ⟨first, ?_⟩
  cases c <;> first | exact True.intro | exact False.elim (active trivial)

theorem Segment.width_at_position (hc : C.changes[t]? = some c)
    (mem : q ∈ C.interval j) (before : q.before = C.stage t)
    (read : q.instruction = .absorb v.formula)
    (cost : v.exponent ∈ Factors.widthCosts J.F c)
    (reg : ∃ w : StageWidth (C.stage t), HEq w v ∧ w.Regular (C.stage t)) :
    ∃ w : StageWidth q.before, w.Regular q.before ∧
      q.instruction = .absorb w.formula ∧ HEq w.exponent v.exponent ∧
      w.exponent ∘ Fin.cast (Segment.interval_path mem).2.2.current.choose.symm ∈
        Factors.inventory J.F J.instructions C.changes := by
  rw [← before] at reg
  obtain ⟨w, hw, ok⟩ := reg
  have write : q.instruction.writesSlot = some d := by rw [read]; rfl
  obtain ⟨_, _, f, eq, _⟩ := D.write_at_position q (Segment.interval_path mem).1 d write
  obtain ⟨store, same⟩ := indices (eq.symm.trans read) hw
  refine ⟨w, ok, read.trans store.symm, same, ?_⟩
  rw [exponent_cast same (Segment.interval_path mem).2.2.current.choose]
  exact Factors.width_mem_inventory _ _ (List.mem_of_getElem? hc) cost

theorem Segment.valid_floor (V : Segment X I E) {l : ℕ} (b : Space l) (u : Space 1)
    (floor : ThicknessFloor d l E.m E.k) (w : StageWidth E)
    (link : HEq w floor.width) (reg : w.Regular E) :
    V.validChange V.changes.length
      ((Change.thickness b u floor).cast V.sameFlag.symm V.sameFree.symm) := by
  obtain ⟨t', eq, same⟩ := Change.cast_thickness V.sameFlag.symm V.sameFree.symm b u floor
  rw [eq]
  simp only [validChange]
  rw [V.stage_last]
  exact ⟨w, link.trans (ThicknessFloor.width_heq V.sameFlag.symm V.sameFree.symm same), reg⟩

#print axioms Instruction.width_slot
#print axioms Change.cast_width
#print axioms Change.factor_unique
#print axioms Change.factor_of_width
#print axioms Segment.width_at_position
#print axioms Segment.valid_floor

end Hilbert16.CleanRoom
