import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargedJets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CollectedNames
import Hilbert16.CleanRoom.CollectedStores
import Hilbert16.CleanRoom.CollectedTaylor
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.OpeningSlots
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # The stores made from the opening through the lifted equations

All new scalar instructions have bounded monomials or paid divisors
in their syntax, except for the prescribed width. That expression
is read in the original slots even after insertion of the Taylor list.
Source: `05-elimination.tex:254–281,283–317,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

abbrev produced (R : LiftRequest X I L) (i : Instruction) := R.replayStore i

def generated (R : LiftRequest X I L) (E : Endpoint source) : Prop :=
  ∀ i ∈ E.instructions.drop I.instructions.length, R.produced i

theorem generated.append (prev : R.generated E) (h : I.Earlier E)
    {xs : List Instruction} (next : Z.instructions = E.instructions ++ xs)
    (paid : ∀ i ∈ xs, R.coveredInstruction i) : R.generated Z := by
  have le : I.instructions.length ≤ E.instructions.length := by
    rw [← h.instructions_eq, List.length_take]
    exact min_le_right _ _
  intro i hi
  rw [next, List.drop_append_of_le_length le] at hi
  exact (List.mem_append.mp hi).elim (prev i) (fun seen => .inl (paid i seen))

theorem generated.no_store (prev : R.generated E) (h : I.Earlier E)
    (step : E.Earlier Z) (same : Z.d = E.d) : R.generated Z := by
  have split : Z.instructions = E.instructions ++ Z.instructions.drop E.instructions.length := by
    conv => lhs; rw [← List.take_append_drop E.instructions.length Z.instructions]
    rw [show E.instructions.length = E.path.length from List.length_map _, step.instructions_eq]
  refine prev.append h split ?_
  intro i hi
  obtain ⟨j, atj⟩ := List.mem_iff_getElem?.mp hi
  rw [List.getElem?_drop] at atj
  have lt := (List.getElem?_eq_some_iff.mp atj).choose
  rw [show Z.instructions.length = Z.path.length from List.length_map _] at lt
  have low := (step.atStep_after (Nat.le_add_right _ _) lt.le).d_le
  have high := (Z.atStep_earlier (E.instructions.length + j + 1)).d_le
  cases i with
  | absorb f =>
    have inc := (Z.each_write _ _ atj _ rfl).2.1
    omega
  | _ => trivial

private theorem produced.width {d l : ℕ} (w : Width d l I.m I.k)
    (hd : d = I.d + 1) (hl : l = I.n) (eq : HEq R.width w) (extra : ℕ) :
    R.produced (.absorb (w.formula.map (Fin.castAdd extra) id id id)) := by
  subst d l
  exact .inr (.inl ⟨extra, by rw [eq_of_heq eq]⟩)

private theorem prescribed_order {d l : ℕ} (w : Width d l I.m I.k)
    (hd : d = I.d + 1) (hl : l = I.n) (eq : HEq R.width w) : R.coveredOrder w.exponent := by
  subst d l
  rw [← eq_of_heq eq]
  exact coveredOrder.seed (by simp [seedList]) (admissibleOrder.whole R.width.strict.le)

private theorem produced.substitution (R : LiftRequest X I L) (extra : ℕ)
    {perm : List (Change I.m I.k)} (reorder : R.mode.reorder perm) :
    ∀ q ∈ (R.mode.withStored extra :: perm).flatMap Change.instructions, R.produced q := by
  have prescribed := R.prescribed
  cases h : R.mode with
  | thickness a u t =>
    rw [h] at prescribed reorder
    obtain ⟨hd, hn, _, hw⟩ := prescribed
    obtain ⟨B, _, _, rfl⟩ := reorder
    intro q hq
    simp only [List.flatMap_cons, List.flatMap_nil, Transverse.withStored, Change.instructions,
      Replacement.thickness, Replacement.withFresh, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact produced.width t.width hd hn hw extra
    · exact .inl trivial
    · exact .inl trivial
    · exact .inl coveredFormula.width_equation
    · exact .inl trivial
    · exact .inl trivial
  | promotion d a p ξ =>
    rw [h] at prescribed reorder
    change perm = [] at reorder
    subst perm
    intro q hq
    simp only [List.flatMap_cons, List.flatMap_nil, Transverse.withStored, Change.instructions,
      Replacement.promotion, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have paid := prescribed_order (R := R) (p.width (d := d)) prescribed.1
        prescribed.2.1 prescribed.2.2.2
      exact .inl (coveredFormula.mul .logUnit (.monomial paid))
    · exact .inl (coveredFormula.diff .ordinary (.mul .const .base))
    · exact .inl trivial

theorem generated.opening {V : Segment X I E} {depth cnt : ℕ}
    {extra perm : List (Change I.m I.k)} (reorder : R.mode.reorder perm)
    (stores : ∀ c ∈ extra, c.Auxiliary)
    (changes : V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra ++ [Change.select] ++
        R.mode.withStored cnt :: perm ++ [.select, .adjust]) : R.generated E := by
  intro i hi
  rw [← V.expands, List.drop_left, changes] at hi
  simp only [List.flatMap_append, List.mem_append, or_assoc] at hi
  rcases hi with rev | more | first | main | last
  · exact .inl (R.covered_reverse_block depth i rev)
  · obtain ⟨c, hc, seen⟩ := List.mem_flatMap.mp more
    cases stores c hc with
    | ordinary j =>
      obtain rfl := List.mem_singleton.mp seen
      exact .inl coveredFormula.ordinary
    | reverse γ pos j dep =>
      obtain rfl := List.mem_singleton.mp seen
      exact .inr (.inr ⟨_, _, _, _, _, rfl, PacketFormula.wholeSum.reverse_monomial γ pos j dep⟩)
  · obtain rfl := List.mem_singleton.mp first
    exact .inl trivial
  · exact produced.substitution R cnt reorder i main
  · rcases List.mem_cons.mp last with rfl | h
    · exact .inl trivial
    obtain rfl := List.mem_singleton.mp h
    exact .inl trivial

#print axioms generated.append
#print axioms generated.no_store
#print axioms generated.opening

end Hilbert16.CleanRoom.LiftRequest
