import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticStores
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BoundarySites
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OpeningWidthSites
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ShiftStore
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessTuples
import Hilbert16.CleanRoom.WidthTuples
/-! # The argument lists of the two opening changes

The reverse block and auxiliary stores are arithmetic. The
first structural change has precisely the arguments of the
fixed width, read on its original chart. The permutation
immediately afterwards contributes no analytic argument.
Source: `05-elimination.tex:233–245,254–281,408–423,660–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r l d j : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E}

theorem Segment.width_at_thickness {w : StageWidth I}
    {a : Space l} {u : Space 1} {t : ThicknessFloor d l I.m I.k}
    (link : (Transverse.thickness (e := e) a u t).matchesWidth I w)
    (shift : I.shiftedWidth (V.stage (j + 1)) w j)
    (get : V.changes[j + 1]? = some ((Transverse.thickness (e := e) a u t).withStored j)) :
    ((V.inside (j + 1)).flatMap Position.sites).filterMap AnalyticSite.profile =
      I.argumentList w.unit := by
  obtain ⟨hd, hn, _, same⟩ := link
  obtain ⟨count, ord, flag, free, v, eq, _, args⟩ := shift
  let floor : ThicknessFloor (d + j) l I.m I.k := ⟨t.width.shift j, t.power, t.positive⟩
  have pair : HEq v floor.width :=
    eq.trans (Width.shift_heq hd.symm hn.symm rfl rfl w t.width same j)
  have read : Instruction.absorb v.formula = .absorb floor.width.formula :=
    Width.instruction_eq (count.trans (congrArg (· + j) hd.symm)) (ord.trans hn.symm) flag free pair
  exact (Segment.width_profiles (a := a) (u := u) (t := floor) get rfl v read).trans args

set_option maxHeartbeats 2600000 in
theorem LiftRequest.orderedThrough.initial_sites (calculus : Packages.FormulaPacketClosure source)
    (history : R.orderedThrough V C.changes.length) (thick : R.mode.fresh = 1) :
    AnalyticSite.signatures (V.sites 0) (I.argumentList R.width.unit) ∧
    AnalyticSite.signatures (V.sites 1) [] := by
  obtain ⟨_, _, depth, extra, perm, rest, _, reorder, stores, changes, _⟩ := history
  let xs := reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra
  have pre (c) (hc : c ∈ xs) :
      (∃ (d l : ℕ) (f : PacketFormula d l I.m I.k), c = .store f) ∧
        ∀ i ∈ c.instructions, i.arithmetic := by
    rcases List.mem_append.mp hc with left | right
    · refine ⟨?_, reverse_block_arithmetic _ _ _ _ _ c left⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp left
      exact ⟨_, _, _, rfl⟩
    exact ⟨(stores _ right).isStore, (stores _ right).arithmetic⟩
  have absent : xs.filterMap Change.shape = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    intro z hz
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hz
    obtain ⟨_, _, _, rfl⟩ := (pre c hc).1
    cases eq
  have link := R.prescribed
  cases mode : R.mode with
  | promotion => rw [mode] at thick; cases thick
  | thickness a u floor =>
    rw [mode] at reorder changes link
    obtain ⟨A, _, _, rfl⟩ := reorder
    let first := (Transverse.thickness (e := e) a u floor).withStored xs.length
    let second : Change I.m I.k := .affine (Fin.append a u) (Fin.cons (u 0) a) A
    have split : V.changes = xs ++ .select :: first :: second :: ([.select, .adjust] ++ rest) := by
      rw [changes]
      simp only [first, xs, reverseBlock, List.length_append, List.length_ofFn,
        second, List.append_assoc, List.cons_append, List.nil_append]
    have start : V.structuralIndex (xs.length + 1) = 0 := by
      have split' : V.changes = (xs ++ [.select]) ++ first :: second :: ([.select, .adjust] ++ rest) := by
        simp only [split, List.append_assoc, List.cons_append, List.nil_append]
      have count : (xs ++ [Change.select]).length = xs.length + 1 := by simp
      rw [Segment.structuralIndex, ← count, split', List.take_left, List.filterMap_append, absent]
      rfl
    have atFirst : V.changes[xs.length + 1]? = some first := by
      rw [split, List.getElem?_append_right (Nat.le_succ _),
        show xs.length.succ - xs.length = 1 by omega]
      rfl
    have atNext : V.changes[xs.length + 1 + 1]? = some second := by
      rw [split, List.getElem?_append_right (by omega : xs.length ≤ xs.length + 1 + 1),
        show xs.length + 1 + 1 - xs.length = 2 by omega]
      rfl
    have middle := V.structuralIndex_succ atFirst rfl
    rw [start, Nat.zero_add] at middle
    constructor
    · rw [← start]
      apply Segment.signatures_at_change_of_sites (V.admitted_sites_of_calculus calculus) atFirst rfl
      · intro i hi _ d hd
        rw [split] at hd
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
        · rw [List.getElem?_append_left lt] at hd
          exact (pre d (List.mem_of_getElem? hd)).2
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hd
        obtain rfl : Change.select = d := Option.some.inj hd
        simp [Change.instructions, Instruction.arithmetic]
      · have shift := Segment.width_at_opening calculus R.regular split (fun _ h => (pre _ h).1)
        exact Segment.width_at_thickness link shift atFirst
    · rw [← middle]
      apply Segment.signatures_at_change_of_sites (V.admitted_sites_of_calculus calculus) atNext rfl
      · intro i hi eq
        have le := (V.boundaries_mono (Nat.le_of_lt_succ hi)).2
        omega
      · rw [Segment.no_sites_of_arithmetic atNext (by simp [second, Change.instructions,
          Instruction.arithmetic])]
        rfl

#print axioms Segment.width_at_thickness
#print axioms LiftRequest.orderedThrough.initial_sites

end Hilbert16.CleanRoom
