import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # The factors of an actual direct segment

The monomial charges of a segment are its structural widths and the
collected terms of its actual formula stores. At each store the previous
monomial names are read from that very history. A bound for the literal
factors and the structural widths therefore pays the whole inventory.
Source: `05-elimination.tex:264–281,283–314,419–423,452–474`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Factors

variable {m M k K : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}
  {a : ℕ → Space m} {ρ : ℕ → ℝ}

/-- The scan of a concatenated instruction list uses the actual
prefix at every later store. -/
theorem scan_concat (ps xs ys : List Instruction) :
    scan F ps (xs ++ ys) = scan F ps xs ++ scan F (ps ++ xs) ys := by
  induction xs generalizing ps with
  | nil => simp [scan]
  | cons u us ih => simp [scan,ih,List.append_assoc]

/-- Every inventory factor is a structural width charge or a literal
charge at a store in the flattened suffix. -/
theorem inventory_width_or_store (ps : List Instruction) (cs : List (Change m k)) {γ : Space m}
    (h : γ ∈ inventory F ps cs) :
    γ ∈ cs.flatMap (widthCosts F) ∨ γ ∈ scan F ps (cs.flatMap Change.instructions) := by
  induction cs generalizing ps with
  | nil => simp [inventory] at h
  | cons c cs ih =>
    rw [inventory,change,List.mem_append,List.mem_append] at h
    rcases h with (width | here) | later
    · exact Or.inl (List.mem_flatMap.mpr ⟨c,List.mem_cons_self,width⟩)
    · exact Or.inr (by rw [List.flatMap_cons,scan_concat]; exact List.mem_append_left _ here)
    · rcases ih (ps ++ c.instructions) later with width | store
      · exact Or.inl (by rw [List.flatMap_cons]; exact List.mem_append_right _ width)
      · exact Or.inr (by rw [List.flatMap_cons,scan_concat]; exact List.mem_append_right _ store)

/-- A store's charge is moderate if its literal factors have upper
bounds and its actually named slots have nonnegative orders. -/
theorem charge_of_literals (A : FlagSequence G) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    {d n m' k' : ℕ} (hm : m' = m) (f : PacketFormula d n m' k') (ps : List Instruction)
    (named : ∀ i : Fin d, ∀ γ, Factors.named m' ps i.val = some γ → 0 ≤ exponentOfCoordinates m' γ)
    (literal : ∀ γ ∈ f.literalExponents, upper (γ ∘ Fin.cast hm.symm) a ρ)
    {γ : Space m} (h : γ ∈ charge F ps (.absorb f)) : moderate γ a ρ := by
  subst m'
  simp only [Fin.cast_refl,Function.comp_id] at literal
  simp only [charge,dif_pos rfl,Fin.cast_refl,Function.comp_id] at h
  obtain ⟨ν,exposed,mem⟩ := List.mem_flatMap.mp h
  have paid := f.exposed_literal_upper A same read (Factors.named m ps) named literal
  have power := (f.exposed ps).exponent_upper A same read (unit.mono fun _ h => h.1.le) paid ν exposed
  rw [costs] at mem
  split at mem
  · next negative =>
    have both := power.inverted A same read unit negative
    rcases List.mem_cons.mp mem with rfl | row
    · exact both.neg
    · exact both.rows A same read row
  · cases mem

end Factors

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Bounds for the literal exponents of a fixed suffix and its
structural widths suffice for the complete actual charged inventory. -/
theorem charges_from_literals (C : Segment X I E) (ρ : ℕ → ℝ)
    (unit : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1)
    (literal : ∀ γ ∈ C.literalFactors, Factors.upper γ
      (fun a => I.field.scale (C.atStart (E.anchors.point a))) (C.hitScale ρ))
    (width : ∀ c ∈ C.changes, ∀ γ ∈ Factors.widthCosts I.F c,
      Factors.moderate γ (fun a => I.field.scale (C.atStart (E.anchors.point a))) (C.hitScale ρ)) :
    C.chargesAtHits ρ := by
  intro γ member
  rcases Factors.inventory_width_or_store I.instructions C.changes member with wd | store
  · obtain ⟨c,hc,seen⟩ := List.mem_flatMap.mp wd
    exact width c hc γ seen
  obtain ⟨j,u,lower,atj,seen⟩ := Factors.scan_position store
  have inRest := atj
  rw [List.getElem?_append_right lower] at inRest
  rw [C.expands] at atj seen
  have length := (List.getElem?_eq_some_iff.mp atj).choose
  rw [Endpoint.instructions,List.length_map] at length
  rw [← E.atStep_instructions length.le] at seen
  have slot : ∃ d, u.writesSlot = some d := by
    cases u <;> first | exact ⟨_,rfl⟩ | exact False.elim (List.not_mem_nil seen)
  obtain ⟨d,hd⟩ := slot
  obtain ⟨_,_,f,eq,_⟩ := E.each_write _ _ atj d hd
  let U := E.atStep j
  have same : U.m = I.m := (E.atStep_earlier j).current.choose.symm.trans C.sameFlag.symm
  rw [eq] at seen inRest
  obtain ⟨hm,scales⟩ := C.earlier.scale_positions
  apply Factors.charge_of_literals E.anchors.flag hm scales unit same f U.instructions ?_ ?_ seen
  · intro l ν named
    exact U.named_order l ν named
  · intro ν mem
    apply literal
    apply List.mem_flatMap.mpr
    refine ⟨.absorb f,List.mem_of_getElem? inRest,?_⟩
    rw [Instruction.literalExponents,dif_pos same]
    exact List.mem_map.mpr ⟨ν,mem,rfl⟩

#print axioms charges_from_literals

end Segment
end Hilbert16.CleanRoom
