import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.PhysicalRetestedLowerReplay
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The same monomial charges on the completed physical lower chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Factors

variable {m k : ℕ}

theorem named_select_tail (ps tail : List Instruction) (only : ∀ i ∈ tail, i = .select) :
    named m (ps ++ tail) = named m ps := by
  rw [named_append]
  induction tail with
  | nil => rfl
  | cons i tail ih =>
    obtain rfl := only i List.mem_cons_self
    exact ih (fun i hi => only i (List.mem_cons_of_mem _ hi))

theorem named_section_correction (ps : List Instruction) (a : ℕ) :
    named m (ps ++ [.select,.adjust,.restrict a]) = named m ps := by
  rw [named_append]
  rfl

theorem named_section (ps : List Instruction) (a : ℕ) :
    named m (ps ++ [.restrict a]) = named m ps := by
  rw [named_append]
  rfl

theorem charge_named_congr (F : FlagSignature m k) {ps qs : List Instruction}
    (names : named m ps = named m qs) (i : Instruction) :
    charge F ps i = charge F qs i := by
  cases i <;> try rfl
  rename_i d n M K f
  simp only [charge]
  split <;> try rfl
  rename_i eq
  subst M
  simp only [PacketFormula.exposed,names]

theorem scan_named_congr (F : FlagSignature m k) {ps qs : List Instruction}
    (names : named m ps = named m qs) (tail : List Instruction) :
    scan F ps tail = scan F qs tail := by
  induction tail generalizing ps qs with
  | nil => rfl
  | cons i tail ih =>
    simp only [scan,charge_named_congr F names i]
    rw [ih (ps := ps ++ [i]) (qs := qs ++ [i]) (by simp only [named_append,names])]

theorem inventory_named_congr (F : FlagSignature m k) {ps qs : List Instruction}
    (names : named m ps = named m qs) (tail : List (Change m k)) :
    inventory F ps tail = inventory F qs tail := by
  induction tail generalizing ps qs with
  | nil => rfl
  | cons c tail ih =>
    simp only [inventory,change,scan_named_congr F names]
    rw [ih (ps := ps ++ c.instructions) (qs := qs ++ c.instructions) (by simp only [named_append,names])]

end Factors

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X X' I I' E E' : Endpoint source}
  {B : Segment X I E} {C : Segment X' I' E'}

set_option backward.isDefEq.respectTransparency false in
/-- Each paid monomial at the old actual completed hit remains paid
at the corresponding replayed hit, for the selected old width.
The initial histories may differ by selections and corrections
which leave their named monomial stores unchanged. -/
theorem charges_on_paired_references {ρ : ℕ → ℝ}
    (paid : B.chargesAtHits ρ) (t : ℕ → ℕ) (ht : StrictMono t)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ}
    (ref : I.FieldsAt I' x s) (sel : E.SelectedFields E' t)
    (names : HEq (Factors.named I'.m I'.instructions) (Factors.named I.m I.instructions))
    (changes : HEq C.changes B.changes) (input : HEq C.atStart B.atStart) :
    ∀ γ ∈ Factors.inventory I'.F I'.instructions C.changes,
      Factors.moderate γ (fun a => I'.field.scale (C.atStart (E'.anchors.point a))) (B.hitScale ρ ∘ t) := by
  obtain ⟨BI,HI,rfl,_,readI,clockI⟩ := ref
  obtain ⟨BE,HE,rfl,_,readE,clockE⟩ := sel
  have named := eq_of_heq names
  have list := eq_of_heq changes
  have maps := eq_of_heq input
  intro γ member
  change γ ∈ Factors.inventory I.F HI.endpoint.instructions C.changes at member
  rw [list,Factors.inventory_named_congr I.F named] at member
  obtain ⟨N,moderate⟩ := paid γ member
  refine ⟨N,?_⟩
  filter_upwards [ht.tendsto_atTop.eventually moderate] with a ha
  change B.hitScale ρ (t a) ^ N ≤ Real.exp (-(∑ i, γ i * I.field.scale (C.atStart (BE.point a)) i)) ∧
      B.hitScale ρ (t a) ^ N ≤ (Real.exp (-(∑ i, γ i * I.field.scale (C.atStart (BE.point a)) i)))⁻¹
  rw [maps,readE]
  exact ha

end Segment

#print axioms Factors.named_select_tail
#print axioms Factors.named_section_correction
#print axioms Factors.inventory_named_congr
#print axioms Segment.charges_on_paired_references

end Hilbert16.CleanRoom
