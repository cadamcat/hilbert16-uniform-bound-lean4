import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The finite list of exponents to store before substitution

At each actual store include the nonnegative exponents of the
expression and of its collection after reading the earlier named
monomials. For a negative order include the opposite exponent of
the charged divisor. The resulting list is fixed before the
Taylor depth is chosen.
Source: `05-elimination.tex:264–281,283–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y J D : Endpoint source}
  {q : Position source (D.n + D.k)} {C : Segment Y J D}

/-- To retain a positive outer factor, collect its multiplier
separately as well. Include the opposite order for each of its
possible divisors before choosing the Taylor depth.
Source: `05-elimination.tex:264–281,283–317`. -/
def PacketFormula.unitTerms {d l M K : ℕ} (ps : List Instruction) :
    PacketFormula d l M K → List (Space M)
  | .mul f (.monomial _) =>
    let terms := (f.exposed ps).exponents
    terms ++ terms.map Neg.neg
  | _ => []

def Instruction.reverseExponents (m : ℕ) (ps : List Instruction) : Instruction → List (Space m)
  | .absorb (m := M) f =>
      if h : M = m then
        ((f.exponents ++ (f.exposed ps).exponents) ++ f.unitTerms ps).map (fun γ => γ ∘ Fin.cast h.symm)
      else []
  | _ => []

namespace Segment

open Classical in
def reverseExponents (C : Segment Y J D) : List (Space J.m) :=
  let stores := (List.range (C.shape.length + 1)).flatMap fun i =>
    (C.interval i).flatMap fun p => p.instruction.reverseExponents J.m p.before.instructions
  (stores ++ Factors.inventory J.F J.instructions C.changes).filter fun γ =>
    decide (0 ≤ exponentOfCoordinates J.m γ)

theorem reverse_nonnegative (C : Segment Y J D) (i : Fin C.reverseExponents.length) :
    0 ≤ exponentOfCoordinates J.m (C.reverseExponents.get i) :=
  of_decide_eq_true (List.mem_filter.mp (List.get_mem C.reverseExponents i)).2

theorem reverse_charged {γ : Space J.m} (pos : 0 ≤ exponentOfCoordinates J.m γ)
    (charged : γ ∈ Factors.inventory J.F J.instructions C.changes) :
    ∃ i, C.reverseExponents.get i = γ := by
  apply List.mem_iff_get.mp
  unfold reverseExponents
  exact List.mem_filter.mpr ⟨List.mem_append_right _ charged, decide_eq_true pos⟩

theorem reverse_whole (ha : a ≤ C.shape.length) (mem : q ∈ C.interval a)
    (same : q.before.m = J.m) (f : PacketFormula (q.before.d + 1) q.before.n q.before.m q.before.k)
    (store : q.instruction = .absorb f) (γ : Space q.before.m)
    (seen : γ ∈ f.exponents ∨ γ ∈ (f.exposed q.before.instructions).exponents)
    (pos : 0 ≤ exponentOfCoordinates q.before.m γ) :
    ∃ i, C.reverseExponents.get i = γ ∘ Fin.cast same.symm := by
  have move {M N : ℕ} (h : M = N) (v : Space M) (hv : 0 ≤ exponentOfCoordinates M v) :
      0 ≤ exponentOfCoordinates N (v ∘ Fin.cast h.symm) := by
    subst N
    exact hv
  apply List.mem_iff_get.mp
  unfold reverseExponents
  refine List.mem_filter.mpr ⟨List.mem_append_left _ ?_, decide_eq_true (move same γ pos)⟩
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (Nat.lt_succ_of_le ha), ?_⟩
  refine List.mem_flatMap.mpr ⟨q, mem, ?_⟩
  rw [store, Instruction.reverseExponents, dite_eq_left same]
  exact List.mem_map.mpr ⟨γ, List.mem_append_left _ (List.mem_append.mpr seen), rfl⟩

theorem reverse_multiplier (ha : a ≤ C.shape.length) (mem : q ∈ C.interval a)
    (same : q.before.m = J.m)
    (f : PacketFormula (q.before.d + 1) q.before.n q.before.m q.before.k)
    (ν : Space q.before.m) (store : q.instruction = .absorb (.mul f (.monomial ν)))
    (γ : Space q.before.m)
    (seen : γ ∈ (f.exposed q.before.instructions).exponents ∨
      -γ ∈ (f.exposed q.before.instructions).exponents)
    (pos : 0 ≤ exponentOfCoordinates q.before.m γ) :
    ∃ i, C.reverseExponents.get i = γ ∘ Fin.cast same.symm := by
  have move {M N : ℕ} (h : M = N) (v : Space M) (hv : 0 ≤ exponentOfCoordinates M v) :
      0 ≤ exponentOfCoordinates N (v ∘ Fin.cast h.symm) := by
    subst N
    exact hv
  apply List.mem_iff_get.mp
  unfold reverseExponents
  refine List.mem_filter.mpr ⟨List.mem_append_left _ ?_, decide_eq_true (move same γ pos)⟩
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (Nat.lt_succ_of_le ha), ?_⟩
  refine List.mem_flatMap.mpr ⟨q, mem, ?_⟩
  rw [store, Instruction.reverseExponents, dite_eq_left same]
  refine List.mem_map.mpr ⟨γ, List.mem_append_right _ ?_, rfl⟩
  rw [PacketFormula.unitTerms]
  rcases seen with direct | inverse
  · exact List.mem_append_left _ direct
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨-γ, inverse, neg_neg _⟩)

theorem reverse_divisor (mem : q ∈ C.interval a)
    (same : q.before.m = J.m) (f : PacketFormula (q.before.d + 1) q.before.n q.before.m q.before.k)
    (store : q.instruction = .absorb f) (γ : Space q.before.m)
    (seen : γ ∈ (f.exposed q.before.instructions).exponents)
    (neg : exponentOfCoordinates q.before.m γ < 0) :
    ∃ i, C.reverseExponents.get i = -(γ ∘ Fin.cast same.symm) ∧
      C.reverseExponents.get i ∈ Factors.inventory J.F J.instructions C.changes := by
  obtain ⟨pos, charged⟩ := interval_inverted mem same f store γ seen neg
  obtain ⟨i, eq⟩ := reverse_charged pos.le charged
  exact ⟨i, eq, eq.symm ▸ charged⟩

#print axioms reverse_nonnegative
#print axioms reverse_charged
#print axioms reverse_multiplier
#print axioms reverse_whole
#print axioms reverse_divisor

end Segment
end Hilbert16.CleanRoom
