import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
/-! # Corrections which keep the added inputs of a retest

A retest adds a first block of ordinary inputs and free inputs outside
the old ones. Its corrections correct retained inputs only, so at every
correction of the new chart the anchors keep their added inputs. The
condition passes to a chart extended by one more operation when that
operation is not a correction, or when it is a correction which keeps
the added inputs.
Source: `04-calculus.tex:1131–1132`, `05-elimination.tex:383–401,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- From `U` to `U'` the anchor `a` keeps its first `e` ordinary inputs
and its free inputs at the positions `fresh`. -/
def Endpoint.KeepsInputsAt (U U' : Endpoint source) (e : ℕ) (fresh : Set ℕ) (a : ℕ) : Prop :=
  (∀ (l : Fin U.n) (l' : Fin U'.n), l'.val = l.val → l.val < e →
      U'.anchors.point a (Fin.castAdd U'.k l') = U.anchors.point a (Fin.castAdd U.k l)) ∧
  ∀ (j : Fin U.k) (j' : Fin U'.k), j'.val = j.val → j.val ∈ fresh →
      U'.anchors.point a (Fin.natAdd U'.n j') = U.anchors.point a (Fin.natAdd U.n j)

/-- The free positions of a retention outside its old free inputs. -/
def Retention.freshFree {U V : Endpoint source} (g : Retention U V) : Set ℕ :=
  {v | ∀ i, (g.free i).val ≠ v}

/-- Every correction of the new chart keeps the inputs which the retest
adds: the first block of ordinary inputs and the free inputs outside the
old ones. -/
def Retention.CorrectionsKeepAdded {E D : Endpoint source} (p : Retention E D) : Prop :=
  ∀ c, D.instructions[c]? = some .adjust → ∀ a,
    (D.atStep c).KeepsInputsAt (D.atStep (c+1)) (D.n - E.n) p.freshFree a

/-- Two embeddings which agree up to the identification of their
counts miss the same positions. -/
theorem fresh_eq_of_heq {a a' c c' : ℕ} (ha : a = a') (hc : c = c') {f : Fin a ↪o Fin c}
    {g : Fin a' ↪o Fin c'} (e : HEq f g) :
    {v : ℕ | ∀ i, (f i).val ≠ v} = {v : ℕ | ∀ i, (g i).val ≠ v} := by
  subst ha hc
  rw [eq_of_heq e]

/-- Keeping inputs is read on equal charts. -/
theorem Endpoint.KeepsInputsAt.congr {U U' V V' : Endpoint source} {e : ℕ} {fresh : Set ℕ} {a : ℕ}
    (h : U.KeepsInputsAt U' e fresh a) (e₀ : U = V) (e₁ : U' = V') : V.KeepsInputsAt V' e fresh a := by
  subst e₀ e₁
  exact h

/-- A free position outside the old free inputs is fresh. -/
theorem Retention.mem_freshFree {U V : Endpoint source} {g : Retention U V} {j : Fin V.k}
    (h : j ∉ range g.free) : j.val ∈ g.freshFree :=
  fun i eq => h ⟨i,Fin.ext eq⟩

/-- A fresh free position is outside the old free inputs. -/
theorem Retention.not_range_of_freshFree {U V : Endpoint source} {g : Retention U V} {j : Fin V.k}
    (h : j.val ∈ g.freshFree) : j ∉ range g.free := by
  rintro ⟨i,rfl⟩
  exact h i rfl

/-- Under a passive insertion the first block of ordinary inputs is not
retained. -/
theorem Retention.Passive.not_range_of_lt {E D : Endpoint source} {p : Retention E D} (hp : p.Passive)
    {j : Fin D.n} (small : j.val < D.n - E.n) : j ∉ range p.ordinary := by
  rintro ⟨i,rfl⟩
  have := hp.1 i
  omega

/-- A chart without corrections keeps the added inputs at each of them. -/
theorem Retention.correctionsKeepAdded_of_none {E D : Endpoint source} (p : Retention E D)
    (none : ∀ c : ℕ, D.instructions[c]? ≠ some Instruction.adjust) : p.CorrectionsKeepAdded :=
  fun c hc => (none c hc).elim

/-- One more operation at the end of the new chart keeps the condition
when it is not a correction, or when it keeps the added inputs. -/
theorem Retention.CorrectionsKeepAdded.snoc {E D E' D' : Endpoint source} {p : Retention E D}
    {p' : Retention E' D'} (h : p.CorrectionsKeepAdded) (hD : D.Earlier D')
    (len : D'.path.length = D.path.length + 1) (dim : D'.n - E'.n = D.n - E.n)
    (fresh : p'.freshFree = p.freshFree)
    (last : D'.instructions[D.path.length]? = some .adjust →
      ∀ a, D.KeepsInputsAt D' (D.n - E.n) p.freshFree a) :
    p'.CorrectionsKeepAdded := by
  intro c hc a
  rw [dim,fresh]
  have lenI : D'.instructions.length = D'.path.length := by simp [Endpoint.instructions]
  have lt : c < D'.path.length := by
    have := (List.getElem?_eq_some_iff.mp hc).1
    omega
  rcases Nat.lt_or_ge c D.path.length with small | big
  · have hcD : D.instructions[c]? = some .adjust := by
      rw [← hc,← hD.instructions_eq,List.getElem?_take_of_lt small]
    exact (h c hcD a).congr (hD.atStep_le small.le).symm (hD.atStep_le small).symm
  · have eq : c = D.path.length := by omega
    subst eq
    have e₁ : D'.atStep D.path.length = D := hD.atStep_length
    have e₂ : D'.atStep (D.path.length + 1) = D' := by
      rw [← len]
      exact D'.atStep_length
    exact (last hc a).congr e₁.symm e₂.symm

/-- One more operation which is not a correction keeps the condition. -/
theorem Retention.CorrectionsKeepAdded.snoc_other {E D E' D' : Endpoint source} {p : Retention E D}
    {p' : Retention E' D'} (h : p.CorrectionsKeepAdded) (hD : D.Earlier D') {i : Instruction}
    (ins : D'.instructions = D.instructions ++ [i]) (other : i ≠ .adjust)
    (dim : D'.n - E'.n = D.n - E.n) (fresh : p'.freshFree = p.freshFree) :
    p'.CorrectionsKeepAdded := by
  have lenI : D.instructions.length = D.path.length := by simp [Endpoint.instructions]
  have len : D'.path.length = D.path.length + 1 := by
    have e := congrArg List.length ins
    simpa [Endpoint.instructions] using e
  refine h.snoc hD len dim fresh fun read => ?_
  rw [ins,List.getElem?_append_right (by omega),lenI,Nat.sub_self] at read
  simp only [List.getElem?_cons_zero,Option.some.injEq] at read
  exact (other read).elim

#print axioms fresh_eq_of_heq
#print axioms Endpoint.KeepsInputsAt.congr
#print axioms Retention.mem_freshFree
#print axioms Retention.not_range_of_freshFree
#print axioms Retention.Passive.not_range_of_lt
#print axioms Retention.correctionsKeepAdded_of_none
#print axioms Retention.CorrectionsKeepAdded.snoc
#print axioms Retention.CorrectionsKeepAdded.snoc_other

end Hilbert16.CleanRoom
