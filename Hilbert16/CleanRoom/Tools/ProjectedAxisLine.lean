import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RetainedAnchorPositions
/-! # The original independent line through the projected center

Only the old final ordinary coordinate is replaced by the regular
center calculation. Every other independent coordinate of its
pullback is identical to that of the indexed original physical hit.
Source: `05-elimination.tex:710–748,836–865`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y W J Z : Endpoint source} {r l a : ℕ} {z : Fin Y.n}

private theorem selects_keep (tail : List Instruction) (only : ∀ i ∈ tail, i = .select) (p : InputPlace) :
    Follows Instruction.keeps tail p p := by
  induction tail with
  | nil => rfl
  | cons i rest ih =>
    have eq := only i List.mem_cons_self
    subst i
    exact ⟨p,rfl,ih (fun u hu => only u (List.mem_cons_of_mem _ hu))⟩

/-- The suffix of the actual projected-center history retains every
input before the final ordinary axis, as well as all free inputs. -/
theorem projected_suffix_keeps (c : Space a) (u : Space 1)
    (start : Y.Earlier W) (step : W.Earlier J) (pick : J.Earlier Z)
    (stored : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular c u 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (sectionEq : J.instructions = W.instructions ++ [.restrict a])
    (tail : List Instruction) (tailEq : Z.instructions = J.instructions ++ tail)
    (only : ∀ i ∈ tail, i = .select) :
    .adjust ∉ Z.instructions.drop Y.instructions.length ∧
      ∀ p : InputPlace, p.retained a →
        Follows Instruction.keeps (Z.instructions.drop Y.instructions.length) p p := by
  rw [tailEq,sectionEq,stored]
  simp only [List.append_assoc,List.drop_left]
  constructor
  · intro mem
    simp only [List.singleton_append,List.mem_cons] at mem
    rcases mem with bad | mem
    · cases bad
    rw [List.mem_append] at mem
    rcases mem with hd | ht
    · simp [Replacement.regular,Replacement.withFresh] at hd
    · rcases List.mem_cons.mp ht with bad | ht
      · cases bad
      exact Instruction.noConfusion (only .adjust ht)
  · intro p hp
    refine ⟨p,rfl,?_⟩
    let f : PacketFormula (Y.d+2) (a+1) Y.m Y.k := ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc))
    change Follows Instruction.keeps (Replacement.regular c u 0 f ++ (.restrict a :: tail)) p p
    apply (follows_append Instruction.keeps (Replacement.regular c u 0 f) (.restrict a :: tail) p p).mpr
    refine ⟨p,Replacement.withFresh_keeps c u 0 f _ hp,?_⟩
    exact ⟨p,⟨hp,rfl⟩,selects_keep tail only p⟩

/-- The projected center and the earlier physical anchor differ
only in the last ordinary input of the original normalized chart. -/
theorem projected_pullback_off_axis (h : Y.Earlier Z) (dim : Y.n = a+1)
    (last : z.val = a)
    (noAdjust : .adjust ∉ Z.instructions.drop Y.instructions.length)
    (retained : ∀ p : InputPlace, p.retained a → Follows Instruction.keeps
      (Z.instructions.drop Y.instructions.length) p p) (t : ℕ)
    (i : Fin (Y.n+Y.k)) (ne : i ≠ Fin.castAdd Y.k z) :
    Y.inputAt Z h (Z.anchors.point t) i = Y.anchors.point (Y.indexAt Z h t) i := by
  let p := InputPlace.ofIndex i
  have keep : p.retained a := by
    change (InputPlace.ofIndex i).retained a
    induction i using Fin.addCases with
    | left j =>
      rw [InputPlace.ofIndex_left]
      change j.val < a
      have neq : j ≠ z := fun eq => ne (congrArg (Fin.castAdd Y.k) eq)
      have hn : j.val ≠ a := fun e => neq (Fin.ext (e.trans last.symm))
      omega
    | right j => rw [InputPlace.ofIndex_right]; trivial
  have eq := h.input_anchor_retained p (InputPlace.valid_index i) noAdjust (retained p keep) t
  simpa only [p,InputPlace.read_index] using eq

#print axioms projected_suffix_keeps
#print axioms projected_pullback_off_axis

end Hilbert16.CleanRoom.InductionCases
