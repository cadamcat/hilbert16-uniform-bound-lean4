import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RegularCenterCoordinate
/-! # The retained arguments of the regular derivative coordinate

Changing only the regular derivative coordinate changes only the
last original ordinary argument of the normalized field. At every
admitted point the new coordinate is the old next-to-top derivative.
Source: `05-elimination.tex:710–748,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y W : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The regular substitution preserves every old independent
argument except the directional coordinate. -/
theorem regular_axis_retained_place {p l a : ℕ} {z : Fin Y.n}
    (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (last : z.val+1 = Y.n) (dimW : W.n = a+1)
    (start : Y.Earlier W)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (place : InputPlace) (ret : place.retained a) (valid : place.valid Y.n Y.k) :
    place.valid W.n W.k ∧ ∀ x, place.read (Y.inputAt W start x) = place.read x := by
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k :=
    (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
  let g : PacketFormula (Y.d+2) (a+1) Y.m Y.k :=
    (PacketFormula.deriv (Fin.last a))^[p-1] (.base (Fin.last Y.d).castSucc)
  have suffix : W.instructions.drop Y.instructions.length =
      [.absorb f] ++ Replacement.regular b u 0 g := by
    rw [steps,List.append_assoc,List.drop_append_of_le_length le_rfl]
    simp only [List.drop_length,List.nil_append,f,g]
  have maps := W.retained_suffixes Y start
  rw [suffix] at maps
  obtain ⟨h,_,maps⟩ := maps
  have follow : Follows Instruction.keeps ([.absorb f] ++ Replacement.regular b u 0 g) place place := by
    rw [follows_append]
    exact ⟨place,(follows_single _ _ _ _).mpr rfl,Replacement.withFresh_keeps b u 0 g _ ret⟩
  exact maps place place follow valid

set_option backward.isDefEq.respectTransparency false in
/-- The regular substitution preserves every old independent
argument except the directional coordinate. -/
theorem regular_axis_retained_slots {p l a : ℕ} {z : Fin Y.n}
    (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (last : z.val+1 = Y.n) (dimW : W.n = a+1)
    (start : Y.Earlier W)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    : ∀ j, j ≠ Fin.castAdd Y.k z →
      ∃ i : Fin (W.n+W.k), i ≠ Fin.castAdd W.k (Fin.cast dimW.symm (Fin.last a)) ∧
        ∀ x, Y.inputAt W start x j = x i := by
  intro j ne
  let place := InputPlace.ofIndex j
  have ret : place.retained a := by
    unfold place
    induction j using Fin.addCases with
    | left j =>
      rw [InputPlace.ofIndex_left]
      change j.val < a
      have different : j ≠ z := fun e => ne (congrArg (Fin.castAdd Y.k) e)
      have jl := j.isLt
      by_contra! h
      exact different (Fin.ext (by omega))
    | right j => simp [InputPlace.ofIndex_right,InputPlace.retained]
  have keep := regular_axis_retained_place b u dimY last dimW start steps place ret (InputPlace.valid_index j)
  cases eq : place with
  | ordinary l =>
    have lt : l < W.n := by simpa only [eq,InputPlace.valid] using keep.1
    let i := Fin.castAdd W.k ⟨l,lt⟩
    refine ⟨i,?_,fun x => ?_⟩
    · intro bad
      have val := congrArg Fin.val bad
      change l = a at val
      have low : l < a := by simpa only [eq,InputPlace.retained] using ret
      omega
    · calc
        Y.inputAt W start x j = place.read (Y.inputAt W start x) := (InputPlace.read_index _ j).symm
        _ = place.read x := keep.2 x
        _ = x i := by simp only [eq,InputPlace.read,dite_eq_left lt,i]
  | free l =>
    have lt : l < W.k := by simpa only [eq,InputPlace.valid] using keep.1
    let i := Fin.natAdd W.n ⟨l,lt⟩
    refine ⟨i,?_,fun x => ?_⟩
    · intro bad
      have val := congrArg Fin.val bad
      change W.n+l = a at val
      omega
    · calc
        Y.inputAt W start x j = place.read (Y.inputAt W start x) := (InputPlace.read_index _ j).symm
        _ = place.read x := keep.2 x
        _ = x i := by simp only [eq,InputPlace.read,dite_eq_left lt,i]

/-- The identity defining the solved derivative coordinate holds
for arbitrary independent ordinary variations of the regular chart. -/
theorem regular_axis_coordinate {p l a : ℕ} {z : Fin Y.n}
    (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (last : z.val+1 = Y.n) (dimW : W.n = a+1)
    (start : Y.Earlier W)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (x : Space (W.n+W.k)) (hx : x ∈ W.field.core.realDomain) :
    ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
      (Y.inputAt W start x) = x (Fin.castAdd W.k (Fin.cast dimW.symm (Fin.last a))) := by
  have h := center_coordinate b u dimY last start (Or.inl rfl : W.Earlier W) steps x hx
  rw [W.inputAt_self (Or.inl rfl)] at h
  have lt : a < W.n := by omega
  have read : (InputPlace.ordinary a).read x = x (Fin.castAdd W.k (Fin.cast dimW.symm (Fin.last a))) := by
    simp only [InputPlace.read,dite_eq_left lt]
    congr 2
  exact h.trans read

#print axioms regular_axis_retained_place
#print axioms regular_axis_retained_slots
#print axioms regular_axis_coordinate

end Hilbert16.CleanRoom.InductionCases
