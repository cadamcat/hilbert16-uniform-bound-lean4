import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveOpening
import Hilbert16.CleanRoom.PassivePair
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # Exogenous positions through a chronological lift

The input travels through the opening, then through the paired
replacement list. The one residual used to promote the transverse
coordinate is removed from this list of remaining inputs.
Source: `05-elimination.tex:84–98,233–245,254–269,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {p : CommonInputs D E R.mode.fresh}

theorem InputPlace.ofIndex_injective : Function.Injective (ofIndex (n := n) (k := k)) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [Fin.ext_iff]

theorem InputPlace.ofIndex_residual {l K : ℕ} {i : Fin (n + k)} {z : Residual l K}
    (dim : l = n) (free : K = k) (eq : HEq i z.index) : ofIndex i = residual z := by
  subst l K
  obtain rfl := eq_of_heq eq
  cases z <;> simp [Residual.index, residual]

theorem CommonInputs.place_position {a : ℕ} (p : CommonInputs D E a) (keep : p.retains)
    (j : Fin (D.n + D.k)) :
    InputPlace.ofIndex (p.position j) = (InputPlace.ofIndex j).shift a := by
  induction j using Fin.addCases with
  | left j =>
    rw [position, Fin.addCases_left, InputPlace.ofIndex_left, InputPlace.ofIndex_left, keep]
    rfl
  | right j =>
    rw [position, Fin.addCases_right, InputPlace.ofIndex_right, InputPlace.ofIndex_right]
    rfl

namespace LiftRequest

theorem place_ambientSlot (R : LiftRequest X I L) (j : Fin (J.n + J.k)) :
    InputPlace.ofIndex (R.ambientSlot j) = InputPlace.ofIndex j := by
  induction j using Fin.addCases <;> simp only [ambientSlot, Fin.addCases_left, Fin.addCases_right,
    InputPlace.ofIndex_left, InputPlace.ofIndex_right, Fin.val_cast, Fin.val_castSucc]

theorem Chronological.preserves (chron : R.Chronological V) (keep : p.retains)
    {i : Fin e} (unused : ¬ R.consumed i) {j : Fin (D.n + D.k)}
    (path : Change.preserves C.changes (InputPlace.ofIndex (L.exogenous i)) (InputPlace.ofIndex j)) :
    Change.preserves V.changes (InputPlace.ofIndex (R.ambientSlot (L.exogenous i)))
      (InputPlace.ofIndex (p.position j)) := by
  rw [R.place_ambientSlot, p.place_position keep]
  have hi : (InputPlace.ofIndex (L.exogenous i)).retained J.n := by
    generalize L.exogenous i = l
    induction l using Fin.addCases with
    | left u => rw [InputPlace.ofIndex_left]; exact u.isLt
    | right u => rw [InputPlace.ofIndex_right]; trivial
  have other {l : ℕ} (r : ℕ) (b : Space l) (q : Promotion l I.m I.k) (ξ : Fin e)
      (mode : R.mode = .promotion r b q ξ) :
      InputPlace.ofIndex (L.exogenous i) ≠ InputPlace.residual q.residual := by
    have spec := R.prescribed
    rw [mode, Transverse.matchesWidth] at spec
    have dim : l = J.n := Nat.succ.inj (spec.2.1.trans R.augmented.1)
    have read := InputPlace.ofIndex_residual dim R.augmented.2.1
      (R.promotion_slot l r b q ξ mode)
    intro eq
    apply unused
    rw [consumed, mode]
    exact L.exogenous.injective (InputPlace.ofIndex_injective (eq.trans read.symm))
  obtain ⟨_, _, depth, extra, perm, rest, _, changes, only, reorder, lifted⟩ := chron
  let initial := reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra
  have none : initial.filterMap Change.shape = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hs
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp left
      cases eq
    · have h := only _ right
      cases c <;> first | exact False.elim h | cases eq
  have build (s : ℕ) (eq : V.changes = initial ++ R.mode.withStored s :: (perm ++ rest)) :
      Follows Shape.keeps V.shape (InputPlace.ofIndex (L.exogenous i))
        ((InputPlace.ofIndex j).shift R.mode.fresh) := by
    have split : V.shape = (R.mode.withStored s :: perm).filterMap Change.shape ++
        rest.filterMap Change.shape := by
      rw [Segment.shape, eq, List.filterMap_append, none, List.nil_append,
        ← List.cons_append, List.filterMap_append]
    have fits := V.shape_fits
    rw [split, follows_append, R.augmented.1] at fits
    obtain ⟨l, start, tail⟩ := fits
    obtain ⟨dim, first⟩ := reorder.opening s hi other start
    rw [split, follows_append]
    exact ⟨_, first, Shape.follows_lifted lifted C.shape_fits tail dim path⟩
  exact build _ changes

/-- Every remaining exogenous coordinate travels from its actual
position on the ambient chart to the corresponding final position.
The promotion case omits just the selected residual. -/
theorem Chronological.exogenous (chron : R.Chronological V) (keep : p.retains)
    {i : Fin e} (unused : ¬ R.consumed i) :
    Change.preserves V.changes (InputPlace.ofIndex (R.ambientSlot (L.exogenous i)))
      (InputPlace.ofIndex (p.position (L.perm (Fin.castAdd Y.k (Fin.natAdd Y.n i))))) :=
  chron.preserves keep unused (L.passive i)

#print axioms Chronological.exogenous
#print axioms Chronological.preserves

end LiftRequest
end Hilbert16.CleanRoom
