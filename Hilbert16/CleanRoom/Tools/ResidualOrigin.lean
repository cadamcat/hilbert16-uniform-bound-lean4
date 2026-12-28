import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
/-! # The origin of a retained promotion residual

A free position cannot enter the ordinary block. An ordinary
position never becomes a free input. Thus the original added
position determines the kind of residual and, for a free input,
its exact index.
Source: `05-elimination.tex:84–98,108–118,137–146,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k i l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I : Endpoint source}
  {x y : InputPlace} {M K : ℕ} {steps : List (Change M K)}

theorem Shape.keeps.free_iff {s : Shape m k} (step : s.keeps x y) :
    x = .free i ↔ y = .free i := by
  cases s with
  | affine =>
    rcases step with ⟨j, rfl, rfl⟩ | ⟨a, c, rfl, rfl, _⟩
    · exact Iff.rfl
    · simp
  | promotion => rw [step.2.2]
  | _ => rw [step.2]

theorem Change.preserves.free_iff (path : Change.preserves steps x y) :
    x = .free i ↔ y = .free i := by
  unfold Change.preserves at path
  generalize steps.filterMap Change.shape = items at path
  induction items generalizing x with
  | nil => rw [show x = y from path]
  | cons s rest ih =>
    obtain ⟨z, next, tail⟩ := path
    exact (Shape.keeps.free_iff next).trans (ih tail)

theorem Retention.free_origin {r : Retention X I} {j : Fin (I.n + I.k)} {a : Fin I.k}
    (added : j ∉ range r.position)
    (path : Change.preserves steps (InputPlace.ofIndex j) (.free a.val)) :
    a ∉ range r.free := by
  have eq := path.free_iff.mpr (rfl : InputPlace.free a.val = .free a.val)
  induction j using Fin.addCases with
  | left v =>
    rw [InputPlace.ofIndex_left] at eq
    cases eq
  | right v =>
    rw [InputPlace.ofIndex_right] at eq
    obtain rfl : v = a := Fin.ext (InputPlace.free.inj eq)
    rintro ⟨u, rfl⟩
    exact added ⟨Fin.natAdd X.n u, by simp only [position, Fin.addCases_right]⟩

theorem Retention.bounded_origin {r : Retention X I} {j : Fin (I.n + I.k)}
    (added : j ∉ range r.position)
    (path : Change.preserves steps (InputPlace.ofIndex j) (.ordinary i)) :
    ∃ a : Fin I.n, j = Fin.castAdd I.k a ∧ a ∉ range r.ordinary := by
  induction j using Fin.addCases with
  | left v =>
    refine ⟨v, rfl, ?_⟩
    rintro ⟨u, rfl⟩
    exact added ⟨Fin.castAdd X.k u, by simp only [position, Fin.addCases_left]⟩
  | right v =>
    have eq := path.free_iff.mp (InputPlace.ofIndex_right v)
    cases eq

theorem InputPlace.direct_place {N K : ℕ} {p : Promotion l m k}
    {j : Fin (N + K)} (same : k = K)
    (slot : HEq j p.directSlot) :
    InputPlace.ofIndex j = InputPlace.residual p.residual := by
  have dim : N + K = l + 1 + k := by
    have card := Fintype.card_congr (Equiv.cast (type_eq_of_heq slot))
    simpa only [Fintype.card_fin] using card
  subst K
  obtain rfl : N = l + 1 := Nat.add_right_cancel dim
  obtain rfl := eq_of_heq slot
  cases h : p.residual <;> simp [Promotion.directSlot, h, residual]

#print axioms Change.preserves.free_iff
#print axioms Retention.free_origin
#print axioms Retention.bounded_origin
#print axioms InputPlace.direct_place

end Hilbert16.CleanRoom
