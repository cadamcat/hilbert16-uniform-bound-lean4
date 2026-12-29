import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.FormalTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorSources
/-! # A coefficient tree retaining completed raw Taylor branches -/

noncomputable section

namespace Hilbert16.AnalyticOperations.OrdinaryData

open Hilbert16.Blueprint Set

private theorem lastFiber_finite {d : ℕ} {S : Set (Retest.FlagExponent (d + 1))}
    (hS : Retest.PrefixLeftFinite S) (α : Space d) (M : ℝ) :
    ({a | exponentOfCoordinates (d + 1) (Fin.snoc α a) ∈ S} ∩ Iic M).Finite := by
  induction d with
  | zero =>
    apply (hS.1 M).subset
    rintro a ⟨ha, hM⟩
    exact ⟨⟨exponentOfCoordinates 1 (Fin.snoc α a), ha, rfl⟩, hM⟩
  | succ d ih =>
    apply (ih (hS.2 (α 0)) (Fin.tail α)).subset
    rintro a ⟨ha, hM⟩
    refine ⟨?_, hM⟩
    have heq : (Fin.snoc α a : Space (d + 2)) =
        Fin.cons (α 0) (Fin.snoc (Fin.tail α) a : Space (d + 1)) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    change S (exponentOfCoordinates (d + 2) (Fin.snoc α a)) at ha
    change S (toLex (α 0, exponentOfCoordinates (d + 1) (Fin.snoc (Fin.tail α) a)))
    rw [heq] at ha
    simpa only [exponentOfCoordinates, Fin.cons_zero, Fin.tail_cons] using ha

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- Children allowed by the completed strict-positive raw increment semigroup
at this depth. Positive owning children remain available even at an originally
unreachable preceding zero path. -/
def completedRawTaylorChildren (A : PacketTuple C s) (sign : Bool)
    (j : Fin m) (α : Space j.val) : Set ℝ :=
  {a | exponentOfCoordinates (j.val + 1) (Fin.snoc α a) ∈
    AddSubmonoid.closure (completedPositivePrefixSupport A sign ⟨j.val + 1, by omega⟩)}

/-- Only finitely many next raw Taylor children lie below a fixed budget
after the entire preceding prefix has been fixed. -/
theorem completedRawTaylorChildren_left_finite (A : PacketTuple C s) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ) :
    (completedRawTaylorChildren A sign j α ∩ Iic M).Finite :=
  lastFiber_finite
    ((completedPositivePrefixSupport_prefix A sign ⟨j.val + 1, by omega⟩).addSubmonoid_closure
      (fun _ h => h.1)) α M

/-- The larger raw tree retains the exact analytic coefficient array and
the zero children while allowing every selected finite raw Taylor term. -/
def completedAnalyticPacketTree (H : RegularOperation A B) : PacketTree m n b where
  children sign j α := (analyticPacketTree H).children sign j α ∪ completedRawTaylorChildren A sign j α
  children_left_finite sign j α M := by
    rw [union_inter_distrib_right]
    exact ((analyticPacketTree H).children_left_finite sign j α M).union
      (completedRawTaylorChildren_left_finite A sign j α M)
  array := analyticFormalArray H
  absent_leaf sign ν j hν :=
    (analyticPacketTree H).absent_leaf sign ν j (fun ha => hν (Or.inl ha))

/-- The actual zero-prefix composition is always an allowed raw child. -/
theorem completedAnalyticPacketTree_zero_child (H : RegularOperation A B)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    0 ∈ (completedAnalyticPacketTree H).children sign j α :=
  Or.inl (analyticPacketTree_zero_child H sign j α)

/-- An absent raw Taylor child has an empty word fiber, so its raw source
vanishes identically on every representative. -/
theorem completedRawTaylorSource_absent_child (H : RegularOperation A B)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (ha : a ∉ completedRawTaylorChildren A sign j α)
    (R : (completedRawTaylorSource H sign (PacketLabel.child j α a).1 (Fin.snoc α a)).Representative)
    (x : ComplexSpace (n + k)) :
    (completedRawTaylorSource H sign (PacketLabel.child j α a).1 (Fin.snoc α a)).value R x = 0 :=
  completedRawTaylorSource_outside_closure H sign (PacketLabel.child j α a).1 (Fin.snoc α a) ha R x

end Hilbert16.AnalyticOperations.OrdinaryData
