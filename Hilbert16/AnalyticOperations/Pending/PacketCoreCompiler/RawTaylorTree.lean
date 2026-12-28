import Hilbert16.AnalyticOperations.FormalArray
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FormalTree
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorSources
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
/-! # A coefficient tree retaining the finite raw Taylor branches -/

noncomputable section

namespace Hilbert16.AnalyticOperations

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
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- Children allowed by the actual strict-positive raw increment semigroup
at this depth. Reachable zero-coefficient branches remain available. -/
def rawTaylorChildren (A : PacketTuple C s) (sign : Bool)
    (j : Fin m) (α : Space j.val) : Set ℝ :=
  {a | exponentOfCoordinates (j.val + 1) (Fin.snoc α a) ∈
    AddSubmonoid.closure (rawPositivePrefixSupport A sign ⟨j.val + 1, by omega⟩)}

/-- Only finitely many next raw Taylor children lie below a fixed budget
after the entire preceding prefix has been fixed. -/
theorem rawTaylorChildren_left_finite (A : PacketTuple C s) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ) :
    (rawTaylorChildren A sign j α ∩ Iic M).Finite :=
  lastFiber_finite
    ((rawPositivePrefixSupport_prefix A sign ⟨j.val + 1, by omega⟩).addSubmonoid_closure
      (fun _ h => h.1)) α M

/-- The larger raw tree retains the exact analytic coefficient array and
the zero children while allowing every selected finite raw Taylor term. -/
def rawAnalyticPacketTree (H : RegularPacketOperation A B) : PacketTree m n b where
  children sign j α := (analyticPacketTree H).children sign j α ∪ rawTaylorChildren A sign j α
  children_left_finite sign j α M := by
    rw [union_inter_distrib_right]
    exact ((analyticPacketTree H).children_left_finite sign j α M).union
      (rawTaylorChildren_left_finite A sign j α M)
  array := analyticFormalArray H
  absent_leaf sign ν j hν :=
    (analyticPacketTree H).absent_leaf sign ν j (fun ha => hν (Or.inl ha))

/-- Enlarging the child sets does not change any formal coefficient. -/
theorem rawAnalyticPacketTree_array (H : RegularPacketOperation A B) :
    (rawAnalyticPacketTree H).array = analyticFormalArray H := rfl

/-- The actual zero-prefix composition is always an allowed raw child. -/
theorem rawAnalyticPacketTree_zero_child (H : RegularPacketOperation A B)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    0 ∈ (rawAnalyticPacketTree H).children sign j α :=
  Or.inl (analyticPacketTree_zero_child H sign j α)

/-- An absent raw Taylor child has an empty word fiber, so its raw source
vanishes identically on every representative. -/
theorem rawTaylorSource_absent_child (H : RegularPacketOperation A B)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (ha : a ∉ rawTaylorChildren A sign j α)
    (R : (rawTaylorSource H sign (PacketLabel.child j α a).1 (Fin.snoc α a)).Representative)
    (x : ComplexSpace (n + k)) :
    (rawTaylorSource H sign (PacketLabel.child j α a).1 (Fin.snoc α a)).value R x = 0 :=
  rawTaylorSource_outside_closure H sign (PacketLabel.child j α a).1 (Fin.snoc α a) ha R x

end Hilbert16.AnalyticOperations
