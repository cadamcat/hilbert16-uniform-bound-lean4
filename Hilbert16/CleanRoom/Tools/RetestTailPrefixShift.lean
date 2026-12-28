import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.RetestTailRaiseStart
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
/-! # Reindexing the actual subtree below an arbitrary retained prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.PacketCalculus Hilbert16.Retest
open private prefixRestoredArray prefixRestoredArray_coeff from Hilbert16.CleanRoom.OwningArrays

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {start next : Fin (m+1)} {V : LaterTailAtlas Tag F n b start}

/-- Add an already extracted prefix to a shorter original label. -/
def tailPrefixShift {d : ℕ} (β : Space next.val) (α : Space d) : Space d :=
  fun i => α i + if h : i.val < next.val then β ⟨i.val,h⟩ else 0

/-- The same label depth with its retained original prefix restored. -/
def PacketLabel.restorePrefix (β : Space next.val) (α : PacketLabel m) : PacketLabel m :=
  ⟨α.1,tailPrefixShift β α.2⟩

theorem PacketLabel.restorePrefix_child (β : Space next.val) (j : Fin m)
    (later : next.val ≤ j.val) (α : Space j.val) (a : ℝ) :
    (PacketLabel.child j α a).restorePrefix β = PacketLabel.child j (tailPrefixShift β α) a := by
  have eq : ((PacketLabel.child j α a).restorePrefix β).1 =
      (PacketLabel.child j (tailPrefixShift β α) a).1 := rfl
  apply Sigma.ext eq
  apply heq_of_eq
  funext l
  refine Fin.lastCases ?_ (fun u => ?_) l
  · simp [PacketLabel.restorePrefix,PacketLabel.child,tailPrefixShift,Fin.val_last,not_lt_of_ge later]
  · simp [PacketLabel.restorePrefix,PacketLabel.child,tailPrefixShift,Fin.val_castSucc]

theorem PacketLabel.restorePrefix_leaf (β : Space next.val) (ν : Space m) :
    (PacketLabel.leaf m ν).restorePrefix β = PacketLabel.leaf m (ν + tailPrefixVector β) := rfl

/-- Restoring an admissible old prefix converts every later zero-label
into a valid old tail label. -/
theorem IsLaterTailLabel.restorePrefix (β : Space next.val)
    (old : IsLaterTailLabel start ⟨next,β⟩) {α : PacketLabel m}
    (h : IsLaterTailLabel next α) : IsLaterTailLabel start (α.restorePrefix β) := by
  refine ⟨old.1.trans h.1,?_⟩
  intro l hl
  have lnext : l.val < next.val := hl.trans_le old.1
  change α.2 l + (if hk : l.val < next.val then β ⟨l.val,hk⟩ else 0) = 0
  rw [h.2 l lnext,dif_pos lnext,zero_add]
  exact old.2 ⟨l.val,lnext⟩ hl

/-- The subtree array is shifted back by its old prefix while all later
syntactic children are the literal old children at the restored label. -/
def PacketTree.restorePrefix (T : PacketTree m n b) (β : Space next.val) : PacketTree m n b where
  children := fun sign j α => if j.val < next.val then {0}
    else T.children sign j (tailPrefixShift β α)
  children_left_finite := by
    intro sign j α M
    split_ifs
    · exact (Set.finite_singleton 0).subset inter_subset_left
    · exact T.children_left_finite sign j _ M
  array := prefixRestoredArray T β
  absent_leaf := by
    intro sign ν j absent
    rw [prefixRestoredArray_coeff T β sign ν]
    by_cases earlier : ∀ i : Fin m, i.val < next.val → ν i = 0
    · rw [if_pos earlier]
      have later : ¬ j.val < next.val := by
        intro h
        have zero := earlier j h
        simp [h,zero] at absent
      simp only [if_neg later] at absent
      apply T.absent_leaf sign (ν+tailPrefixVector β) j
      have coordinate : (ν+tailPrefixVector β) j = ν j := by simp [tailPrefixVector,later]
      have pre : PacketLabel.takePrefix (ν+tailPrefixVector β) j =
          tailPrefixShift β (PacketLabel.takePrefix ν j) := rfl
      rw [coordinate,pre]
      exact absent
    · rw [if_neg earlier]

private def zeroRestoredOrdinary (b : Space n) : OrdinaryCoefficient n b (0 : ComplexOrdinaryGerm b) where
  domain := univ
  domain_open := isOpen_univ
  contains_germ := mem_univ _
  value := fun _ => 0
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

/-- Preserve the actual old local raw functions at restored labels and
the original ordinary terminal coefficients at the restored leaves. -/
def LaterTailAtlas.restorePrefix (V : LaterTailAtlas Tag F n b start) (β : Space next.val)
    (old : IsLaterTailLabel start ⟨next,β⟩) : LaterTailAtlas Tag F n b next where
  tree := V.tree.restorePrefix β
  raw := fun sign α => V.raw sign (α.restorePrefix β)
  raw_independent := fun sign α h => V.raw_independent sign _ (IsLaterTailLabel.restorePrefix β old h)
  earlier_zero := by
    intro sign ν hn j hj
    have earlier : ∀ i : Fin m, i.val < next.val → exponentCoordinates m ν i = 0 := by
      by_contra ht
      exact hn (by
        change (if ∀ i : Fin m, i.val < next.val → exponentCoordinates m ν i = 0 then
          (Hilbert16.Retest.CoefficientArray.shift (-exponentOfCoordinates m (tailPrefixVector β)) (V.tree.array sign)).coeff ν else 0) = (0 : ComplexOrdinaryGerm b)
        rw [if_neg ht])
    exact earlier j hj
  coefficient := fun sign ν =>
    if h : ∀ i : Fin m, i.val < next.val → ν i = 0 then
      ordinaryCoefficientRewrite (by
        change _ = (prefixRestoredArray V.tree β sign).coeff (exponentOfCoordinates m ν)
        rw [prefixRestoredArray_coeff,if_pos h]) (V.coefficient sign (ν+tailPrefixVector β))
    else ordinaryCoefficientRewrite (by
        change (0 : ComplexOrdinaryGerm b) = (prefixRestoredArray V.tree β sign).coeff (exponentOfCoordinates m ν)
        rw [prefixRestoredArray_coeff,if_neg h]) (zeroRestoredOrdinary b)
  terminal_identity := by
    intro sign ν r x htail hx ho
    have earlier : ∀ i : Fin m, i.val < next.val → ν i = 0 := fun i hi => htail.2 i hi
    rw [dif_pos earlier] at ho ⊢
    exact V.terminal_identity sign (ν+tailPrefixVector β) r x (IsLaterTailLabel.restorePrefix β old htail) hx ho
  absent_raw := by
    intro sign j α a htail absent r x hx
    have later : next.val ≤ j.val+1 := htail.1
    by_cases h : j.val < next.val
    · have eq : j.val+1 = next.val := by omega
      -- At the depth of the new root, the only missing incoming
      -- extraction is a nonzero coordinate, which is not a valid tail label.
      have zero := htail.2 (Fin.last j.val) (by change j.val < next.val; omega)
      have az : a = 0 := by simpa [PacketLabel.child] using zero
      exact (absent (by change a ∈ (if j.val < next.val then {0} else _); rw [if_pos h]; exact Set.mem_singleton_iff.mpr az)).elim
    · have hj : next.val ≤ j.val := Nat.le_of_not_gt h
      have validOld := IsLaterTailLabel.restorePrefix β old htail
      have rawEq := PacketLabel.restorePrefix_child β j hj α a
      rw [rawEq] at validOld
      have missing : a ∉ V.tree.children sign j (tailPrefixShift β α) := by
        change a ∉ (if j.val < next.val then {0} else V.tree.children sign j (tailPrefixShift β α)) at absent
        rw [if_neg h] at absent
        exact absent
      -- Transport the representative with the exact restored-child label.
      revert r x hx
      change ∀ r x, x ∈ (V.raw sign ((PacketLabel.child j α a).restorePrefix β)).domain r →
        (V.raw sign ((PacketLabel.child j α a).restorePrefix β)).value r x = 0
      rw [rawEq]
      exact V.absent_raw sign j (tailPrefixShift β α) a validOld missing

#print axioms LaterTailAtlas.restorePrefix

end Hilbert16.Blueprint
