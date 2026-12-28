import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OwningExponentWords
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # Original reachable raw Taylor words at an owning zero prefix -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open scoped BigOperators

/-- Reachability of a child retains both its entire preceding path and
its membership in the actual child set at that path. -/
theorem reachableRawPrefix_snoc_iff {m n : ℕ} {b : Space n}
    (T : PacketTree m n b) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ) :
    reachableRawPrefix T sign (by omega : j.val + 1 ≤ m) (Fin.snoc α a) ↔
      reachableRawPrefix T sign (Nat.le_of_lt j.isLt) α ∧ a ∈ T.children sign j α := by
  constructor
  · intro h
    exact ⟨by simpa only [Fin.init_snoc] using reachableRawPrefix_init T sign h,
      by simpa only [Fin.snoc_last, Fin.init_snoc] using reachableRawPrefix_last T sign h⟩
  · rintro ⟨hα, ha⟩ i
    refine Fin.lastCases (n := j.val) ?_ (fun (i : Fin j.val) => ?_) i
    · have hp : (fun l : Fin j.val => (Fin.snoc α a : Space (j.val + 1))
          (⟨l.val, by omega⟩ : Fin (j.val + 1))) = α := by
        funext l
        exact Fin.snoc_castSucc (α := fun _ : Fin (j.val + 1) => ℝ) a α l
      change (T.children sign j (fun l : Fin j.val =>
        (Fin.snoc α a : Space (j.val + 1)) ⟨l.val, by omega⟩))
          ((Fin.snoc α a : Space (j.val + 1)) (Fin.last j.val))
      rw [Fin.snoc_last, hp]
      exact ha
    · have hp : (fun l : Fin i.val => (Fin.snoc α a : Space (j.val + 1))
          (⟨l.val, by omega⟩ : Fin (j.val + 1))) =
          (fun l : Fin i.val => α (⟨l.val, lt_trans l.isLt i.isLt⟩ : Fin j.val)) := by
        funext l
        exact Fin.snoc_castSucc (α := fun _ : Fin (j.val + 1) => ℝ) a α
          ⟨l.val, lt_trans l.isLt i.isLt⟩
      change (T.children sign ⟨i.val, lt_trans i.isLt j.isLt⟩
        (fun l : Fin i.val => (Fin.snoc α a : Space (j.val + 1)) ⟨l.val, by omega⟩))
          ((Fin.snoc α a : Space (j.val + 1)) i.castSucc)
      rw [Fin.snoc_castSucc, hp]
      exact hα i

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {sign : Bool} {j : Fin m} {a : ℝ}

/-- Read the original last coordinate of each ordered raw Taylor letter. -/
def rawOwningScalar
    (p : RawPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a))
    (q : Fin p.1.val.length) : ℝ :=
  exponentCoordinates (j.val + 1) (p.1.val.get q) (Fin.last j.val)

/-- Each indexed letter at a zero prefix is exactly a strict-positive
owning letter, with its own input's entire zero path and current child
membership retained. -/
theorem rawOwningScalar_spec
    (p : RawPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a))
    (q : Fin p.1.val.length) :
    0 < rawOwningScalar p q ∧ rawOwningScalar p q ≤ a ∧
      p.1.val.get q = owningExponent j.val (rawOwningScalar p q) ∧
      reachableRawPrefix (A.core (p.2.val q)).tree sign (Nat.le_of_lt j.isLt) 0 ∧
      rawOwningScalar p q ∈ (A.core (p.2.val q)).tree.children sign j 0 := by
  have hword := (mem_rawPrefixCoefficientWords A sign
    ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) p.1.val).mp p.1.property
  have hsum : p.1.val.sum = owningExponent j.val a :=
    hword.2.trans (owningExponent_eq j.val a).symm
  obtain ⟨t, ht, hta, heq⟩ := positive_word_owning_letters p.1.val
    (fun ν hν => (hword.1 ν hν).1) hsum (p.1.val.get q) (List.get_mem _ _)
  have hscalar : rawOwningScalar p q = t := by
    simp only [rawOwningScalar, heq, owningExponent_coordinates, Fin.snoc_last]
  have hreach := rawPrefixTaylorIndex_reachable A sign
    ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) p q
  rw [heq, owningExponent_coordinates] at hreach
  have hpath := (reachableRawPrefix_snoc_iff (A.core (p.2.val q)).tree sign j 0 t).mp hreach
  rw [hscalar]
  exact ⟨ht, hta, heq, hpath.1, hpath.2⟩

/-- The ordered scalar letters reconstruct the entire original raw word. -/
theorem rawOwningScalar_word
    (p : RawPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a)) :
    List.ofFn (fun q => owningExponent j.val (rawOwningScalar p q)) = p.1.val := by
  have hfun : (fun q => owningExponent j.val (rawOwningScalar p q)) =
      fun q => p.1.val.get q := by
    funext q
    exact (rawOwningScalar_spec p q).2.2.1.symm
  rw [hfun, List.ofFn_get]

/-- The scalar owning exponents sum to exactly the selected output exponent. -/
theorem rawOwningScalar_sum
    (p : RawPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a)) :
    ∑ q, rawOwningScalar p q = a := by
  have hword := (mem_rawPrefixCoefficientWords A sign
    ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) p.1.val).mp p.1.property
  have heq : owningExponent j.val (∑ q, rawOwningScalar p q) = owningExponent j.val a := by
    rw [map_sum, ← List.sum_ofFn, rawOwningScalar_word]
    exact hword.2.trans (owningExponent_eq j.val a).symm
  exact le_antisymm ((owningExponent_le_iff _ _ _).mp heq.le)
    ((owningExponent_le_iff _ _ _).mp heq.ge)

end Hilbert16.AnalyticOperations
