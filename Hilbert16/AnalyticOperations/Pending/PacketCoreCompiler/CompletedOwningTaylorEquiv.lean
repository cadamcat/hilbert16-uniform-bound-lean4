import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningTruncation
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OwningExponentWords
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-! # Exact equivalence of completed and full positive owning fibers -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus ArgumentTaylor

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {sign : Bool} {j : Fin m}
  {a budget : ℝ} {N : ℕ} {c : ℝ}

private theorem raw_index_ext {d : Fin (m + 1)} {μ : Space d.val}
    {p q : CompletedPrefixTaylorIndex A sign d μ} (hword : p.1.val = q.1.val)
    (hcolor : ∀ i, p.2.val i = q.2.val (Fin.cast (congrArg List.length hword) i)) : p = q := by
  rcases p with ⟨⟨w, hw⟩, ⟨color, hc⟩⟩
  rcases q with ⟨⟨v, hv⟩, ⟨color', hc'⟩⟩
  change w = v at hword
  subst v
  have hcolors : color = color' := funext fun i => by simpa using hcolor i
  subst color'
  rfl

private theorem finite_index_ext {children : Fin s → Finset ℝ}
    {u v : FiniteTaylorIndex children N} (hdegree : u.1.val = v.1.val)
    (hcolor : ∀ i, u.2.1 i = v.2.1 (Fin.cast hdegree i))
    (hletter : ∀ i, (u.2.2 i).val = (v.2.2 (Fin.cast hdegree i)).val) : u = v := by
  rcases u with ⟨⟨p, hp⟩, color, letter⟩
  rcases v with ⟨⟨q, hq⟩, color', letter'⟩
  change p = q at hdegree
  subst q
  have hcolors : color = color' := funext fun i => by simpa using hcolor i
  subst color'
  have hletters : letter = letter' := funext fun i => Subtype.ext (by simpa using hletter i)
  subst letter'
  rfl

/-- Recovering the completed index after finite truncation changes neither its
original word nor its original coloring. -/
theorem finiteToCompleted_completedToFiniteOwningTaylorIndex
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget) (ha : a ≤ budget)
    (hc : 0 < c) (hgap : ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → c ≤ v)
    (hcutoff : a < (N : ℝ) * c)
    (p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a)) :
    finiteToCompletedOwningTaylorIndex trunc (completedToFiniteOwningTaylorIndex trunc ha hc hgap hcutoff p)
      (completedToFiniteOwningTaylorIndex_exponent trunc ha hc hgap hcutoff p) = p := by
  have hword : (finiteToCompletedOwningTaylorIndex trunc
      (completedToFiniteOwningTaylorIndex trunc ha hc hgap hcutoff p)
      (completedToFiniteOwningTaylorIndex_exponent trunc ha hc hgap hcutoff p)).1.val = p.1.val := by
    rw [finiteToCompletedOwningTaylorIndex_word]
    exact completedOwningScalar_word p
  apply raw_index_ext hword
  intro i
  rfl

/-- Truncating the recovered completed index returns every finite scalar slot
and color exactly, including repeated letters. -/
theorem completedToFinite_finiteToCompletedOwningTaylorIndex
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget) (ha : a ≤ budget)
    (hc : 0 < c) (hgap : ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → c ≤ v)
    (hcutoff : a < (N : ℝ) * c)
    (u : FiniteTaylorIndex (fun i => (trunc i).terms.filter (0 < ·)) N)
    (hu : finiteTaylorExponent u = a) :
    completedToFiniteOwningTaylorIndex trunc ha hc hgap hcutoff
      (finiteToCompletedOwningTaylorIndex trunc u hu) = u := by
  apply finite_index_ext (finiteToCompletedOwningTaylorIndex_length trunc u hu)
  · intro i
    exact finiteToCompletedOwningTaylorIndex_color trunc u hu i
  · intro i
    exact finiteToCompletedOwningTaylorIndex_scalar trunc u hu i

/-- A fixed gap and truncation give an exact equivalence with the finite
owning-exponent fiber on ALL original positive truncation terms. -/
def completedOwningTaylorEquiv
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget) (ha : a ≤ budget)
    (hc : 0 < c) (hgap : ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → c ≤ v)
    (hcutoff : a < (N : ℝ) * c) :
    CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a) ≃
      {u : FiniteTaylorIndex (fun i => (trunc i).terms.filter (0 < ·)) N // finiteTaylorExponent u = a} where
  toFun p := ⟨completedToFiniteOwningTaylorIndex trunc ha hc hgap hcutoff p,
    completedToFiniteOwningTaylorIndex_exponent trunc ha hc hgap hcutoff p⟩
  invFun u := finiteToCompletedOwningTaylorIndex trunc u.val u.property
  left_inv p := finiteToCompleted_completedToFiniteOwningTaylorIndex trunc ha hc hgap hcutoff p
  right_inv u := Subtype.ext
    (completedToFinite_finiteToCompletedOwningTaylorIndex trunc ha hc hgap hcutoff u.val u.property)

end Hilbert16.AnalyticOperations
