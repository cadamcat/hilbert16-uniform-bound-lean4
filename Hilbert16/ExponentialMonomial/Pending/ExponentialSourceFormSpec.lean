import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormLength
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormShape
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Finite size and requested-word scope of exponential source coefficients -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

private theorem mappedLengthSum_le {α : Type} (l : List α) (f : α → ℕ) (K : ℕ)
    (h : ∀ a ∈ l, f a ≤ K) : (l.map f).sum ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : f a ≤ K := h a (List.mem_cons_self)
    have ht : (t.map f).sum ≤ t.length * K :=
      ih fun b hb => h b (List.mem_cons_of_mem a hb)
    calc
      f a + (t.map f).sum ≤ K + t.length * K := Nat.add_le_add ha ht
      _ = (t.length + 1) * K :=
        (Nat.add_comm K (t.length * K)).trans (Nat.succ_mul t.length K).symm

/-- Use the existing Faà shape, sublist and factorial-count facts. Each Faà
term contributes one empty-word source and one source for every indexed factor;
erasing its selected index only removes a factor. Equal words are not merged.
Source: 04-calculus.tex:356–367,407–452. -/
theorem exponentialSourceForm_spec {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    (exponentialSourceForm word).length ≤
      (word.length + 1) * word.length.factorial ∧
    ∀ p ∈ exponentialSourceForm word,
      p.coefficient = 1 ∧ p.sourceWord.Sublist word ∧
        ∀ u ∈ p.factorWords, u.Sublist word := by
  let block : ℂ × List (List (ComplexDerivativeSlot d)) → List (ExponentialSourceTerm d) :=
    fun p =>
      { sourceWord := [], coefficient := p.1, factorWords := p.2 } ::
        (List.finRange p.2.length).map fun i =>
          { sourceWord := p.2.get i, coefficient := p.1,
            factorWords := p.2.eraseIdx i.val }
  have hform : exponentialSourceForm word = (expJetForm word).flatMap block := rfl
  constructor
  · rw [hform, List.length_flatMap]
    have hblock : ∀ p ∈ expJetForm word, (block p).length ≤ word.length + 1 := by
      intro p hp
      have hlen : (block p).length = p.2.length + 1 := by
        simp only [block, List.length_cons, List.length_map, List.length_finRange]
      rw [hlen]
      exact Nat.add_le_add_right (expJetForm_shape word p hp).2 1
    calc
      ((expJetForm word).map fun p => (block p).length).sum ≤
          (expJetForm word).length * (word.length + 1) :=
        mappedLengthSum_le (expJetForm word) (fun p => (block p).length)
          (word.length + 1) hblock
      _ ≤ word.length.factorial * (word.length + 1) :=
        Nat.mul_le_mul_right (word.length + 1) (expJetForm_length_le_factorial word)
      _ = (word.length + 1) * word.length.factorial := Nat.mul_comm _ _
  · intro q hq
    rw [hform, List.mem_flatMap] at hq
    obtain ⟨p, hp, hq⟩ := hq
    have hshape := expJetForm_shape word p hp
    have hsub := expJetForm_mem_sublist word p hp
    dsimp only [block] at hq
    simp only [List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨i, _, heq⟩
    · exact ⟨hshape.1, List.nil_sublist word, hsub⟩
    · subst heq
      exact ⟨hshape.1, hsub (p.2.get i) (List.get_mem p.2 i),
        fun u hu => hsub u (List.mem_of_mem_eraseIdx hu)⟩

end Hilbert16.ExponentialMonomial
