import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.MonomialFormula
/-! # Admissibility and base atoms of triangular scale source formulas -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A finite sum of source-admissible formulas is source-admissible. -/
private theorem formulaSourceAdmissible_sum {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C)) :
    (∀ f ∈ fs, formulaSourceAdmissible f) →
      formulaSourceAdmissible (PacketFormula.sum fs) := by
  induction fs with
  | nil => intro _; simp [PacketFormula.sum, formulaSourceAdmissible]
  | cons f fs ih =>
    intro h
    have hf : formulaSourceAdmissible f := h f (by simp)
    have hfs : formulaSourceAdmissible (PacketFormula.sum fs) :=
      ih (fun g hg => h g (by simp [hg]))
    simpa [PacketFormula.sum, formulaSourceAdmissible] using ⟨hf, hfs⟩

/-- The strictly later scales retained in the exponential of a dependent node
are exactly the multiples of the corresponding depth-recursive formulas. -/
private theorem mem_triangularSourceScaleChildren {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (depth : ℕ) (l : Fin m) (f : PacketFormula C) :
    f ∈ (List.finRange m).filterMap (fun q : Fin m =>
        if l < q then
          some (.mul (.constant (F.coefficient l q : ℂ))
            (triangularSourceScaleFormula C sign band depth q))
        else none) ↔
      ∃ q : Fin m, l < q ∧
        f = .mul (.constant (F.coefficient l q : ℂ))
          (triangularSourceScaleFormula C sign band depth q) := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨q, -, hq⟩
    by_cases hlt : l < q
    · simp only [hlt, ite_true, Option.some.injEq] at hq
      exact ⟨q, hlt, hq.symm⟩
    · simp [hlt] at hq
  · rintro ⟨q, hlt, rfl⟩
    exact ⟨q, List.mem_finRange q, by simp [hlt]⟩

/-- Induct on the finite depth. Free nodes use no atoms; a dependent node
adds its own background and strictly later recursive backgrounds. All input
constructors are among those supported by the exact source expansion.
Source: 02-flags.tex:33–49; 04-calculus.tex:315–336,407–452. -/
theorem triangularSourceScaleFormula_scope {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (depth : ℕ) (l : Fin m) :
    formulaSourceAdmissible (triangularSourceScaleFormula C sign band depth l) ∧
      ∀ a ∈ (triangularSourceScaleFormula C sign band depth l).atoms,
        ∃ q : Fin m, l ≤ q ∧ a = PacketAtom.background sign band q := by
  classical
  induction depth generalizing l with
  | zero =>
    simp [triangularSourceScaleFormula, formulaSourceAdmissible, PacketFormula.atoms]
  | succ depth ih =>
    rw [triangularSourceScaleFormula]
    by_cases hfree : l ∈ Set.range F.freeNode
    · rw [dite_eq_left hfree]
      simp [formulaSourceAdmissible, PacketFormula.atoms]
    · rw [dite_eq_right hfree]
      have hsum : ∀ f ∈ (List.finRange m).filterMap (fun q : Fin m =>
          if l < q then
            some (.mul (.constant (F.coefficient l q : ℂ))
              (triangularSourceScaleFormula C sign band depth q))
          else none), formulaSourceAdmissible f := by
        intro f hf
        obtain ⟨q, -, hq⟩ := (mem_triangularSourceScaleChildren C sign band depth l f).mp hf
        subst hq
        simpa [formulaSourceAdmissible] using (ih q).1
      refine ⟨?_, ?_⟩
      · simpa [formulaSourceAdmissible] using formulaSourceAdmissible_sum _ hsum
      · intro a ha
        simp only [PacketFormula.atoms, List.mem_append] at ha
        rcases ha with ha | ha
        · rw [formula_sum_atoms] at ha
          obtain ⟨f, hf, haf⟩ := ha
          obtain ⟨q, hlt, hq⟩ := (mem_triangularSourceScaleChildren C sign band depth l f).mp hf
          subst hq
          simp only [PacketFormula.atoms, List.nil_append] at haf
          obtain ⟨q', hq', ha'⟩ := (ih q).2 a haf
          exact ⟨q', le_trans hlt.le hq', ha'⟩
        · simp only [List.mem_singleton] at ha
          subst ha
          exact ⟨l, le_refl l, rfl⟩

end Hilbert16.ExponentialMonomial
