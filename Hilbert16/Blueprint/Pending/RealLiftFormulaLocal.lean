import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Actual local formula witnesses under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Reselection keeps the physical atom index. -/
private theorem PacketAtom.toOriginal_reselectRealLift
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain) (a : PacketAtom C) :
    (a.reselectRealLift C L hL).toOriginalRealLift C L hL = a := by
  cases a <;> rfl

/-- Atoms of a reselected formula are the reselected atoms of the original. -/
private theorem mem_atoms_reselectRealLift
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    (a : PacketAtom (C.reselectRealLift L hL)) (f : PacketFormula C)
    (ha : a ∈ (f.reselectRealLift C L hL).atoms) :
    a.toOriginalRealLift C L hL ∈ f.atoms := by
  induction f with
  | constant _ =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms] at ha
    cases ha
  | coordinate _ =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms] at ha
    cases ha
  | atom a' =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms,
      List.mem_singleton] at ha ⊢
    rw [ha]
    exact PacketAtom.toOriginal_reselectRealLift C L hL a'
  | add f g ihf ihg =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms,
      List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (ihf ha)
    · exact Or.inr (ihg ha)
  | mul f g ihf ihg =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms,
      List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (ihf ha)
    · exact Or.inr (ihg ha)
  | inv f ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms] at ha ⊢
    exact ih ha
  | exp f ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms] at ha ⊢
    exact ih ha
  | differentiate _ f ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms] at ha ⊢
    exact ih ha

/-- Pulling the valuation along the original index preserves the formula value. -/
private theorem eval_reselectRealLift
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    (v0 : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (x : ComplexSpace (n + k)) :
    (f.reselectRealLift C L hL).eval
        (fun a => v0 (a.toOriginalRealLift C L hL)) x =
      f.eval v0 x := by
  induction f generalizing x with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom a =>
    dsimp only [PacketFormula.reselectRealLift, PacketFormula.eval]
    rw [PacketAtom.toOriginal_reselectRealLift]
  | add f g ihf ihg =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.eval]
    rw [ihf x, ihg x]
  | mul f g ihf ihg =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.eval]
    rw [ihf x, ihg x]
  | inv f ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.eval]
    rw [ih x]
  | exp f ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.eval]
    rw [ih x]
  | differentiate _ f ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.eval]
    rw [funext ih]

/-- The same pulled valuation preserves regularity, including nonzero divisors. -/
private theorem regularAt_reselectRealLift
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    (v0 : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (x : ComplexSpace (n + k)) :
    (f.reselectRealLift C L hL).RegularAt
        (fun a => v0 (a.toOriginalRealLift C L hL)) x ↔
      f.RegularAt v0 x := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom _ => rfl
  | add f g ihf ihg =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.RegularAt]
    exact and_congr ihf ihg
  | mul f g ihf ihg =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.RegularAt]
    exact and_congr ihf ihg
  | inv f ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.RegularAt]
    exact and_congr ih (by rw [eval_reselectRealLift C L hL v0 f x])
  | exp f ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.RegularAt]
    exact ih
  | differentiate _ f ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.RegularAt]
    exact ih

/-- Reuse the original neighborhood and representatives. Pull its atom
valuation back along the inverse index map; induction on the finite formula
preserves its value and regularity, including independent differentiation.
The complete jet function is the original one.
Source: 04-calculus.tex:95–109,141–158. -/
theorem formulaEvaluation_reselect_local_formula (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (f : PacketFormula C) {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    ∀ z ∈ D,
      ∃ (W : Set (ComplexSpace (n + k)))
        (v : PacketAtom (C.reselectRealLift L hL) → ComplexSpace (n + k) → ℂ),
        IsOpen W ∧ T.input z ∈ W ∧
        (∀ a ∈ (f.reselectRealLift C L hL).atoms,
          ∃ r : a.function.Representative,
            a.function.tag r = (a.evaluation (E.reselectRealLift C L hL)).lift ∧
              W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
        (∀ x ∈ W, (f.reselectRealLift C L hL).RegularAt v x) ∧
        ∀ word, V.jet word z = complexIndependentJet word
          ((f.reselectRealLift C L hL).eval v) (T.input z) := by
  intro z hz
  obtain ⟨W, v, hW, hzW, hreps, hreg, hjet⟩ := V.local_formula z hz
  refine ⟨W, fun a => v (a.toOriginalRealLift C L hL), hW, hzW, ?_, ?_, ?_⟩
  · intro a ha
    have ha0 : a.toOriginalRealLift C L hL ∈ f.atoms :=
      mem_atoms_reselectRealLift C L hL a f ha
    cases a <;>
      exact Exists.elim (hreps _ ha0)
        (fun r ⟨htag, hdom, hval⟩ => ⟨r, htag, hdom, hval⟩)
  · intro x hx
    exact (regularAt_reselectRealLift C L hL v f x).mpr (hreg x hx)
  · intro word
    rw [hjet word]
    rw [funext (eval_reselectRealLift C L hL v f)]

end Hilbert16.Blueprint
