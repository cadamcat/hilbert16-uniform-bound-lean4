import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.TriangularSourceFormulaScope
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
/-! # Only original background atoms occur in Taylor source formulas -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Classical

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem atoms_sum (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

private theorem atoms_foldr_mul (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (fs.foldr PacketFormula.mul (.constant 1)).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (fs.foldr PacketFormula.mul (.constant 1)).atoms ↔
      ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

private theorem mem_mul_atoms {f g : PacketFormula C} {a : PacketAtom C} :
    a ∈ (f.mul g).atoms ↔ a ∈ f.atoms ∨ a ∈ g.atoms := by
  simp [PacketFormula.atoms]

private theorem admissible_sum (fs : List (PacketFormula C))
    (h : ∀ f ∈ fs, formulaSourceAdmissible f) :
    formulaSourceAdmissible (PacketFormula.sum fs) := by
  induction fs with
  | nil => simp [PacketFormula.sum, formulaSourceAdmissible]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, formulaSourceAdmissible]
    exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem f hg)⟩

private theorem admissible_foldr_mul (fs : List (PacketFormula C))
    (h : ∀ f ∈ fs, formulaSourceAdmissible f) :
    formulaSourceAdmissible (fs.foldr PacketFormula.mul (.constant 1)) := by
  induction fs with
  | nil => simp [formulaSourceAdmissible]
  | cons f fs ih =>
    simp only [List.foldr_cons, formulaSourceAdmissible]
    exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem f hg)⟩

private theorem admissible_mul {f g : PacketFormula C}
    (hf : formulaSourceAdmissible f) (hg : formulaSourceAdmissible g) :
    formulaSourceAdmissible (f.mul g) :=
  ⟨hf, hg⟩

/-- A listed later-scale summand is the coefficient times the recursive scale. -/
private theorem mem_later_scale_summand (sign : Bool) (band : Fin m) (depth : ℕ)
    (l q : Fin m) (f : PacketFormula C)
    (hf : (if l < q then
        some (PacketFormula.mul (.constant (F.coefficient l q : ℂ))
          (triangularSourceScaleFormula C sign band depth q))
      else none) = some f) :
    l < q ∧ f = PacketFormula.mul (.constant (F.coefficient l q : ℂ))
      (triangularSourceScaleFormula C sign band depth q) := by
  by_cases hlt : l < q
  · rw [ite_eq_left hlt, Option.some_inj] at hf
    exact ⟨hlt, hf.symm⟩
  · rw [ite_eq_right hlt] at hf
    cases hf

/-- Finite triangular scale formulas use sums, products and exponentials of
original background atoms at the same sign and band, from the node onward. -/
private theorem triangular_scope (sign : Bool) (band : Fin m) (depth : ℕ) (l : Fin m) :
    formulaSourceAdmissible (triangularSourceScaleFormula C sign band depth l) ∧
      ∀ a ∈ (triangularSourceScaleFormula C sign band depth l).atoms,
        ∃ q : Fin m, l ≤ q ∧ a = PacketAtom.background sign band q := by
  induction depth generalizing l with
  | zero =>
    simp [triangularSourceScaleFormula, formulaSourceAdmissible, PacketFormula.atoms]
  | succ depth ih =>
    by_cases hfree : l ∈ Set.range F.freeNode
    · simp only [triangularSourceScaleFormula, dite_eq_left hfree]
      simp [formulaSourceAdmissible, PacketFormula.atoms]
    · simp only [triangularSourceScaleFormula, dite_eq_right hfree]
      refine ⟨?_, ?_⟩
      · simp only [formulaSourceAdmissible]
        refine ⟨admissible_sum _ ?_, trivial⟩
        intro f hf
        rw [List.mem_filterMap] at hf
        obtain ⟨q, _, hf⟩ := hf
        obtain ⟨_, rfl⟩ := mem_later_scale_summand sign band depth l q f hf
        exact admissible_mul (by simp [formulaSourceAdmissible]) (ih q).1
      · intro a ha
        simp only [PacketFormula.atoms, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · rw [atoms_sum] at ha
          obtain ⟨f, hf, ha⟩ := ha
          rw [List.mem_filterMap] at hf
          obtain ⟨q, _, hf⟩ := hf
          obtain ⟨hlt, rfl⟩ := mem_later_scale_summand sign band depth l q f hf
          rw [mem_mul_atoms] at ha
          simp only [PacketFormula.atoms, List.not_mem_nil, false_or] at ha
          obtain ⟨q', hq', rfl⟩ := (ih q).2 a ha
          exact ⟨q', le_trans (le_of_lt hlt) hq', rfl⟩
        · exact ⟨l, le_rfl, rfl⟩

private theorem bandMonomial_admissible (sign : Bool) (band : Fin m) (mu : Space m) :
    formulaSourceAdmissible (sourceBandMonomialFormula C sign band mu) := by
  simp only [sourceBandMonomialFormula, formulaSourceAdmissible]
  refine admissible_sum _ ?_
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨l, _, rfl⟩ := hf
  exact admissible_mul (by simp [formulaSourceAdmissible]) (triangular_scope sign band m l).1

private theorem bandMonomial_atoms (sign : Bool) (band : Fin m) (mu : Space m)
    {a : PacketAtom C} (ha : a ∈ (sourceBandMonomialFormula C sign band mu).atoms) :
    ∃ l : Fin m, a = PacketAtom.background sign band l := by
  simp only [sourceBandMonomialFormula, PacketFormula.atoms] at ha
  rw [atoms_sum] at ha
  obtain ⟨f, hf, ha⟩ := ha
  rw [List.mem_map] at hf
  obtain ⟨l, _, rfl⟩ := hf
  rw [mem_mul_atoms] at ha
  simp only [PacketFormula.atoms, List.not_mem_nil, false_or] at ha
  obtain ⟨q, _, hq⟩ := (triangular_scope sign band m l).2 a ha
  exact ⟨q, hq⟩

private def backgroundPower (sign : Bool) (band : Fin m) (tau : TaylorTerm m band.val) :
    PacketFormula C :=
  .exp (PacketFormula.sum (List.ofFn fun l : Fin m =>
    PacketFormula.mul (.constant (tau.background l : ℂ)) (.atom (.background sign band l))))

private theorem backgroundPower_admissible (sign : Bool) (band : Fin m)
    (tau : TaylorTerm m band.val) :
    formulaSourceAdmissible (backgroundPower (C := C) sign band tau) := by
  simp only [backgroundPower, formulaSourceAdmissible]
  refine admissible_sum _ ?_
  intro f hf
  rw [List.mem_ofFn] at hf
  obtain ⟨l, rfl⟩ := hf
  exact admissible_mul (by simp [formulaSourceAdmissible]) (by simp [formulaSourceAdmissible])

private theorem backgroundPower_atoms (sign : Bool) (band : Fin m)
    (tau : TaylorTerm m band.val) {a : PacketAtom C}
    (ha : a ∈ (backgroundPower (C := C) sign band tau).atoms) :
    ∃ l : Fin m, a = PacketAtom.background sign band l := by
  simp only [backgroundPower] at ha
  simp only [PacketFormula.atoms] at ha
  rw [atoms_sum] at ha
  obtain ⟨f, hf, ha⟩ := ha
  rw [List.mem_ofFn] at hf
  obtain ⟨l, rfl⟩ := hf
  rw [mem_mul_atoms] at ha
  simp only [PacketFormula.atoms, List.mem_singleton, List.not_mem_nil, false_or] at ha
  exact ⟨l, ha⟩

private def factorProduct (sign : Bool) (band : Fin m) (tau : TaylorTerm m band.val) :
    List (PacketFormula C) :=
  tau.factors.map fun f =>
    PacketFormula.atom (PacketAtom.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)

private def factorProductFormula (sign : Bool) (band : Fin m) (tau : TaylorTerm m band.val) :
    PacketFormula C :=
  (factorProduct sign band tau).foldr PacketFormula.mul (.constant 1)

private theorem factorProduct_admissible (sign : Bool) (band : Fin m)
    (tau : TaylorTerm m band.val) :
    formulaSourceAdmissible (factorProductFormula (C := C) sign band tau) := by
  simp only [factorProductFormula]
  apply admissible_foldr_mul
  intro f hf
  rw [factorProduct, List.mem_map] at hf
  obtain ⟨_, _, rfl⟩ := hf
  simp [formulaSourceAdmissible]

private theorem factorProduct_atoms (sign : Bool) (band : Fin m)
    (tau : TaylorTerm m band.val) {a : PacketAtom C}
    (ha : a ∈ (factorProductFormula (C := C) sign band tau).atoms) :
    ∃ (l : Fin m) (alpha : Space band.val), (l, alpha) ∈ tau.factors ∧
      a = PacketAtom.backgroundRaw l sign ⟨band.castSucc, alpha⟩ := by
  simp only [factorProductFormula] at ha
  rw [atoms_foldr_mul] at ha
  obtain ⟨f, hf, ha⟩ := ha
  rw [factorProduct, List.mem_map] at hf
  obtain ⟨p, hp, rfl⟩ := hf
  simp only [PacketFormula.atoms, List.mem_singleton] at ha
  exact ⟨p.1, p.2, hp, ha⟩

private theorem term_admissible (sign : Bool) (band : Fin m) (tau : TaylorTerm m band.val) :
    formulaSourceAdmissible (sourceTaylorTermFormula C sign band tau) := by
  simp only [sourceTaylorTermFormula, formulaSourceAdmissible]
  refine ⟨⟨⟨trivial, factorProduct_admissible sign band tau⟩,
    backgroundPower_admissible sign band tau⟩, bandMonomial_admissible sign band tau.rate⟩

private theorem term_atoms (sign : Bool) (band : Fin m)
    (terms : List (TaylorTerm m band.val)) {tau : TaylorTerm m band.val} (hτ : tau ∈ terms)
    {a : PacketAtom C} (ha : a ∈ (sourceTaylorTermFormula C sign band tau).atoms) :
    (∃ l : Fin m, a = PacketAtom.background sign band l) ∨
      ∃ (l : Fin m) (alpha : Space band.val), (l, alpha) ∈ termFactors terms ∧
        a = PacketAtom.backgroundRaw l sign ⟨band.castSucc, alpha⟩ := by
  rw [sourceTaylorTermFormula, mem_mul_atoms, mem_mul_atoms, mem_mul_atoms] at ha
  simp only [PacketFormula.atoms, List.not_mem_nil, false_or] at ha
  rcases ha with (ha | ha) | ha
  · obtain ⟨l, alpha, hf, rfl⟩ := factorProduct_atoms sign band tau ha
    exact Or.inr ⟨l, alpha, mem_termFactors hτ hf, rfl⟩
  · obtain ⟨l, rfl⟩ := backgroundPower_atoms sign band tau ha
    exact Or.inl ⟨l, rfl⟩
  · obtain ⟨l, rfl⟩ := bandMonomial_atoms sign band tau.rate ha
    exact Or.inl ⟨l, rfl⟩

end

/-- Apply the triangular scale scope and inspect the finite products/sums.
The only additional atoms are exactly the listed original background-atlas
factors. No logarithm, cutoff, new label or derivative-input node is introduced.
Source: 04-calculus.tex:315–354,407–452. -/
theorem sourceTaylorSeriesFormula_scope {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (terms : List (TaylorTerm m band.val)) :
    formulaSourceAdmissible (sourceTaylorSeriesFormula C sign band terms) ∧
      ∀ a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms,
        (∃ l : Fin m, a = PacketAtom.background sign band l) ∨
          ∃ (l : Fin m) (alpha : Space band.val), (l, alpha) ∈ termFactors terms ∧
            a = PacketAtom.backgroundRaw l sign ⟨band.castSucc, alpha⟩ := by
  constructor
  · simp only [sourceTaylorSeriesFormula]
    refine admissible_sum _ ?_
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨tau, _, rfl⟩ := hf
    exact term_admissible sign band tau
  · intro a ha
    simp only [sourceTaylorSeriesFormula] at ha
    rw [atoms_sum] at ha
    obtain ⟨f, hf, ha⟩ := ha
    rw [List.mem_map] at hf
    obtain ⟨tau, hτ, rfl⟩ := hf
    exact term_atoms sign band terms hτ ha

end Hilbert16.ExponentialMonomial
