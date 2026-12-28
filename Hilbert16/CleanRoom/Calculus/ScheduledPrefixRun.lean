import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.FormalRules
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixAdvance
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixCollision
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixStep
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Finite prefix requirements throughout the formal implicit recursion

After selecting one more coordinate the requirements at every earlier
depth stay fixed. Each later depth can recover the newly selected
coordinate from its own prefix. This gives one simultaneous finite
selection through the entire computation of a coefficient.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:245–306,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Filter

variable {m q s : ℕ} {R : Type*} [CommRing R] {ι : Type*}
  {H : ℕ → Filter ι} {D : ι → Subring R} {X : CoefficientArray m R} {ρ : ArrayRules m q R}
  {v : R}

theorem PrefixInputs.run (input : PrefixInputs ρ v s H D)
    (previous : ∀ p ≤ s, ∃ U, H p = 𝓟 U) (x : PrefixAt s H D X)
    (d : ℕ) (fits : s + d ≤ m) :
    ∃ E : ℕ → FlagExponent m → Set ι, (∀ p γ, E p γ ∈ H p) ∧
      ∀ ν i, (∀ p, i ∈ E p (cut p ν)) →
        ((ρ.solve v).run (exponentCoordinates m ν) s d X).coeff 0 ∈ D i := by
  classical
  induction d generalizing s H X with
  | zero =>
    obtain ⟨E, hE, x⟩ := x
    exact ⟨fun p _ => E p (cut p 0), fun p _ => hE p _, fun _ i h => x 0 (cut_zero _) i h⟩
  | succ d ih =>
    let j : Fin m := ⟨s, by omega⟩
    choose U active fresh step using fun a => input.advance (j := j) rfl x a
    have old (a : ℝ) (p : ℕ) (le : p ≤ s + 1) : ∃ V, fixPrefix H s (U a) p = 𝓟 V := by
      by_cases last : p = s + 1
      · exact ⟨U a, by simp only [fixPrefix, last, Function.update_self]⟩
      · rw [fixPrefix, Function.update_of_ne last]
        exact previous p (by omega)
    choose E hE paid using fun a => ih (fresh a) (old a) (step a) (by omega)
    let before (p : ℕ) := if hp : p ≤ s then (previous p hp).choose else univ
    have prior (p : ℕ) (hp : p ≤ s) : H p = 𝓟 (before p) := by
      simp only [before, dite_eq_left hp]
      exact (previous p hp).choose_spec
    let needs (p : ℕ) (γ : FlagExponent m) :=
      if p ≤ s then before p else
        if p = s + 1 then U (exponentCoordinates m γ j) else E (exponentCoordinates m γ j) p γ
    refine ⟨needs, ?_, ?_⟩
    · intro p γ
      unfold needs
      split_ifs with early next
      · rw [prior p early]
        exact mem_principal_self _
      · subst p
        exact active _
      · have member := hE (exponentCoordinates m γ j) p γ
        rwa [fixPrefix, Function.update_of_ne next] at member
    · intro ν i hi
      let a := exponentCoordinates m ν j
      rw [ArrayRules.run, dite_eq_left j.isLt]
      apply paid a ν i
      intro p
      have member := hE a p (cut p ν)
      have inNeeds := hi p
      by_cases early : p ≤ s
      · rw [fixPrefix, Function.update_of_ne (show p ≠ s + 1 by omega), prior p early] at member
        exact (mem_principal.mp member) (by simpa only [needs, ite_eq_left early] using inNeeds)
      · have here : j.val < p := lt_of_not_ge early
        have selected : exponentCoordinates m (cut p ν) j = a := by simp only [cut_coordinates, ite_eq_left here, a]
        simp only [needs, ite_eq_right early, selected] at inNeeds
        by_cases last : p = s + 1
        · rw [fixPrefix, last, Function.update_self] at member
          subst p
          exact (mem_principal.mp member) (by simpa using inNeeds)
        · simpa only [ite_eq_right last] using inNeeds

#print axioms PrefixInputs.run

end Hilbert16.CleanRoom.Series
