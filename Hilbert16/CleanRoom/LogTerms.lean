import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.WidthTerms
import Hilbert16.Retest.PrefixSupport
/-! # The exponents of a previously corrected log remainder

The affine exponential contributes exponent zero. All the
negative orders of its product with an earlier correction
are therefore found among the terms of that correction.
Source: `05-elimination.tex:103–115,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} {S : Set (Space m)} {f : PacketFormula d n m k}

theorem log_separated (c : ℝ) (a : Space n) (f : PacketFormula d n m k) :
    LiftRequest.separated (.logUnit c a) f := by
  intro u hu v _ _
  obtain rfl := List.mem_singleton.mp hu
  exact Or.inl rfl

theorem log_terms (c : ℝ) (a : Space n) (f : PacketFormula d n m k) :
    ((logUnit c a).mul f).outerTerms = f.outerTerms := by
  simp [outerTerms, logUnit, products, List.map_map, Function.comp_def, joinTerm]

theorem log_inner (c : ℝ) (a : Space n) (γ : Space m)
    (h : γ ∈ (logUnit (d := d) (k := k) c a).innerExponents) : γ = 0 := by
  obtain ⟨l, mem, term⟩ := List.mem_flatten.mp h
  obtain ⟨_, rfl⟩ := List.mem_ofFn.mp mem
  exact List.mem_singleton.mp term

theorem within.log_mul (ps : List Instruction) (c : ℝ) (a : Space n)
    (cover : within S (f.exposed ps).exponents) :
    within S (((logUnit c a).mul f).exposed ps).exponents := by
  change within S (((logUnit c a).mul (f.exposed ps)).outerTerms ++
    ((logUnit c a).innerExponents ++ (f.exposed ps).innerExponents))
  rw [log_terms]
  constructor
  · intro γ mem
    rcases List.mem_append.mp (cover.1 γ mem) with outer | inner
    · exact List.mem_append_left _ outer
    · exact List.mem_append_right _ (List.mem_append_right _ inner)
  · intro γ mem neg
    rcases List.mem_append.mp mem with outer | inner
    · exact cover.2 γ (List.mem_append_left _ outer) neg
    rcases List.mem_append.mp inner with prior | saved
    · rw [log_inner (d := d) (k := k) c a γ prior, exponentOfCoordinates_zero] at neg
      exact False.elim (lt_irrefl _ neg)
    · exact cover.2 γ (List.mem_append_right _ saved) neg

#print axioms log_separated
#print axioms log_terms
#print axioms log_inner
#print axioms within.log_mul

end Hilbert16.CleanRoom.PacketFormula
