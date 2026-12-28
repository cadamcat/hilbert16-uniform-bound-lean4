import Hilbert16.TerminalAnnuli.LogLayerField
/-!
# Three-way layer indices and integer charge weights

Three disjoint finite sets covering the profile indices give an equivalence
between the tagged sum of their sizes and the profile indices, each block
enumerated in increasing order. Rational clock powers have a common positive
denominator, which turns their absolute values into integer charge weights.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

variable {r : ℕ}

/-- The enumeration of three disjoint covering index sets. -/
def triFun (Lf Rf S0 : Finset (Fin r)) : Fin Lf.card ⊕ (Fin Rf.card ⊕ Fin S0.card) → Fin r
  | .inl i => (Lf.orderIsoOfFin rfl i).1
  | .inr (.inl i) => (Rf.orderIsoOfFin rfl i).1
  | .inr (.inr s) => (S0.orderIsoOfFin rfl s).1

theorem triFun_bijective (Lf Rf S0 : Finset (Fin r))
    (hcov : ∀ j, j ∈ Lf ∨ j ∈ Rf ∨ j ∈ S0)
    (hLR : Disjoint Lf Rf) (hLS : Disjoint Lf S0) (hRS : Disjoint Rf S0) :
    Function.Bijective (triFun Lf Rf S0) := by
  have mL : ∀ i, (Lf.orderIsoOfFin rfl i).1 ∈ Lf := fun i => (Lf.orderIsoOfFin rfl i).2
  have mR : ∀ i, (Rf.orderIsoOfFin rfl i).1 ∈ Rf := fun i => (Rf.orderIsoOfFin rfl i).2
  have mS : ∀ i, (S0.orderIsoOfFin rfl i).1 ∈ S0 := fun i => (S0.orderIsoOfFin rfl i).2
  constructor
  · intro x y hxy
    rcases x with i | i | s <;> rcases y with i' | i' | s' <;>
      simp only [triFun] at hxy
    · exact congrArg Sum.inl ((Lf.orderIsoOfFin rfl).injective (Subtype.ext hxy))
    · exact absurd (hxy ▸ mL i) (fun hh => Finset.disjoint_left.mp hLR hh (mR i'))
    · exact absurd (hxy ▸ mL i) (fun hh => Finset.disjoint_left.mp hLS hh (mS s'))
    · exact absurd (hxy ▸ mR i) (fun hh => Finset.disjoint_left.mp hLR (mL i') hh)
    · exact congrArg (fun z => Sum.inr (Sum.inl z))
        ((Rf.orderIsoOfFin rfl).injective (Subtype.ext hxy))
    · exact absurd (hxy ▸ mR i) (fun hh => Finset.disjoint_left.mp hRS hh (mS s'))
    · exact absurd (hxy ▸ mS s) (fun hh => Finset.disjoint_left.mp hLS (mL i') hh)
    · exact absurd (hxy ▸ mS s) (fun hh => Finset.disjoint_left.mp hRS (mR i') hh)
    · exact congrArg (fun z => Sum.inr (Sum.inr z))
        ((S0.orderIsoOfFin rfl).injective (Subtype.ext hxy))
  · intro j
    rcases hcov j with h | h | h
    · exact ⟨.inl ((Lf.orderIsoOfFin rfl).symm ⟨j, h⟩), by simp [triFun]⟩
    · exact ⟨.inr (.inl ((Rf.orderIsoOfFin rfl).symm ⟨j, h⟩)), by simp [triFun]⟩
    · exact ⟨.inr (.inr ((S0.orderIsoOfFin rfl).symm ⟨j, h⟩)), by simp [triFun]⟩

/-- The three-way index equivalence. -/
def triEquiv (Lf Rf S0 : Finset (Fin r)) (hcov : ∀ j, j ∈ Lf ∨ j ∈ Rf ∨ j ∈ S0)
    (hLR : Disjoint Lf Rf) (hLS : Disjoint Lf S0) (hRS : Disjoint Rf S0) :
    Fin Lf.card ⊕ (Fin Rf.card ⊕ Fin S0.card) ≃ Fin r :=
  Equiv.ofBijective _ (triFun_bijective Lf Rf S0 hcov hLR hLS hRS)

@[simp] theorem triEquiv_apply (Lf Rf S0 : Finset (Fin r))
    (hcov : ∀ j, j ∈ Lf ∨ j ∈ Rf ∨ j ∈ S0)
    (hLR : Disjoint Lf Rf) (hLS : Disjoint Lf S0) (hRS : Disjoint Rf S0)
    (x : Fin Lf.card ⊕ (Fin Rf.card ⊕ Fin S0.card)) :
    triEquiv Lf Rf S0 hcov hLR hLS hRS x = triFun Lf Rf S0 x := rfl

/-- Rational clock powers have a common denominator turning them into
integer charge weights. -/
theorem exists_charge_weights (aq : Fin r → ℚ) :
    ∃ Da : ℕ, 0 < Da ∧ ∃ w : Fin r → ℕ,
      (∀ j, (w j : ℝ) = (Da : ℝ) * |(aq j : ℝ)|) ∧ ∀ j, aq j ≠ 0 → 0 < w j := by
  refine ⟨∏ i, (aq i).den, Finset.prod_pos fun i _ => (aq i).den_pos, ?_⟩
  have hdvd : ∀ j, (aq j).den ∣ ∏ i, (aq i).den := fun j =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose c hc using hdvd
  refine ⟨fun j => ((c j : ℤ) * (aq j).num).natAbs, fun j => ?_, fun j hj => ?_⟩
  · have hq : ((aq j).den : ℚ) * aq j = (aq j).num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num (aq j)
    have hreal : (((∏ i, (aq i).den : ℕ) : ℝ)) * (aq j : ℝ) =
        (((c j : ℤ) * (aq j).num : ℤ) : ℝ) := by
      rw [hc j]
      have : (((aq j).den * c j : ℕ) : ℝ) * (aq j : ℝ) =
          (c j : ℝ) * ((((aq j).den : ℚ) * aq j : ℚ) : ℝ) := by
        push_cast; ring
      rw [this, hq]
      push_cast; ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← hreal, abs_mul, Nat.abs_cast]
  · apply Int.natAbs_pos.mpr
    have hc0 : c j ≠ 0 := by
      intro h0
      have := hc j
      rw [h0, mul_zero] at this
      exact (Finset.prod_pos fun i _ => (aq i).den_pos).ne' this
    exact mul_ne_zero (by exact_mod_cast hc0) (Rat.num_ne_zero.mpr hj)

#print axioms triEquiv
#print axioms exists_charge_weights

end Hilbert16.TerminalAnnuli
