import Mathlib.Tactic.Linarith
import Hilbert16.Preparation.Statements
/-!
# Bases of analytic cylindrical cells

Every positive-dimensional analytic cell projects onto its supplied
analytic base. Graph values, intermediate points of bands and points in
unbounded regions give explicit witnesses for surjectivity.
-/

namespace Hilbert16.Preparation

open Set

/-- The parameter base of an analytic cylindrical cell is an analytic cell. -/
theorem IsAnalyticCell.parameterBase
    {n : ℕ} {C : Set (Space (n + 1))} (hC : IsAnalyticCell C) :
    IsAnalyticCell (parameterBase C) := by
  cases hC with
  | graph hB f _hf _ha =>
      convert hB using 1
      ext p
      simp [Hilbert16.Preparation.parameterBase]
  | band hB f g _hf _hg _haf _hag hlt =>
      convert hB using 1
      ext p
      simp only [Hilbert16.Preparation.parameterBase, mem_ofPred_eq,
        Fin.init_snoc, Fin.snoc_last]
      constructor
      · rintro ⟨t, hp, _⟩
        exact hp
      · intro hp
        have hfg := hlt p hp
        refine ⟨(f p + g p) / 2, hp, ?_, ?_⟩ <;> linarith
  | upperRegion hB f _hf _ha =>
      convert hB using 1
      ext p
      simp only [Hilbert16.Preparation.parameterBase, mem_ofPred_eq,
        Fin.init_snoc, Fin.snoc_last]
      constructor
      · rintro ⟨t, hp, _⟩
        exact hp
      · intro hp
        exact ⟨f p + 1, hp, by linarith⟩
  | lowerRegion hB f _hf _ha =>
      convert hB using 1
      ext p
      simp only [Hilbert16.Preparation.parameterBase, mem_ofPred_eq,
        Fin.init_snoc, Fin.snoc_last]
      constructor
      · rintro ⟨t, hp, _⟩
        exact hp
      · intro hp
        exact ⟨f p - 1, hp, by linarith⟩
  | cylinder hB =>
      convert hB using 1
      ext p
      simp [Hilbert16.Preparation.parameterBase]

end Hilbert16.Preparation
