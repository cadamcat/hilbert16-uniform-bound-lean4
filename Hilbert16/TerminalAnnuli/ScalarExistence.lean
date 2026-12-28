import Mathlib.Analysis.ODE.ExistUnique
/-! # Full-interval scalar existence for bounded Lipschitz fields

A globally bounded state extension permits one Picard construction on
a larger time interval, so the original endpoints have actual derivatives.
The clamped field keeps trajectories inside a prescribed tube.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric
open scoped NNReal

/-- A globally bounded state extension permits one Picard construction on
a larger time interval, so the original endpoints have actual derivatives. -/
theorem exists_scalar_solution_on_unit_interval (f : ℝ → ℝ → ℝ) (L K : ℝ≥0)
    (hLip : ∀ t ∈ Icc (-1 : ℝ) 2, LipschitzWith K (f t))
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Icc (-1 : ℝ) 2))
    (hbound : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ v, |f t v| ≤ L) (v₀ : ℝ) :
    ∃ v : ℝ → ℝ, v 0 = v₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (f t (v t)) t := by
  let t₀ : Icc (-1 : ℝ) 2 := ⟨0, by constructor <;> norm_num⟩
  have hpicard : IsPicardLindelof f t₀ v₀ (2 * L) 0 L K := by
    constructor
    · intro t ht
      exact (hLip t ht).lipschitzOnWith
    · intro v hv
      exact hcont v
    · intro t ht v hv
      simpa only [Real.norm_eq_abs] using hbound t ht v
    · norm_num [t₀, mul_comm]
  obtain ⟨v, hv₀, hv⟩ := hpicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨v, hv₀, ?_⟩
  intro t ht
  have hinner : t ∈ Ioo (-1 : ℝ) 2 := by constructor <;> linarith only [ht.1, ht.2]
  exact (hv t (Ioo_subset_Icc_self hinner)).hasDerivAt (Icc_mem_nhds hinner.1 hinner.2)

def scalarClamp (a b : ℝ) (hab : a ≤ b) (x : ℝ) : ℝ := Set.projIcc a b hab x

theorem scalarClamp_mem (a b : ℝ) (hab : a ≤ b) (x : ℝ) :
    scalarClamp a b hab x ∈ Icc a b := (Set.projIcc a b hab x).property

theorem scalarClamp_eq_self (a b : ℝ) (hab : a ≤ b) {x : ℝ} (hx : x ∈ Icc a b) :
    scalarClamp a b hab x = x := by simp only [scalarClamp, Set.projIcc_of_mem hab hx]

theorem scalarClamp_lipschitz (a b : ℝ) (hab : a ≤ b) :
    LipschitzWith 1 (scalarClamp a b hab) := by
  simpa only [one_mul, scalarClamp, Function.comp_def] using!
    (LipschitzWith.subtype_val (Set.Icc a b)).comp (LipschitzWith.projIcc hab)

#print axioms exists_scalar_solution_on_unit_interval
#print axioms scalarClamp_lipschitz

end Hilbert16.TerminalAnnuli
