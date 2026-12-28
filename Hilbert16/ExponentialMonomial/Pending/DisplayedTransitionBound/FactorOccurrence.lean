import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Exact multiplicities of original finite atlas factor products -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d : ℕ}

/-- Every finite factor product occurrence has coefficient one and exactly
one raw factor for each parent factor occurrence, including repetitions. -/
theorem BandExpansion.factorProduct_occurrence_data
    (K : BandChildren m d) (τ : TaylorTerm m d)
    (p : ℝ × TaylorTerm m (d + 1)) (hp : p ∈ factorProduct K τ) :
    p.2.coeff = 1 ∧ p.2.factors.length = τ.factors.length := by
  have hfold : ∀ fs : List (Fin m × Space d), ∀ p ∈ fs.foldr
      (fun f acc => TaylorSeries.mul (factorSeries K f.1 f.2) acc) TaylorSeries.one,
      p.2.coeff = 1 ∧ p.2.factors.length = fs.length := by
    intro fs
    induction fs with
    | nil =>
        intro p hp
        obtain rfl := List.mem_singleton.mp hp
        simp [TaylorTerm.one]
    | cons f fs ih =>
        intro p hp
        obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
        obtain ⟨hrc, hrn⟩ := ih r hr
        simp [TaylorTerm.mul, TaylorTerm.factor, hrc, hrn, Nat.add_comm]
  exact hfold τ.factors p hp

end Hilbert16.ExponentialMonomial
