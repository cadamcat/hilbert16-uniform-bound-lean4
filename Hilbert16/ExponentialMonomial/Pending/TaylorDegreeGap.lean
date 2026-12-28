import Hilbert16.ExponentialMonomial.Pending.TaylorPositiveMinExponent
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/- Source: 04-calculus.tex:245–277,315–346.
Show the folded minimum is positive from positivity of each exponent, then use
M/delta ≤ Nat.ceil(M/delta) and the additional 1 in taylorDegree. Multiply by
delta > 0. This handles arbitrary real M, including M ≤ 0.
-/
private theorem list_foldr_min_pos : ∀ l : List ℝ,
    (∀ a ∈ l, 0 < a) → 0 < l.foldr min 1 := by
  intro l
  induction l with
  | nil => intro; norm_num
  | cons a l ih =>
      intro h
      simp only [List.foldr_cons]
      apply lt_min
      · exact h a (by simp)
      · apply ih
        intro b hb
        exact h b (by simp [hb])

/-- cutoff lt degree minExponent.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.cutoff_lt_degree_minExponent
    (M : ℝ) (x : TaylorSeries m d) (hx : TaylorSeries.Positive x) :
    M < (TaylorSeries.taylorDegree M x : ℝ) * TaylorSeries.minExponent x := by
  let δ := TaylorSeries.minExponent x
  have hδ : 0 < δ := by
    dsimp [δ, TaylorSeries.minExponent]
    have hlist : ∀ a ∈ x.map Prod.fst, 0 < a := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact hx p hp
    exact list_foldr_min_pos _ hlist
  have hceil : M / δ ≤ (Nat.ceil (M / δ) : ℝ) := Nat.le_ceil _
  have hM : M ≤ (Nat.ceil (M / δ) : ℝ) * δ :=
    (div_le_iff₀ hδ).mp hceil
  dsimp [TaylorSeries.taylorDegree]
  push_cast
  linarith

end Hilbert16.ExponentialMonomial
