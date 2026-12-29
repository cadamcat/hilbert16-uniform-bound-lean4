import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideWords
/-! # The free decay inside the contours from a decay supply

After a free derivative with earliest free index `l`, every nonzero term of the cleaned zero-prefix packet at a band
`j ≤ l` has a strict positive first index `r` between `j` and the node of `l`, and separation bounds the jet by
`K exp (-c Re Z_r)` (named premise, along subsequences of ready inside points). At points ready at the level `q`, the
band logarithms are at least `q` and decrease along the bands by at least `q`, so `f_r ≥ f_l ≥ 0`; the retained
buffer gives `Re Z_r ≥ exp f_r / (1 + f_r) ^ N`. This beats `exp (weight f_l)` for every fixed weight.
Source: `04-calculus.tex:577–605`; `02-flags.tex:602–630`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {Lf Lc : ℝ}

/-- At the level `q` every band logarithm is at least `q`. -/
theorem rateGapLevelThreshold_log_ge {P : FreePath F} {u q : ℝ} (ready : (rateGapLevelThreshold m q).Ready P u) (j : Fin m) :
    q ≤ P.referenceLog j u := by
  have h := ready (RateExpression.logarithm j, q)
    (List.mem_map.mpr ⟨_, mem_allRateGapExpressions (Or.inl ⟨j, rfl⟩), rfl⟩)
  simpa [RateExpression.eval] using h

/-- At the level `q` an earlier band logarithm exceeds a later one by at least `q`. -/
theorem rateGapLevelThreshold_gap_ge {P : FreePath F} {u q : ℝ} (ready : (rateGapLevelThreshold m q).Ready P u) {i j : Fin m}
    (hij : i < j) : q ≤ P.referenceLog i u - P.referenceLog j u := by
  have h := ready (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), q)
    (List.mem_map.mpr ⟨_, mem_allRateGapExpressions (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))), rfl⟩)
  simp only [RateExpression.eval] at h
  linarith

/-- A decay `K exp (-c S)` with `S ≥ exp f / (1 + f) ^ N` beats `exp (w g)` for `0 ≤ g ≤ f` once `f` is large. -/
theorem exists_log_absorb (N : ℕ) (K w : ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ F₀ : ℝ, ∀ f g S : ℝ, F₀ ≤ f → g ≤ f → 0 ≤ g → Real.exp f / (1 + f) ^ N ≤ S →
      Real.exp (w * g) * (K * Real.exp (-c * S)) ≤ η := by
  set M : ℝ := max 0 (Real.log ((|K| + 1) / η)) with hMdef
  set F₁ : ℝ := ((N + 2 : ℕ) : ℝ) + ((N + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (((N + 2 : ℕ) : ℝ) + 1)
  set F₂ : ℝ := (|w| + M + 1) / c
  refine ⟨max (max F₁ F₂) 1, fun f g S hf hgf hg hS => ?_⟩
  have hf1 : 1 ≤ f := (le_max_right _ _).trans hf
  have hfF1 : F₁ ≤ f := ((le_max_left _ _).trans (le_max_left _ _)).trans hf
  have hfF2 : F₂ ≤ f := ((le_max_right _ _).trans (le_max_left _ _)).trans hf
  have hpow : (1 + f) ^ (N + 2) ≤ Real.exp f :=
    Hilbert16.ExponentialMonomial.one_add_pow_le_exp_of_ge (N + 2) (by linarith) hfF1
  have hbase : 0 < (1 + f) ^ N := pow_pos (by linarith) _
  have hsq : (1 + f) ^ 2 ≤ Real.exp f / (1 + f) ^ N := by
    rw [le_div_iff₀ hbase]
    calc (1 + f) ^ 2 * (1 + f) ^ N = (1 + f) ^ (N + 2) := by ring
      _ ≤ Real.exp f := hpow
  have hS2 : (1 + f) ^ 2 ≤ S := hsq.trans hS
  have hcF : |w| + M + 1 ≤ c * f := by
    have h := hfF2
    rw [div_le_iff₀ hc] at h
    linarith
  have hM0 : 0 ≤ M := le_max_left _ _
  have key : w * g + -c * S ≤ -M := by
    have h1 : w * g ≤ |w| * f :=
      (mul_le_mul_of_nonneg_right (le_abs_self w) hg).trans (mul_le_mul_of_nonneg_left hgf (abs_nonneg w))
    have h2 : c * (1 + f) ^ 2 ≤ c * S := mul_le_mul_of_nonneg_left hS2 hc.le
    have h3 : (|w| + M + 1) * f ≤ c * f * f := by
      have := mul_le_mul_of_nonneg_right hcF (by linarith : (0 : ℝ) ≤ f)
      linarith
    have h4 : c * f * f ≤ c * (1 + f) ^ 2 := by nlinarith
    nlinarith
  have hexpM : (|K| + 1) / η ≤ Real.exp M :=
    calc (|K| + 1) / η = Real.exp (Real.log ((|K| + 1) / η)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp M := Real.exp_le_exp.mpr (le_max_right _ _)
  have hprod : (|K| + 1) * Real.exp (-M) ≤ η := by
    have h := (div_le_iff₀ hη).1 hexpM
    calc (|K| + 1) * Real.exp (-M) ≤ Real.exp M * η * Real.exp (-M) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = η := by
          rw [mul_comm (Real.exp M) η, mul_assoc, ← Real.exp_add]
          simp
  calc Real.exp (w * g) * (K * Real.exp (-c * S)) ≤ |Real.exp (w * g) * (K * Real.exp (-c * S))| := le_abs_self _
    _ = |K| * Real.exp (w * g + -c * S) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), Real.exp_add]
        ring
    _ ≤ |K| * Real.exp (-M) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr key) (abs_nonneg K)
    _ ≤ (|K| + 1) * Real.exp (-M) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ η := hprod

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

end Hilbert16.CleanRoom
