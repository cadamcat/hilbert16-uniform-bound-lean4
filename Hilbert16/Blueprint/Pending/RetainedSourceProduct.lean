import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# A supported source times a factor of controlled size, with a retained precision fraction
-/

noncomputable section

namespace Hilbert16.Blueprint

/- Task sheet. Source: 04-calculus.tex:416–429,433–452 (factor losses of size o(V_j) are absorbed
after the join precision is fixed; any fixed fraction of the precision is retained);
03-separation.tex:197–202.
Idea: put `s'.value z := f z * s.value z`, keep `mechanism`, `cost`, `costLower` and their
comparisons, `precision := lam * s.precision`, `prefactor := s.prefactor * Real.exp c`. Support:
`Function.support_mul` gives `⊆ support s.value ⊆ region`. Estimate at a room point with the
threshold ready: if `s.value z = 0` both sides are `0 ≤ …`; otherwise
`‖f z‖ ≤ Real.exp (logPlusNorm (f z))` (`logPlusNorm`, `Real.add_one_le_exp`/`Real.exp_log` on
`max 1 ‖f z‖`) and `hf` give `‖f z * s.value z‖ ≤ exp ((1 - lam) p U + c) · P · exp (-p U)
= P · exp c · exp (-(lam p) U)`.
Constants: `lam ∈ (0, 1]`, `c` as given.
-/
private lemma norm_le_exp_of_logPlusNorm_le {z : ℂ} {B : ℝ} (h : logPlusNorm z ≤ B) :
    ‖z‖ ≤ Real.exp B := by
  calc ‖z‖ ≤ Real.exp (logPlusNorm z) := by
        rw [logPlusNorm, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
        exact le_max_right _ _
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

/-- A supported source multiplied by a factor whose logarithmic size on the
source's active points is at most the fraction `1 - lam` of its precision times
its cost plus a constant is a supported source of the same mechanism and cost,
with precision `lam` times the old one and prefactor `exp c` times the old one.
With `lam < 1` close to one this keeps the reserved part of a join precision
when the factor losses are `o(V_j)` (they are below `(1 - lam) · precision · V_j`
beyond a threshold).
Source: 04-calculus.tex:416–429,433–452; 03-separation.tex:197–202. -/
theorem PacketSource.retainedProduct {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (s : PacketSource E sign j H) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → s.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * s.precision * s.cost z + c) :
    ∃ s' : PacketSource E sign j H, s'.mechanism = s.mechanism ∧
      s'.value = (fun z => f z * s.value z) ∧ s'.cost = s.cost ∧ s'.costLower = s.costLower ∧
      s'.precision = lam * s.precision ∧ s'.prefactor = s.prefactor * Real.exp c := by
  refine ⟨{ mechanism := s.mechanism,
             value := fun z => f z * s.value z,
             support := ?_,
             cost := s.cost,
             costLower := s.costLower,
             costLower_positive := s.costLower_positive,
             cost_comparison := ?_,
             cost_positive := ?_,
             prefactor := s.prefactor * Real.exp c,
             prefactor_positive := mul_pos s.prefactor_positive (Real.exp_pos c),
             precision := lam * s.precision,
             precision_positive := mul_pos hlam s.precision_positive,
             estimate := ?_ }, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro z hz
    exact s.support (fun h => hz (by simp [h]))
  · intro z hz hReady hne
    exact s.cost_comparison z hz hReady (fun h => hne (by simp [h]))
  · intro z hz hReady hne
    exact s.cost_positive z hz hReady (fun h => hne (by simp [h]))
  · intro z hz hReady
    by_cases hv : s.value z = 0
    · simp only [hv, mul_zero, norm_zero]
      exact le_of_lt (mul_pos (mul_pos s.prefactor_positive (Real.exp_pos c))
        (Real.exp_pos _))
    · have hfnorm : ‖f z‖ ≤ Real.exp ((1 - lam) * s.precision * s.cost z + c) :=
        norm_le_exp_of_logPlusNorm_le (hf z hz hReady hv)
      rw [norm_mul]
      calc ‖f z‖ * ‖s.value z‖
          ≤ Real.exp ((1 - lam) * s.precision * s.cost z + c) *
              (s.prefactor * Real.exp (-s.precision * s.cost z)) :=
            mul_le_mul hfnorm (s.estimate z hz hReady) (norm_nonneg _)
              (Real.exp_pos _).le
        _ = s.prefactor * Real.exp (((1 - lam) * s.precision * s.cost z + c) +
              (-s.precision * s.cost z)) := by
            rw [show Real.exp ((1 - lam) * s.precision * s.cost z + c) *
                  (s.prefactor * Real.exp (-s.precision * s.cost z)) =
                s.prefactor * (Real.exp ((1 - lam) * s.precision * s.cost z + c) *
                  Real.exp (-s.precision * s.cost z)) by ring,
              ← Real.exp_add]
        _ = (s.prefactor * Real.exp c) * Real.exp (-(lam * s.precision) * s.cost z) := by
            rw [show ((1 - lam) * s.precision * s.cost z + c) + (-s.precision * s.cost z)
                = -(lam * s.precision) * s.cost z + c by ring,
              Real.exp_add]
            ring

end Hilbert16.Blueprint
