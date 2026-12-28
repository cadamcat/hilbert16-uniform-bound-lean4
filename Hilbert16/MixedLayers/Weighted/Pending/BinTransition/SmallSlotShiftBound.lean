import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
/-!
# Small clock shifts move the small-damping arguments a little

Shifting the ordinary parts of the two clocks by `v` with `‖v‖ ≤ ρ ≤ 1` moves every small-damping argument by at most a
constant times `ρ` times a common bound of the arguments. Source: `08-mixed.tex:105–127,691–705,1130–1135`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- `‖exp x - 1‖ ≤ ‖x‖ e^c` whenever `‖x‖ ≤ c`. -/
private lemma norm_exp_sub_one_le_of_norm_le {x : ℂ} {c : ℝ} (hx : ‖x‖ ≤ c) :
    ‖Complex.exp x - 1‖ ≤ ‖x‖ * Real.exp c := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp x 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (norm_nonneg _))

/-- Bound for `x e^a - x` with `‖x‖ ≤ s` and `‖a‖ ≤ c ρ ≤ c`: the difference is `x (e^a - 1)`, of norm at most
`c ρ s e^c`. -/
private lemma norm_mul_exp_sub_le {x a : ℂ} {c ρ s : ℝ} (hc : 0 ≤ c) (hρ1 : ρ ≤ 1)
    (hs : 0 ≤ s) (hx : ‖x‖ ≤ s) (ha : ‖a‖ ≤ c * ρ) :
    ‖x * Complex.exp a - x‖ ≤ c * ρ * s * Real.exp c := by
  have ha' : ‖a‖ ≤ c := ha.trans (mul_le_of_le_one_right hc hρ1)
  have h1 : ‖Complex.exp a - 1‖ ≤ c * ρ * Real.exp c :=
    (norm_exp_sub_one_le_of_norm_le ha').trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos c).le)
  have h2 : x * Complex.exp a - x = x * (Complex.exp a - 1) := by ring
  rw [h2, norm_mul]
  calc ‖x‖ * ‖Complex.exp a - 1‖ ≤ s * (c * ρ * Real.exp c) := mul_le_mul hx h1 (norm_nonneg _) hs
    _ = c * ρ * s * Real.exp c := by ring

/-- The bound for `(x + w D) e^a - x` with `‖x‖ ≤ s`, `‖w‖ ≤ ρ`, `‖D‖ ≤ s` and `‖a‖ ≤ c ρ`. -/
private lemma norm_shiftOrdinary_sub_le {x w D a : ℂ} {c ρ s : ℝ} (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hs : 0 ≤ s) (hx : ‖x‖ ≤ s) (hw : ‖w‖ ≤ ρ) (hD : ‖D‖ ≤ s) (ha : ‖a‖ ≤ c * ρ) :
    ‖(x + w * D) * Complex.exp a - x‖ ≤ c * ρ * s * Real.exp c + ρ * s * Real.exp c := by
  have ha' : ‖a‖ ≤ c := ha.trans (mul_le_of_le_one_right hc hρ1)
  have hexp : ‖Complex.exp a‖ ≤ Real.exp c :=
    (Complex.norm_exp_le_exp_norm a).trans (Real.exp_le_exp.mpr ha')
  have h2 : (x + w * D) * Complex.exp a - x = (x * Complex.exp a - x) + w * D * Complex.exp a := by ring
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add (norm_mul_exp_sub_le hc hρ1 hs hx ha) ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul hw hD (norm_nonneg _) hρ0) hexp (norm_nonneg _) (mul_nonneg hρ0 hs)

/-- The bound for `(x + w D) - x` with `‖w‖ ≤ ρ` and `‖D‖ ≤ s`. -/
private lemma norm_add_mul_sub_le {x w D : ℂ} {ρ s : ℝ} (hρ0 : 0 ≤ ρ) (hw : ‖w‖ ≤ ρ) (hD : ‖D‖ ≤ s) :
    ‖x + w * D - x‖ ≤ ρ * s := by
  have h : x + w * D - x = w * D := by ring
  rw [h, norm_mul]
  exact mul_le_mul hw hD (norm_nonneg _) hρ0

/-- The norm of a two-term linear combination with coefficients `p`, `q` and arguments of norm at most `ρ`. -/
private lemma norm_lin_le {p q V₁ V₂ : ℂ} {ρ : ℝ} (h₁ : ‖V₁‖ ≤ ρ) (h₂ : ‖V₂‖ ≤ ρ) :
    ‖p * V₁ + q * V₂‖ ≤ (‖p‖ + ‖q‖) * ρ := by
  calc ‖p * V₁ + q * V₂‖ ≤ ‖p * V₁‖ + ‖q * V₂‖ := norm_add_le _ _
    _ = ‖p‖ * ‖V₁‖ + ‖q‖ * ‖V₂‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖p‖ * ρ + ‖q‖ * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)) (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    _ = (‖p‖ + ‖q‖) * ρ := by ring

/-- A clock shift of a pair is bounded by the pair's norm. -/
private lemma norm_fastClockShift_le (v : ℂ × ℂ) (c' : Fin 2) : ‖fastClockShift v c'‖ ≤ ‖v‖ := by
  unfold fastClockShift
  split_ifs
  · exact norm_fst_le v
  · exact norm_snd_le v

/-- A clock shift of size at most `ρ ≤ 1` moves each small-damping argument by at most `Ks ρ s`, where `s` bounds all
arguments.

Proof sketch. Cases on `((fastSlotEquiv g).symm t).1` in `smallSlotShift` (`Weighted/SmallPresentation.lean:117`) and
`fastSlotShift` (`Weighted/FastPresentationValues.lean:161`), with `|fastClockShift v c| ≤ ‖v‖ ≤ ρ`
(`fastClockShift v c` is `v.1` or `v.2`, `norm_fst_le`, `norm_snd_le`): `charge`, `shift`, `shiftNode l` multiply the
argument by `exp a` with `‖a‖ ≤ c ρ`, `c := |fastChargeWeight ν| + |σ ω| + |ω|` (`σ = mixedSmallSlopeShift S ν`,
`ω = smallOmega S`), and `‖exp a - 1‖ ≤ ‖a‖ exp ‖a‖ ≤ c ρ e^c` (`Complex.norm_exp_sub_one_le` needs `‖a‖ ≤ 1`; otherwise
use the power series bound `‖exp a - 1‖ ≤ ‖a‖ exp ‖a‖`); `shiftOrdinary`:
`(z_t + v_o D) exp a - z_t = z_t (exp a - 1) + v_o D exp a`, at most `s c ρ e^c + ρ s e^c`; `thetaOrdinary c'`: the
increment `v_{c'} · (leadInverse c')` is at most `ρ s`; every other slot does not move. Take
`Ks := (c + 1) e^c + 1`. Source: `08-mixed.tex:105–127,691–705,1130–1135`. -/
theorem smallBin_slotShift_sub_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ν : ℝ) :
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ (ρ s : ℝ), 0 ≤ ρ → ρ ≤ 1 → 0 ≤ s →
      ∀ (v : ℂ × ℂ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ),
        ‖v‖ ≤ ρ → (∀ t, ‖z t‖ ≤ s) →
          ∀ t, ‖smallSlotShift g ν v z t - z t‖ ≤ Ks * ρ * s := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ‖(fastChargeWeight ν : ℂ)‖ +
      ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ + ‖((smallOmega S : ℝ) : ℂ)‖ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hα : ‖(fastChargeWeight ν : ℂ)‖ + ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ ≤ c := by
    rw [hc]; linarith [norm_nonneg ((smallOmega S : ℝ) : ℂ)]
  have hω : ‖((smallOmega S : ℝ) : ℂ)‖ ≤ c := by
    rw [hc]
    linarith [norm_nonneg (fastChargeWeight ν : ℂ), norm_nonneg ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ))]
  refine ⟨(c + 1) * Real.exp c + 1, add_nonneg (mul_nonneg (by linarith) (Real.exp_pos c).le) zero_le_one, ?_⟩
  intro ρ s hρ0 hρ1 hs0 v z hv hz t
  have hcl : ∀ c' : Fin 2, ‖fastClockShift v c'‖ ≤ ρ := fun c' => (norm_fastClockShift_le v c').trans hv
  have hE : 0 ≤ Real.exp c := (Real.exp_pos c).le
  have hρs : 0 ≤ ρ * s := mul_nonneg hρ0 hs0
  have hK : ((c + 1) * Real.exp c + 1) * ρ * s = c * ρ * s * Real.exp c + ρ * s * Real.exp c + ρ * s := by
    ring
  have hA : 0 ≤ c * ρ * s * Real.exp c := mul_nonneg (mul_nonneg (mul_nonneg hc0 hρ0) hs0) hE
  have hB : 0 ≤ ρ * s * Real.exp c := mul_nonneg hρs hE
  have hKρs : 0 ≤ ((c + 1) * Real.exp c + 1) * ρ * s := by rw [hK]; linarith
  unfold smallSlotShift fastSlotShift
  cases hk : ((fastSlotEquiv g).symm t).1 with
  | charge =>
    dsimp only
    refine (norm_mul_exp_sub_le hc0 hρ1 hs0 (hz t) ?_).trans ?_
    · refine (norm_lin_le (hcl d) (hcl (otherMixedClock d))).trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right hα hρ0
    · rw [hK]; linarith
  | shift =>
    dsimp only
    refine (norm_mul_exp_sub_le hc0 hρ1 hs0 (hz t) ?_).trans ?_
    · simp only [norm_mul, norm_neg]
      exact mul_le_mul hω (hcl _) (norm_nonneg _) hc0
    · rw [hK]; linarith
  | shiftNode l =>
    dsimp only
    refine (norm_mul_exp_sub_le hc0 hρ1 hs0 (hz t) ?_).trans ?_
    · simp only [norm_mul, norm_neg]
      exact mul_le_mul hω (hcl _) (norm_nonneg _) hc0
    · rw [hK]; linarith
  | shiftOrdinary =>
    dsimp only
    refine (norm_shiftOrdinary_sub_le hc0 hρ0 hρ1 hs0 (hz t) (hcl _) (hz _) ?_).trans ?_
    · simp only [norm_mul, norm_neg]
      exact mul_le_mul hω (hcl _) (norm_nonneg _) hc0
    · rw [hK]; linarith
  | inverse =>
    dsimp only
    rw [sub_self, norm_zero]
    exact hKρs
  | thetaNode c' l =>
    dsimp only
    rw [sub_self, norm_zero]
    exact hKρs
  | thetaOrdinary c' =>
    dsimp only
    refine (norm_add_mul_sub_le hρ0 (hcl c') (hz _)).trans ?_
    rw [hK]; linarith
  | leadInverse c' =>
    dsimp only
    rw [sub_self, norm_zero]
    exact hKρs

end Hilbert16.MixedLayers
