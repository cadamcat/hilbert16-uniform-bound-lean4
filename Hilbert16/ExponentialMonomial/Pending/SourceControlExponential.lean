import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.SourceFactorEnvelope
import Hilbert16.ExponentialMonomial.SourceFormulaControl
import Hilbert16.ExponentialMonomial.SubJetBounds
/-! # Exponential control with an actual exponential-value bound -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A larger logarithmic room preserves every recorded source coefficient. -/
private theorem formulaSourceEnvelope_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) (word : List (ComplexDerivativeSlot (n + k)))
    {G G' : ℝ} (hG : G ≤ G') :
    ∀ f : PacketFormula C, formulaSourceEnvelope v x word G f →
      formulaSourceEnvelope v x word G' f := by
  intro f
  induction f with
  | constant _ =>
    intro hf
    simp only [formulaSourceEnvelope] at hf ⊢
  | coordinate _ =>
    intro hf
    simp only [formulaSourceEnvelope] at hf ⊢
  | atom _ =>
    intro hf
    simp only [formulaSourceEnvelope] at hf ⊢
  | inv _ _ =>
    intro hf
    simp only [formulaSourceEnvelope] at hf ⊢
  | differentiate _ _ _ =>
    intro hf
    simp only [formulaSourceEnvelope] at hf ⊢
  | add _ _ ihf ihg =>
    intro hf
    simp only [formulaSourceEnvelope] at hf ⊢
    exact ⟨ihf hf.1, ihg hf.2⟩
  | mul _ _ ihf ihg =>
    intro hf
    simp only [formulaSourceEnvelope] at hf ⊢
    exact ⟨ihf hf.1, ihg hf.2.1, fun u hu => (hf.2.2.1 u hu).trans hG,
      fun u hu => (hf.2.2.2 u hu).trans hG⟩
  | exp _ ih =>
    intro hf
    simp only [formulaSourceEnvelope] at hf ⊢
    exact ⟨ih hf.1, fun u hu => (hf.2.1 u hu).trans hG, hf.2.2.trans hG⟩

/-- `logPlusNorm` is at most the logarithm of a norm majorant at least `1`. -/
private theorem logPlusNorm_le_log_of_norm_le {z : ℂ} {B : ℝ}
    (hB : 1 ≤ B) (hz : ‖z‖ ≤ B) : logPlusNorm z ≤ Real.log B := by
  unfold logPlusNorm
  have hmax : max 1 ‖z‖ ≤ B := max_le hB hz
  exact (Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖))
    (lt_of_lt_of_le zero_lt_one hB)).mpr hmax

/-- Use subJetBound_exp with input subjets bounded by exp G and the supplied
actual exponential value bounded by exp Y. Its factorial and fixed derivative
powers have logarithmic size at most K times G+Y+1. The source-envelope field
uses that same explicit value bound, never a bound on the exponent alone.
Source: 04-calculus.tex:315–367,407–452. -/
theorem sourceFormulaControl_exp {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (f : PacketFormula C) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
        (U : Set (ComplexSpace (n + k))), IsOpen U →
      ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U →
      ∀ (x : ComplexSpace (n + k)), x ∈ U →
      ∀ (word : List (ComplexDerivativeSlot (n + k))), word.length ≤ N →
      ∀ (G Y : ℝ), 0 ≤ G → 0 ≤ Y → sourceFormulaControl f v x word G →
      logPlusNorm (Complex.exp (f.eval v x)) ≤ Y →
        sourceFormulaControl (.exp f) v x word (K * (G + Y + 1)) := by
  set K : ℝ := Real.log (N.factorial : ℝ) + (N : ℝ) + 1 with hKdef
  have hfact1 : (1 : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos N)
  have hlog0 : 0 ≤ Real.log (N.factorial : ℝ) := Real.log_nonneg hfact1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK : 1 ≤ K := by
    rw [hKdef]
    linarith [hlog0, hN0]
  refine ⟨K, hK, ?_⟩
  intro f v U hU hf x hx word hw G Y hG hY hctrl hExp
  unfold sourceFormulaControl at hctrl
  obtain ⟨hIn, hEnv⟩ := hctrl
  have hRoom : G ≤ K * (G + Y + 1) := by nlinarith [hK, hG, hY]
  have hYle : Y ≤ K * (G + Y + 1) := by nlinarith [hK, hG, hY]
  have hSub : SubJetBound (f.eval v) x word (Real.exp G) :=
    fun u hu => norm_le_exp_of_logPlusNorm (hIn u hu)
  have hexp := subJetBound_exp hU hf hx (Real.one_le_exp hG) hSub
  have hNormExp : ‖Complex.exp (f.eval v x)‖ ≤ Real.exp Y :=
    norm_le_exp_of_logPlusNorm hExp
  set B : ℝ := (N.factorial : ℝ) * (Real.exp G) ^ N * Real.exp Y
  have hB1 : 1 ≤ B := by
    have hp : (1 : ℝ) ≤ (Real.exp G) ^ N := one_le_pow₀ (Real.one_le_exp hG)
    have he : (1 : ℝ) ≤ Real.exp Y := Real.one_le_exp hY
    have hmid : (1 : ℝ) ≤ (N.factorial : ℝ) * (Real.exp G) ^ N := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (N.factorial : ℝ) * 1 := mul_le_mul hfact1 le_rfl zero_le_one (by positivity)
        _ ≤ (N.factorial : ℝ) * (Real.exp G) ^ N :=
          mul_le_mul_of_nonneg_left hp (by positivity)
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((N.factorial : ℝ) * (Real.exp G) ^ N) * 1 :=
        mul_le_mul hmid le_rfl zero_le_one (by positivity)
      _ ≤ ((N.factorial : ℝ) * (Real.exp G) ^ N) * Real.exp Y :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = B := by simp only [B]
  have hLogB : Real.log B = Real.log (N.factorial : ℝ) + (N : ℝ) * G + Y := by
    have hpow : (Real.exp G) ^ N = Real.exp ((N : ℝ) * G) := (Real.exp_nat_mul G N).symm
    have hBform : B = (N.factorial : ℝ) * Real.exp ((N : ℝ) * G) * Real.exp Y := by
      simp only [B, hpow]
    rw [hBform]
    have hf0 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    have he1 : Real.exp ((N : ℝ) * G) ≠ 0 := Real.exp_ne_zero ((N : ℝ) * G)
    have he2 : Real.exp Y ≠ 0 := Real.exp_ne_zero Y
    rw [Real.log_mul (mul_ne_zero hf0 he1) he2, Real.log_mul hf0 he1, Real.log_exp, Real.log_exp]
  have hAbs : Real.log B ≤ K * (G + Y + 1) := by
    rw [hLogB, hKdef]
    nlinarith [hlog0, hG, hY, hN0]
  have hCmp : (word.length.factorial : ℝ) * (Real.exp G) ^ word.length *
      ‖Complex.exp (f.eval v x)‖ ≤ B := by
    have hfac : (word.length.factorial : ℝ) ≤ (N.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hw
    have hpw : (Real.exp G) ^ word.length ≤ (Real.exp G) ^ N :=
      pow_le_pow_right₀ (Real.one_le_exp hG) hw
    have ha : 0 ≤ (Real.exp G) ^ word.length := by positivity
    have hb : 0 ≤ ‖Complex.exp (f.eval v x)‖ := norm_nonneg _
    have hc : 0 ≤ (N.factorial : ℝ) := by positivity
    have hd : 0 ≤ (Real.exp G) ^ N := by positivity
    calc
      (word.length.factorial : ℝ) * (Real.exp G) ^ word.length *
          ‖Complex.exp (f.eval v x)‖
          ≤ (N.factorial : ℝ) * (Real.exp G) ^ word.length *
            ‖Complex.exp (f.eval v x)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac ha) hb
      _ ≤ (N.factorial : ℝ) * (Real.exp G) ^ N * ‖Complex.exp (f.eval v x)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw hc) hb
      _ ≤ (N.factorial : ℝ) * (Real.exp G) ^ N * Real.exp Y :=
        mul_le_mul_of_nonneg_left hNormExp (mul_nonneg hc hd)
      _ = B := by
        simp only [B]
  unfold sourceFormulaControl
  refine ⟨?_, ?_⟩
  · intro u hu
    exact (logPlusNorm_le_log_of_norm_le hB1 ((hexp u hu).trans hCmp)).trans hAbs
  · simp only [formulaSourceEnvelope]
    refine ⟨formulaSourceEnvelope_mono v x word hRoom f hEnv, ?_, hExp.trans hYle⟩
    intro u hu
    exact (hIn u hu).trans hRoom

end Hilbert16.ExponentialMonomial
