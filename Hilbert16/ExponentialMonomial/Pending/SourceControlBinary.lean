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
/-! # Sum and product control of source formulas -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

private theorem logPlusNorm_le_of_norm_le_exp {z : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hz : ‖z‖ ≤ Real.exp B) : logPlusNorm z ≤ B := by
  unfold logPlusNorm
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hB) hz

private theorem subJetBound_of_formulaSubJetLogBound
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {f : PacketFormula C}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    {word : List (ComplexDerivativeSlot (n + k))} {G : ℝ}
    (h : formulaSubJetLogBound f v x word G) :
    SubJetBound (f.eval v) x word (Real.exp G) :=
  fun u hu => norm_le_exp_of_logPlusNorm (h u hu)

/-- A larger logarithmic allowance keeps every recorded source coefficient. -/
private theorem formulaSourceEnvelope_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {G G' : ℝ} (hGG' : G ≤ G')
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    {word : List (ComplexDerivativeSlot (n + k))} {f : PacketFormula C}
    (h : formulaSourceEnvelope v x word G f) :
    formulaSourceEnvelope v x word G' f := by
  induction f with
  | constant _ => simp only [formulaSourceEnvelope] at h ⊢
  | coordinate _ => simp only [formulaSourceEnvelope] at h ⊢
  | atom _ => simp only [formulaSourceEnvelope] at h ⊢
  | inv _ _ => simp only [formulaSourceEnvelope] at h ⊢
  | differentiate _ _ _ => simp only [formulaSourceEnvelope] at h ⊢
  | add f g ihf ihg =>
    simp only [formulaSourceEnvelope] at h ⊢
    exact ⟨ihf h.1, ihg h.2⟩
  | mul f g ihf ihg =>
    simp only [formulaSourceEnvelope] at h ⊢
    exact ⟨ihf h.1, ihg h.2.1, fun u hu => (h.2.2.1 u hu).trans hGG',
      fun u hu => (h.2.2.2 u hu).trans hGG'⟩
  | exp f ih =>
    simp only [formulaSourceEnvelope] at h ⊢
    exact ⟨ih h.1, fun u hu => (h.2.1 u hu).trans hGG', h.2.2.trans hGG'⟩

private theorem binarySourceControl_absorb (N len : ℕ) (G : ℝ) (hG : 0 ≤ G) (hlen : len ≤ N) :
    (len : ℝ) * Real.log 2 + 2 * G ≤ (2 + (N : ℝ) * Real.log 2) * (G + 1) ∧
      Real.log 2 + G ≤ (2 + (N : ℝ) * Real.log 2) * (G + 1) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hlog2_le : Real.log 2 ≤ 2 := by
    have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlenR : (len : ℝ) ≤ N := by exact_mod_cast hlen
  have hcoeff : 0 ≤ (N : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg N) hlog2
  have hone : (1 : ℝ) ≤ G + 1 := by linarith
  have hsplit : (2 + (N : ℝ) * Real.log 2) * (G + 1) =
      2 * (G + 1) + ((N : ℝ) * Real.log 2) * (G + 1) :=
    add_mul 2 ((N : ℝ) * Real.log 2) (G + 1)
  have hlenLog : (len : ℝ) * Real.log 2 ≤ (N : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hlenR hlog2
  have habsorb : (N : ℝ) * Real.log 2 ≤ ((N : ℝ) * Real.log 2) * (G + 1) :=
    le_mul_of_one_le_right hcoeff hone
  have htwo : 2 * G ≤ 2 * (G + 1) := by linarith
  have hextra : 0 ≤ ((N : ℝ) * Real.log 2) * (G + 1) := mul_nonneg hcoeff (by linarith)
  constructor
  · rw [hsplit]
    linarith
  · rw [hsplit]
    linarith

/-- Convert the input log bounds to subjets bounded by exp G. Use the existing
subJetBound_add and subJetBound_mul on the original open smooth domain, and
return to logarithmic bounds. Unfold the source envelope and increase its
bound by monotonicity. One constant depends only on the derivative length.
Source: 04-calculus.tex:356–367,407–452. -/
theorem sourceFormulaControl_binary {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (f g : PacketFormula C) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
        (U : Set (ComplexSpace (n + k))), IsOpen U →
      ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U → ContDiffOn ℝ (⊤ : ℕ∞) (g.eval v) U →
      ∀ (x : ComplexSpace (n + k)), x ∈ U →
      ∀ (word : List (ComplexDerivativeSlot (n + k))), word.length ≤ N →
      ∀ (G : ℝ), 0 ≤ G → sourceFormulaControl f v x word G →
      sourceFormulaControl g v x word G →
        sourceFormulaControl (.add f g) v x word (K * (G + 1)) ∧
          sourceFormulaControl (.mul f g) v x word (K * (G + 1)) := by
  let K : ℝ := 2 + (N : ℝ) * Real.log 2
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hK : 1 ≤ K := by
    have hcoeff : 0 ≤ (N : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg N) hlog2
    linarith
  refine ⟨K, hK, ?_⟩
  intro f g v U hU hf hg x hx word hlen G hG hfC hgC
  rcases hfC with ⟨hfJet, hfEnv⟩
  rcases hgC with ⟨hgJet, hgEnv⟩
  have hle : G ≤ K * (G + 1) := by
    have hone : (1 : ℝ) ≤ G + 1 := by linarith
    have hmul : G + 1 ≤ K * (G + 1) := le_mul_of_one_le_left (by linarith) hK
    linarith
  have hKG0 : 0 ≤ K * (G + 1) := by
    have hK0 : 0 ≤ K := le_trans zero_le_one hK
    exact mul_nonneg hK0 (by linarith)
  have hfEnv' := formulaSourceEnvelope_mono hle hfEnv
  have hgEnv' := formulaSourceEnvelope_mono hle hgEnv
  have hfSub := subJetBound_of_formulaSubJetLogBound hfJet
  have hgSub := subJetBound_of_formulaSubJetLogBound hgJet
  have hAbsorb := binarySourceControl_absorb N word.length G hG hlen
  have hAddEval : (PacketFormula.add f g).eval v = fun y => f.eval v y + g.eval v y := rfl
  have hMulEval : (PacketFormula.mul f g).eval v = fun y => f.eval v y * g.eval v y := rfl
  have hAddEq : Real.exp G + Real.exp G = Real.exp (Real.log 2 + G) := by
    rw [← two_mul]
    conv_lhs =>
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.exp_add]
  have hAddBound : SubJetBound ((PacketFormula.add f g).eval v) x word
      (Real.exp (Real.log 2 + G)) := by
    simpa [hAddEval, hAddEq] using subJetBound_add hU hf hg hx hfSub hgSub
  have hMulEq : (2 : ℝ) ^ word.length * Real.exp G * Real.exp G =
      Real.exp ((word.length : ℝ) * Real.log 2 + 2 * G) := by
    have h2pow : (2 : ℝ) ^ word.length =
        Real.exp ((word.length : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) word.length)]
      rw [Real.log_pow]
    rw [h2pow, mul_assoc, ← Real.exp_add, ← two_mul, ← Real.exp_add]
  have hMulBound : SubJetBound ((PacketFormula.mul f g).eval v) x word
      (Real.exp ((word.length : ℝ) * Real.log 2 + 2 * G)) := by
    simpa [hMulEval, hMulEq] using subJetBound_mul hU hf hg hx hfSub hgSub
  have hJetF : formulaSubJetLogBound f v x word (K * (G + 1)) :=
    fun u hu => (hfJet u hu).trans hle
  have hJetG : formulaSubJetLogBound g v x word (K * (G + 1)) :=
    fun u hu => (hgJet u hu).trans hle
  refine ⟨?_, ?_⟩
  · refine ⟨fun u hu => ?_, hfEnv', hgEnv'⟩
    exact logPlusNorm_le_of_norm_le_exp hKG0
      ((hAddBound u hu).trans (Real.exp_le_exp.mpr hAbsorb.2))
  · refine ⟨fun u hu => ?_, hfEnv', hgEnv', hJetF, hJetG⟩
    exact logPlusNorm_le_of_norm_le_exp hKG0
      ((hMulBound u hu).trans (Real.exp_le_exp.mpr hAbsorb.1))

end Hilbert16.ExponentialMonomial
