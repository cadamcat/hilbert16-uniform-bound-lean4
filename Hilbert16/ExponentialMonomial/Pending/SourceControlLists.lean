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
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.ExponentialMonomial.TaylorTermJets
/-! # Finite sums and products of controlled source formulas -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Uniform multiplier for at most `M` formulas, differentiated to order at most `N`.
Each product position contributes a factor `2^N`, and the logarithm of that factor
is absorbed into a multiple of `G + 1`. -/
private def listControlConst (N M : ℕ) : ℝ :=
  max 1 ((M : ℝ) * (1 + (N : ℝ) * Real.log 2))

private theorem listControlConst_ge_one (N M : ℕ) : 1 ≤ listControlConst N M :=
  le_max_left _ _

private theorem listControlConst_mul_nonneg (N M : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    0 ≤ listControlConst N M * (G + 1) :=
  mul_nonneg (le_trans zero_le_one (listControlConst_ge_one N M)) (by linarith [hG])

private theorem listControlConst_absorbs (N M : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    G ≤ listControlConst N M * (G + 1) := by
  nlinarith [listControlConst_ge_one N M, hG]

private theorem listControl_nat_add_le (N M len : ℕ) {G : ℝ} (hl : len ≤ M) (hG : 0 ≤ G) :
    (len : ℝ) + G ≤ listControlConst N M * (G + 1) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hcoef : (1 : ℝ) ≤ 1 + (N : ℝ) * Real.log 2 := by
    linarith [mul_nonneg hN hlog2]
  have hM : (M : ℝ) ≤ listControlConst N M :=
    le_trans (le_mul_of_one_le_right hM0 hcoef) (le_max_right _ _)
  have hlen : (len : ℝ) ≤ (M : ℝ) := by exact_mod_cast hl
  have hK : (1 : ℝ) ≤ listControlConst N M := listControlConst_ge_one N M
  have hdiff : 0 ≤ (listControlConst N M - 1) * G := mul_nonneg (by linarith) hG
  linarith [hM, hlen]

private theorem nat_mul_exp_le (N M len : ℕ) {G : ℝ} (hl : len ≤ M) (hG : 0 ≤ G) :
    (len : ℝ) * Real.exp G ≤ Real.exp (listControlConst N M * (G + 1)) := by
  have hlenexp : (len : ℝ) ≤ Real.exp (len : ℝ) := by
    linarith [Real.add_one_le_exp (len : ℝ)]
  calc
    (len : ℝ) * Real.exp G ≤ Real.exp (len : ℝ) * Real.exp G :=
      mul_le_mul_of_nonneg_right hlenexp (Real.exp_pos _).le
    _ = Real.exp ((len : ℝ) + G) := by rw [← Real.exp_add]
    _ ≤ Real.exp (listControlConst N M * (G + 1)) :=
      Real.exp_le_exp.mpr (listControl_nat_add_le N M len hl hG)

private theorem prodBound_le_exp (N M wordLen len : ℕ) {G : ℝ}
    (hw : wordLen ≤ N) (hl : len ≤ M) (hG : 0 ≤ G) :
    ((2 : ℝ) ^ wordLen * Real.exp G) ^ len ≤
      Real.exp (listControlConst N M * (G + 1)) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpow : ((2 : ℝ) ^ wordLen * Real.exp G) ^ len =
      (2 : ℝ) ^ (wordLen * len) * Real.exp (G * (len : ℝ)) := by
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    exact congrArg (fun t => (2 : ℝ) ^ (wordLen * len) * Real.exp t) (by ring)
  have htwo : (2 : ℝ) ^ (wordLen * len) =
      Real.exp (((wordLen * len : ℕ) : ℝ) * Real.log 2) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_nat_mul]
  rw [hpow, htwo, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hnonneg : 0 ≤ (wordLen : ℝ) * Real.log 2 + G := by nlinarith [hlog2, hG]
  have hlen : ((wordLen * len : ℕ) : ℝ) * Real.log 2 + G * (len : ℝ) =
      (len : ℝ) * ((wordLen : ℝ) * Real.log 2 + G) := by
    push_cast
    ring
  rw [hlen]
  have hstep : (len : ℝ) * ((wordLen : ℝ) * Real.log 2 + G) ≤
      (M : ℝ) * ((N : ℝ) * Real.log 2 + G) := by
    apply mul_le_mul
    · exact_mod_cast hl
    · have hw' : (wordLen : ℝ) ≤ N := by exact_mod_cast hw
      linarith [mul_le_mul_of_nonneg_right hw' hlog2]
    · exact hnonneg
    · exact Nat.cast_nonneg _
  have hcoef : (M : ℝ) * ((N : ℝ) * Real.log 2 + G) ≤
      listControlConst N M * (G + 1) := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hnl : 0 ≤ (N : ℝ) * Real.log 2 := mul_nonneg hN hlog2
    have hbase : (N : ℝ) * Real.log 2 + G ≤
        (1 + (N : ℝ) * Real.log 2) * (G + 1) := by
      rw [show (1 + (N : ℝ) * Real.log 2) * (G + 1) =
        (N : ℝ) * Real.log 2 + G + 1 + (N : ℝ) * Real.log 2 * G by ring]
      linarith [mul_nonneg hnl hG]
    calc
      (M : ℝ) * ((N : ℝ) * Real.log 2 + G) ≤
          (M : ℝ) * ((1 + (N : ℝ) * Real.log 2) * (G + 1)) :=
        mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)
      _ = (M : ℝ) * (1 + (N : ℝ) * Real.log 2) * (G + 1) := by ring
      _ ≤ listControlConst N M * (G + 1) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [hG])
  exact hstep.trans hcoef

private theorem list_map_sum_const {α : Type*} (l : List α) (c : ℝ) :
    (l.map fun _ => c).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, ih]
    ring

private theorem logPlusNorm_le_of_norm_le_exp {z : ℂ} {H : ℝ} (hH : 0 ≤ H)
    (hz : ‖z‖ ≤ Real.exp H) : logPlusNorm z ≤ H := by
  unfold logPlusNorm
  have hmax : max 1 ‖z‖ ≤ Real.exp H := max_le (Real.one_le_exp hH) hz
  calc
    Real.log (max 1 ‖z‖) ≤ Real.log (Real.exp H) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
    _ = H := Real.log_exp _

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem formulaSubJetLogBound_mono {G H : ℝ} (hGH : G ≤ H)
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    {word : List (ComplexDerivativeSlot (n + k))} {f : PacketFormula C}
    (hf : formulaSubJetLogBound f v x word G) :
    formulaSubJetLogBound f v x word H :=
  fun u hu => (hf u hu).trans hGH

private theorem formulaSourceEnvelope_mono {G H : ℝ} (hGH : G ≤ H)
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    {word : List (ComplexDerivativeSlot (n + k))} (f : PacketFormula C)
    (hf : formulaSourceEnvelope v x word G f) :
    formulaSourceEnvelope v x word H f := by
  induction f with
  | constant _ =>
    simp [formulaSourceEnvelope] at hf ⊢
  | coordinate _ =>
    simp [formulaSourceEnvelope] at hf ⊢
  | atom _ =>
    simp [formulaSourceEnvelope] at hf ⊢
  | inv _ _ih =>
    simp [formulaSourceEnvelope] at hf ⊢
  | differentiate _ _ _ih =>
    simp [formulaSourceEnvelope] at hf ⊢
  | add f g ihf ihg =>
    simp only [formulaSourceEnvelope] at hf ⊢
    exact ⟨ihf hf.1, ihg hf.2⟩
  | mul f g ihf ihg =>
    simp only [formulaSourceEnvelope] at hf ⊢
    exact ⟨ihf hf.1, ihg hf.2.1, formulaSubJetLogBound_mono hGH hf.2.2.1,
      formulaSubJetLogBound_mono hGH hf.2.2.2⟩
  | exp f ih =>
    simp only [formulaSourceEnvelope] at hf ⊢
    exact ⟨ih hf.1, formulaSubJetLogBound_mono hGH hf.2.1, hf.2.2.trans hGH⟩

private theorem formulaSubJetLogBound_of_norm {H : ℝ} (hH : 0 ≤ H)
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    {word : List (ComplexDerivativeSlot (n + k))} {f : PacketFormula C}
    (hjet : SubJetBound (f.eval v) x word (Real.exp H)) :
    formulaSubJetLogBound f v x word H :=
  fun u hu => logPlusNorm_le_of_norm_le_exp hH (hjet u hu)

private theorem eval_sum_eq (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).eval v = fun y => (fs.map fun f => f.eval v y).sum := by
  funext y
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hsum : (PacketFormula.sum (f :: fs)).eval v y =
        (PacketFormula.add f (PacketFormula.sum fs)).eval v y := rfl
    have hadd : (PacketFormula.add f (PacketFormula.sum fs)).eval v y =
        f.eval v y + (PacketFormula.sum fs).eval v y := rfl
    rw [hsum, hadd, ih, List.map_cons, List.sum_cons]

private theorem eval_foldr_mul_eq (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) :
    (fs.foldr PacketFormula.mul (.constant 1)).eval v =
      fun y => (fs.map fun f => f.eval v y).prod := by
  funext y
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hfold : ((f :: fs).foldr PacketFormula.mul (.constant 1)).eval v y =
        (PacketFormula.mul f (fs.foldr PacketFormula.mul (.constant 1))).eval v y := rfl
    have hmul : (PacketFormula.mul f (fs.foldr PacketFormula.mul (.constant 1))).eval v y =
        f.eval v y * (fs.foldr PacketFormula.mul (.constant 1)).eval v y := rfl
    rw [hfold, hmul, ih, List.map_cons, List.prod_cons]

private theorem sum_subJetLog {N M : ℕ}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    {x : ComplexSpace (n + k)} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot (n + k))}
    {G : ℝ} (hG : 0 ≤ G) (fs : List (PacketFormula C)) (hfs : fs.length ≤ M)
    (hsm : ∀ f ∈ fs, ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U)
    (hctrl : ∀ f ∈ fs, formulaSubJetLogBound f v x word G) :
    formulaSubJetLogBound (PacketFormula.sum fs) v x word
      (listControlConst N M * (G + 1)) := by
  have hA : ∀ f ∈ fs, SubJetBound (f.eval v) x word (Real.exp G) :=
    fun f hf u hu => norm_le_exp_of_logPlusNorm (hctrl f hf u hu)
  have hsum := subJetBound_list_sum fs (f := fun φ : PacketFormula C => φ.eval v) hU hsm hx
    (A := fun _ => Real.exp G) hA
  rw [list_map_sum_const fs (Real.exp G)] at hsum
  have hmono := hsum.mono (nat_mul_exp_le N M fs.length hfs hG)
  rw [← eval_sum_eq v fs] at hmono
  exact formulaSubJetLogBound_of_norm (listControlConst_mul_nonneg N M hG) hmono

private theorem foldr_mul_subJetLog {N M : ℕ}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    {x : ComplexSpace (n + k)} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word.length ≤ N)
    {G : ℝ} (hG : 0 ≤ G) (fs : List (PacketFormula C)) (hfs : fs.length ≤ M)
    (hsm : ∀ f ∈ fs, ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U)
    (hctrl : ∀ f ∈ fs, formulaSubJetLogBound f v x word G) :
    formulaSubJetLogBound (fs.foldr PacketFormula.mul (.constant 1)) v x word
      (listControlConst N M * (G + 1)) := by
  have hA : ∀ f ∈ fs, SubJetBound (f.eval v) x word (Real.exp G) :=
    fun f hf u hu => norm_le_exp_of_logPlusNorm (hctrl f hf u hu)
  have hprod := subJetBound_list_prod fs (f := fun φ : PacketFormula C => φ.eval v) hU hsm hx hA
    (Real.one_le_exp hG)
  have hmono := hprod.mono (prodBound_le_exp N M word.length fs.length hw hfs hG)
  rw [← eval_foldr_mul_eq v fs] at hmono
  exact formulaSubJetLogBound_of_norm (listControlConst_mul_nonneg N M hG) hmono

private theorem formulaSourceEnvelope_sum {H : ℝ}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    {word : List (ComplexDerivativeSlot (n + k))} (fs : List (PacketFormula C))
    (h : ∀ f ∈ fs, formulaSourceEnvelope v x word H f) :
    formulaSourceEnvelope v x word H (PacketFormula.sum fs) := by
  induction fs with
  | nil =>
    simp only [PacketFormula.sum, List.foldr_nil, formulaSourceEnvelope]
  | cons f fs ih =>
    have htail := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have hf := h f List.mem_cons_self
    change formulaSourceEnvelope v x word H f ∧
      formulaSourceEnvelope v x word H (PacketFormula.sum fs)
    exact ⟨hf, htail⟩

private theorem formulaSourceEnvelope_foldr_mul {N M : ℕ}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    {x : ComplexSpace (n + k)} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word.length ≤ N)
    {G : ℝ} (hG : 0 ≤ G) (fs : List (PacketFormula C)) (hfs : fs.length ≤ M)
    (hsm : ∀ f ∈ fs, ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U)
    (hctrl : ∀ f ∈ fs, sourceFormulaControl f v x word G) :
    formulaSourceEnvelope v x word (listControlConst N M * (G + 1))
      (fs.foldr PacketFormula.mul (.constant 1)) := by
  induction fs with
  | nil =>
    simp only [List.foldr_nil, formulaSourceEnvelope]
  | cons f fs ih =>
    have htail : fs.length ≤ M := Nat.le_of_succ_le (by simpa [List.length_cons] using hfs)
    have hsm_tail : ∀ g ∈ fs, ContDiffOn ℝ (⊤ : ℕ∞) (g.eval v) U :=
      fun g hg => hsm g (List.mem_cons_of_mem _ hg)
    have hctrl_tail : ∀ g ∈ fs, sourceFormulaControl g v x word G :=
      fun g hg => hctrl g (List.mem_cons_of_mem _ hg)
    have henv_tail := ih htail hsm_tail hctrl_tail
    have hjet_tail := foldr_mul_subJetLog hU hx hw hG fs htail hsm_tail
      (fun g hg => (hctrl_tail g hg).1)
    have hGH := listControlConst_absorbs N M hG
    have henv_f := formulaSourceEnvelope_mono hGH f (hctrl f List.mem_cons_self).2
    have hjet_f := formulaSubJetLogBound_mono hGH (hctrl f List.mem_cons_self).1
    change formulaSourceEnvelope v x word (listControlConst N M * (G + 1)) f ∧
      formulaSourceEnvelope v x word (listControlConst N M * (G + 1))
        (fs.foldr PacketFormula.mul (.constant 1)) ∧
      formulaSubJetLogBound f v x word (listControlConst N M * (G + 1)) ∧
      formulaSubJetLogBound (fs.foldr PacketFormula.mul (.constant 1)) v x word
        (listControlConst N M * (G + 1))
    exact ⟨henv_f, henv_tail, hjet_f, hjet_tail⟩

end

/-- The existing list sum/product jet bounds give a constant depending only
on the derivative and list lengths. For the product's source envelope, each
suffix product is bounded by the same list-length bound; the sum just keeps
the constituent envelopes. Constants zero and one begin the two folds.
Source: 04-calculus.tex:315–367,407–452. -/
theorem sourceFormulaControl_lists {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} (N M : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (fs : List (PacketFormula C)), fs.length ≤ M →
      ∀ (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
        (U : Set (ComplexSpace (n + k))), IsOpen U →
      (∀ f ∈ fs, ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U) →
      ∀ (x : ComplexSpace (n + k)), x ∈ U →
      ∀ (word : List (ComplexDerivativeSlot (n + k))), word.length ≤ N →
      ∀ (G : ℝ), 0 ≤ G → (∀ f ∈ fs, sourceFormulaControl f v x word G) →
        sourceFormulaControl (PacketFormula.sum fs) v x word (K * (G + 1)) ∧
          sourceFormulaControl (fs.foldr PacketFormula.mul (.constant 1)) v x word
            (K * (G + 1)) := by
  refine ⟨listControlConst N M, listControlConst_ge_one N M, ?_⟩
  intro fs hlen v U hU hsm x hx word hw G hG hctrl
  constructor
  · unfold sourceFormulaControl
    exact ⟨sum_subJetLog hU hx hG fs hlen hsm (fun f hf => (hctrl f hf).1),
      formulaSourceEnvelope_sum fs (fun f hf =>
        formulaSourceEnvelope_mono (listControlConst_absorbs N M hG) f (hctrl f hf).2)⟩
  · unfold sourceFormulaControl
    exact ⟨foldr_mul_subJetLog hU hx hw hG fs hlen hsm (fun f hf => (hctrl f hf).1),
      formulaSourceEnvelope_foldr_mul hU hx hw hG fs hlen hsm hctrl⟩

end Hilbert16.ExponentialMonomial
