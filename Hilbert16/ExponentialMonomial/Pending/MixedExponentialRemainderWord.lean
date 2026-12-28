import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.ExponentialRemainderData
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormLength
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormShape
import Hilbert16.ExponentialMonomial.Pending.ExponentialRemainderWordFormula
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Independent exponential Taylor jets with separate value decay -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

private theorem list_norm_prod_le_pow (values : List ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hvalues : ∀ a ∈ values, ‖a‖ ≤ δ) : ‖values.prod‖ ≤ δ ^ values.length := by
  induction values with
  | nil => simp
  | cons a values ih =>
    have ha : ‖a‖ ≤ δ := hvalues a (by simp)
    have htail : ∀ b ∈ values, ‖b‖ ≤ δ := fun b hb => hvalues b (by simp [hb])
    rw [List.prod_cons, List.length_cons, norm_mul]
    calc
      ‖a‖ * ‖values.prod‖ ≤ δ * δ ^ values.length :=
        mul_le_mul ha (ih htail) (norm_nonneg _) hδ
      _ = δ ^ (values.length + 1) := by rw [pow_succ]; ring

/-- A scalar Taylor defect with separate value and derivative scales.
The argument contributes at most `A exp(-sigma Z)`, each factor at most
`B exp(rho Z)`, and a shorter factor list only improves the retained decay.
Source: 04-calculus.tex:325–346,356–367. -/
private theorem remainderTerm_separate_scalar (N r : ℕ) (c z : ℂ) (values : List ℂ)
    (A B sigma rho Z : ℝ) (hA : 0 ≤ A) (hB : 1 ≤ B) (hsigma : 0 ≤ sigma)
    (hrho : 0 ≤ rho) (hZ : 0 ≤ Z) (_hrN : r ≤ N) (hlen : values.length ≤ r)
    (hz : ‖z‖ ≤ A * Real.exp (-sigma * Z))
    (hvalues : ∀ a ∈ values, ‖a‖ ≤ B * Real.exp (rho * Z)) :
    ‖c * values.prod * (Complex.exp z - exponentialTaylor (N - values.length) z)‖ ≤
      ‖c‖ * B ^ r * (max 1 A) ^ N * Real.exp A *
        Real.exp (-(((N - r : ℕ) : ℝ) * sigma - (r : ℝ) * rho) * Z) := by
  let m := N - values.length
  let k := N - r
  let δv := B * Real.exp (rho * Z)
  let α := A * Real.exp (-sigma * Z)
  have hδv : 0 ≤ δv := mul_nonneg (by linarith) (Real.exp_nonneg _)
  have hα : 0 ≤ α := mul_nonneg hA (Real.exp_nonneg _)
  have hprod : ‖values.prod‖ ≤ δv ^ values.length :=
    list_norm_prod_le_pow values δv hδv hvalues
  have hrem : ‖Complex.exp z - exponentialTaylor m z‖ ≤ ‖z‖ ^ m * Real.exp ‖z‖ :=
    exponentialTaylor_remainder m z
  have hzpow : ‖z‖ ^ m ≤ α ^ m := pow_le_pow_left₀ (norm_nonneg z) hz _
  have hsigZ : -sigma * Z ≤ 0 := by
    calc
      -sigma * Z = -(sigma * Z) := by ring
      _ ≤ 0 := neg_nonpos.mpr (mul_nonneg hsigma hZ)
  have hαA : α ≤ A := by
    dsimp [α]
    calc
      A * Real.exp (-sigma * Z) ≤ A * 1 :=
        mul_le_mul_of_nonneg_left
          ((Real.exp_le_exp.mpr hsigZ).trans_eq Real.exp_zero) hA
      _ = A := mul_one _
  have hexpA : Real.exp ‖z‖ ≤ Real.exp A := Real.exp_le_exp.mpr (hz.trans hαA)
  have htail : ‖z‖ ^ m * Real.exp ‖z‖ ≤ α ^ m * Real.exp A :=
    mul_le_mul hzpow hexpA (Real.exp_nonneg _) (pow_nonneg hα _)
  have hδpow : δv ^ values.length =
      B ^ values.length * Real.exp ((values.length : ℝ) * rho * Z) := by
    dsimp [δv]
    rw [mul_pow, ← Real.exp_nat_mul (rho * Z) values.length]
    congr 1
    ring
  have hαpow : α ^ m = A ^ m * Real.exp (-(m : ℝ) * sigma * Z) := by
    dsimp [α]
    rw [mul_pow, ← Real.exp_nat_mul (-sigma * Z) m]
    congr 1
    ring
  have hBpow : B ^ values.length ≤ B ^ r := pow_le_pow_right₀ hB hlen
  have hlenR : (values.length : ℝ) ≤ r := by exact_mod_cast hlen
  have hexpRho : Real.exp ((values.length : ℝ) * rho * Z) ≤
      Real.exp ((r : ℝ) * rho * Z) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlenR hrho) hZ
  have hk : k ≤ m := by
    dsimp [k, m]
    exact Nat.sub_le_sub_left hlen N
  have hkR : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hsigMul : (k : ℝ) * sigma * Z ≤ (m : ℝ) * sigma * Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkR hsigma) hZ
  have hexpSig : Real.exp (-(m : ℝ) * sigma * Z) ≤
      Real.exp (-(k : ℝ) * sigma * Z) := by
    apply Real.exp_le_exp.mpr
    calc
      -(m : ℝ) * sigma * Z = -((m : ℝ) * sigma * Z) := by ring
      _ ≤ -((k : ℝ) * sigma * Z) := neg_le_neg hsigMul
      _ = -(k : ℝ) * sigma * Z := by ring
  have hApow : A ^ m ≤ (max 1 A) ^ N := by
    calc
      A ^ m ≤ (max 1 A) ^ m := pow_le_pow_left₀ hA (le_max_right _ _) _
      _ ≤ (max 1 A) ^ N := pow_le_pow_right₀ (le_max_left _ _) (by dsimp [m]; exact Nat.sub_le _ _)
  have hAlg : B ^ values.length * Real.exp ((values.length : ℝ) * rho * Z) * A ^ m *
      Real.exp (-(m : ℝ) * sigma * Z) ≤
      B ^ r * Real.exp ((r : ℝ) * rho * Z) * (max 1 A) ^ N *
        Real.exp (-(k : ℝ) * sigma * Z) := by
    calc
      B ^ values.length * Real.exp ((values.length : ℝ) * rho * Z) * A ^ m *
          Real.exp (-(m : ℝ) * sigma * Z) ≤
          B ^ r * Real.exp ((values.length : ℝ) * rho * Z) * A ^ m *
            Real.exp (-(m : ℝ) * sigma * Z) := by
        apply mul_le_mul_of_nonneg_right
        apply mul_le_mul_of_nonneg_right
        apply mul_le_mul_of_nonneg_right hBpow (Real.exp_nonneg _)
        · exact pow_nonneg hA _
        · exact Real.exp_nonneg _
      _ ≤ B ^ r * Real.exp ((r : ℝ) * rho * Z) * A ^ m *
            Real.exp (-(m : ℝ) * sigma * Z) := by
        apply mul_le_mul_of_nonneg_right
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hexpRho (pow_nonneg (by linarith) _)
        · exact pow_nonneg hA _
        · exact Real.exp_nonneg _
      _ ≤ B ^ r * Real.exp ((r : ℝ) * rho * Z) * (max 1 A) ^ N *
            Real.exp (-(m : ℝ) * sigma * Z) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hApow
            (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_nonneg _))
        · exact Real.exp_nonneg _
      _ ≤ B ^ r * Real.exp ((r : ℝ) * rho * Z) * (max 1 A) ^ N *
            Real.exp (-(k : ℝ) * sigma * Z) := by
        exact mul_le_mul_of_nonneg_left hexpSig
          (mul_nonneg
            (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_nonneg _))
            (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
  have hexpId : Real.exp ((r : ℝ) * rho * Z) * Real.exp (-(k : ℝ) * sigma * Z) =
      Real.exp (-(((N - r : ℕ) : ℝ) * sigma - (r : ℝ) * rho) * Z) := by
    dsimp [k]
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    ‖c * values.prod * (Complex.exp z - exponentialTaylor (N - values.length) z)‖ =
        ‖c‖ * ‖values.prod‖ *
          ‖Complex.exp z - exponentialTaylor m z‖ := by
      rw [norm_mul, norm_mul]
    _ = ‖c‖ * (‖values.prod‖ * ‖Complex.exp z - exponentialTaylor m z‖) := by ring
    _ ≤ ‖c‖ * (δv ^ values.length * (‖z‖ ^ m * Real.exp ‖z‖)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hprod hrem (norm_nonneg _) (pow_nonneg hδv _)) (norm_nonneg _)
    _ ≤ ‖c‖ * (δv ^ values.length * (α ^ m * Real.exp A)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htail (pow_nonneg hδv _)) (norm_nonneg _)
    _ = ‖c‖ * (B ^ values.length * Real.exp ((values.length : ℝ) * rho * Z) *
          (A ^ m * Real.exp (-(m : ℝ) * sigma * Z)) * Real.exp A) := by
      rw [hδpow, hαpow]
      ring
    _ ≤ ‖c‖ * (B ^ r * Real.exp ((r : ℝ) * rho * Z) * (max 1 A) ^ N *
          Real.exp (-(k : ℝ) * sigma * Z) * Real.exp A) := by
      apply le_trans (b := ‖c‖ *
        ((B ^ values.length * Real.exp ((values.length : ℝ) * rho * Z) * A ^ m *
          Real.exp (-(m : ℝ) * sigma * Z)) * Real.exp A))
      · apply le_of_eq
        ring
      · apply le_trans (b := ‖c‖ *
          ((B ^ r * Real.exp ((r : ℝ) * rho * Z) * (max 1 A) ^ N *
            Real.exp (-(k : ℝ) * sigma * Z)) * Real.exp A))
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hAlg (Real.exp_nonneg _)) (norm_nonneg _)
        · apply le_of_eq
          ring
    _ = ‖c‖ * B ^ r * (max 1 A) ^ N * Real.exp A *
          (Real.exp ((r : ℝ) * rho * Z) * Real.exp (-(k : ℝ) * sigma * Z)) := by ring
    _ = ‖c‖ * B ^ r * (max 1 A) ^ N * Real.exp A *
          Real.exp (-(((N - r : ℕ) : ℝ) * sigma - (r : ℝ) * rho) * Z) := by
      rw [hexpId]

/-- Apply the exact finite Faà formula. Every derivative-factor word is a
sublist of the supplied word, and there are at most word.length factorial
terms, each with coefficient one. The separate scalar estimate pays only
for those derivative factors, preserving the remaining Taylor decay.
Source: 04-calculus.tex:299–313,325–346,356–367. -/
theorem independentJet_exp_sub_taylor_separate_bounds {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (word : List (ComplexDerivativeSlot d)) (N : ℕ)
    {x : ComplexSpace d} (hx : x ∈ U) (A B sigma rho Z : ℝ)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hsigma : 0 ≤ sigma) (hrho : 0 ≤ rho) (hZ : 0 ≤ Z)
    (hN : word.length ≤ N) (hvalue : ‖f x‖ ≤ A * Real.exp (-sigma * Z))
    (hjet : ∀ u : List (ComplexDerivativeSlot d), u.Sublist word →
      ‖complexIndependentJet u f x‖ ≤ B * Real.exp (rho * Z)) :
    ‖complexIndependentJet word
      (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x‖ ≤
      (word.length.factorial : ℝ) * B ^ word.length * (max 1 A) ^ N * Real.exp A *
        Real.exp (-(((N - word.length : ℕ) : ℝ) * sigma - (word.length : ℝ) * rho) * Z) := by
  rw [independentJet_exp_sub_taylor_word hU hf word N hx]
  let K : ℝ := B ^ word.length * (max 1 A) ^ N * Real.exp A *
    Real.exp (-(((N - word.length : ℕ) : ℝ) * sigma - (word.length : ℝ) * rho) * Z)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hterm : ∀ p ∈ expJetForm word, ‖exponentialRemainderJetTerm N f p x‖ ≤ K := by
    intro p hp
    have hpShape := expJetForm_shape word p hp
    let values := p.2.map fun u => complexIndependentJet u f x
    have hvalues : ∀ a ∈ values, ‖a‖ ≤ B * Real.exp (rho * Z) := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      exact hjet u (expJetForm_mem_sublist word p hp u hu)
    have hscalar := remainderTerm_separate_scalar N word.length p.1 (f x) values
      A B sigma rho Z hA hB hsigma hrho hZ hN (by simpa [values] using hpShape.2)
      hvalue hvalues
    have hbound' : ‖exponentialRemainderJetTerm N f p x‖ ≤
        ‖p.1‖ * B ^ word.length * (max 1 A) ^ N * Real.exp A *
          Real.exp (-(((N - word.length : ℕ) : ℝ) * sigma -
            (word.length : ℝ) * rho) * Z) := by
      simpa [exponentialRemainderJetTerm, values] using hscalar
    rw [hpShape.1] at hbound'
    simpa [K] using hbound'
  unfold exponentialRemainderJetEval
  have hlength : ((expJetForm word).length : ℝ) ≤ (word.length.factorial : ℝ) := by
    exact_mod_cast expJetForm_length_le_factorial word
  calc
    ‖((expJetForm word).map fun p => exponentialRemainderJetTerm N f p x).sum‖ ≤
        ((expJetForm word).length : ℝ) * K :=
      norm_listSum_le (expJetForm word) (fun p => exponentialRemainderJetTerm N f p x) K hterm
    _ ≤ (word.length.factorial : ℝ) * K := mul_le_mul_of_nonneg_right hlength hK
    _ = (word.length.factorial : ℝ) * B ^ word.length * (max 1 A) ^ N * Real.exp A *
        Real.exp (-(((N - word.length : ℕ) : ℝ) * sigma - (word.length : ℝ) * rho) * Z) := by
      dsimp [K]
      ring

end Hilbert16.ExponentialMonomial
