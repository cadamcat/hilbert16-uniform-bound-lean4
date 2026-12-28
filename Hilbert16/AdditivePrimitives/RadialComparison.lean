import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.RadialBounds
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Inward comparison of actual and formal radial primitives

For a sufficiently high slow order `J`, below the proportional cutoff, the jets
of the difference between the outer-normalized primitive and its formal
truncation are bounded by `X Ĥ^(J+1) J! t^(β - J) ℓ(t)^S` on the whole inward
interval, uniformly in the endpoint ratio. The proof is a finite triangular
induction on the word length using the inward integral equation, the
coefficient and residual bounds and the inward weighted integral inequality.
Source: `06-additive.tex:836–949`.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators Interval

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

/-- An upper bound for all word degrees plus jet weights of the request. -/
def betaBar : ℝ :=
  (∑ e : Fin length, |(A.degree e : ℝ)|) + D * ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)|

/-- The minimal slow order of the comparison. -/
def comparisonOrder : ℕ := ⌈betaBar (A := A) (D := D) + (length : ℝ) / 2 + 1⌉₊ + 1

theorem slowWordDegree_le (i k : ℕ) :
    (slowWordDegree A.degree i k : ℝ) ≤ ∑ e : Fin length, |(A.degree e : ℝ)| := by
  unfold slowWordDegree
  rw [Rat.cast_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · exact le_abs_self ((A.degree e : ℚ) : ℝ)
  · simp

theorem slotWeight_le (i : Fin (S.count + 1 + p)) :
    (slotWeight S p i : ℝ) ≤ ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)| := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [slotWeight, Fin.append_left]
    have h1 : ((max (additiveSlowWeight S a) 0 : ℚ) : ℝ) ≤ |(additiveSlowWeight S a : ℝ)| := by
      push_cast
      exact max_le (le_abs_self _) (abs_nonneg _)
    exact h1.trans (Finset.single_le_sum (f := fun a => |(additiveSlowWeight S a : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  · simp only [slotWeight, Fin.append_right, Rat.cast_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem radialJetWeight_le_card (word : List (Fin (S.count + 1 + p))) :
    (radialJetWeight S word : ℝ) ≤
      word.length * ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)| := by
  induction word with
  | nil => simp [radialJetWeight]
  | cons i word ih =>
    have h := slotWeight_le (S := S) (p := p) i
    rw [radialJetWeight_eq] at ih ⊢
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linarith

theorem beta_le_betaBar (i k : ℕ) {word : List (Fin (S.count + 1 + p))} (hword : word.length ≤ D) :
    (slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ) ≤ betaBar (A := A) (D := D) := by
  unfold betaBar
  have h1 := slowWordDegree_le (A := A) i k
  have h2 := radialJetWeight_le_card (S := S) (p := p) word
  have h3 : (word.length : ℝ) * ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)| ≤
      (D : ℝ) * ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)| :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hword)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  linarith

theorem order_large {J : ℕ} (hJ : comparisonOrder (A := A) (D := D) ≤ J) (i k : ℕ)
    {word : List (Fin (S.count + 1 + p))} (hword : word.length ≤ D) :
    (length : ℝ) / 2 + 1 ≤
      (J : ℝ) - ((slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ)) := by
  have hb := beta_le_betaBar (A := A) i k hword
  have hc : betaBar (A := A) (D := D) + (length : ℝ) / 2 + 1 ≤
      (comparisonOrder (A := A) (D := D) : ℝ) := by
    unfold comparisonOrder
    push_cast
    have := Nat.le_ceil (betaBar (A := A) (D := D) + (length : ℝ) / 2 + 1)
    linarith
  have hJ' : (comparisonOrder (A := A) (D := D) : ℝ) ≤ J := by exact_mod_cast hJ
  linarith

theorem one_le_comparisonOrder : 1 ≤ comparisonOrder (A := A) (D := D) := by
  unfold comparisonOrder; omega

/-- The constants of the triangular induction. -/
def errConst : ℕ → ℝ
  | 0 => 0
  | d + 1 => 2 ^ length * ((4 / 3) * formalConst C +
      (2 ^ D * C.constant * errConst d + 2 ^ D * formalConst C))

theorem errConst_nonneg : ∀ d, 0 ≤ errConst C d
  | 0 => le_rfl
  | d + 1 => by
    have := errConst_nonneg d
    have := formalConst_nonneg C
    have := C.constant_positive
    unfold errConst; positivity

theorem formalTerm_self {k : ℕ} (hk : k ≤ length) (j : ℕ) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) :
    formalTerm B k k j q w z = if j = 0 then 1 else 0 := by
  unfold formalTerm
  simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
  rw [B.empty_word k j _ hk]
  split_ifs <;> simp

theorem formalWord_self {k : ℕ} (hk : k ≤ length) {J : ℕ} (hJ : 1 ≤ J) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : formalWord B k k J q w z = 1 := by
  unfold formalWord
  rw [Finset.sum_eq_single 0]
  · rw [formalTerm_self hk, if_pos rfl, slowWordDegree_self]
    simp [radialPower]
  · intro j _ hj; rw [formalTerm_self hk, if_neg hj, mul_zero]
  · intro h; simp at h; omega

theorem radialError_self (ε : ℝ) {k : ℕ} (hk : k ≤ length) {J : ℕ} (hJ : 1 ≤ J) (q R : ℝ) :
    radialError C ε J k k q R = fun _ _ => 0 := by
  funext w z
  unfold radialError
  rw [radialValue_self, formalWord_self hk hJ, sub_self]

/-- Jets of the error integrand. -/
theorem norm_jet_errorIntegrand_le (ε : ℝ) (J : ℕ) (e : Fin length) {k : ℕ} (hek : e.val < k)
    (hk : k ≤ length) {q R s : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) (hs : s ∈ Icc q R)
    (hJ1 : 1 ≤ J) (hJc : (J : ℝ) ≤ C.cutoff * s) {X : ℝ} (hX : 0 ≤ X)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R)
    (hIH : ∀ word' : List (Fin (S.count + 1 + p)), word'.length ≤ D →
      ‖Elimination.complexProfileJet word' (radialError C ε J (e.val + 1) k q R s) z‖ ≤
        X * (errorBase C ^ (J + 1) * (J.factorial : ℝ)) *
          (s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) + (radialJetWeight S word' : ℝ) - J) *
            logWeight q s ^ length))
    (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D) :
    ‖Elimination.complexProfileJet word (errorIntegrand C ε J e k q R s) z‖ ≤
      (2 ^ D * C.constant * X + 2 ^ D * formalConst C) *
        (errorBase C ^ (J + 1) * (J.factorial : ℝ)) *
          (s ^ ((slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J - 1) *
            logWeight q s ^ length) := by
  have hU := isOpen_coefBox C R
  have hErr := paramAnalytic_radialError C ε J (i := e.val + 1) (k := k) (by omega) hk hq hR
  have hG1 := paramAnalytic_radialIntegrand C hq hR e hErr
  have hRes := paramAnalytic_formalResidual C e hek hk J hq hR
  have hfun : errorIntegrand C ε J e k q R s =
      radialIntegrand C q R e (fun w y => radialError C ε J (e.val + 1) k q R w y) s +
        formalResidual C e k J q R s := rfl
  have hM0 : 0 ≤ errorBase C ^ (J + 1) * (J.factorial : ℝ) := by
    have := one_le_errorBase C; positivity
  rw [hfun, complexProfileJet_add hU (hG1.analytic s hs) (hRes.analytic s hs) word z hz]
  have h1 := norm_jet_radialIntegrand_le C e hek hq hR hs hErr hX hM0 J hz hIH word hword
  have h2 := norm_jet_formalResidual_le C e hek hk hq hR hs hJ1 hJc word hword hz
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-- The inward comparison theorem. -/
theorem radialError_comparison (ε : ℝ) (hε0 : 0 < ε) (hεG : 4 * B.constant * ε ≤ 1) {J : ℕ}
    (hJ : comparisonOrder (A := A) (D := D) ≤ J) {q R t : ℝ} (hq : C.threshold < q)
    (hR : 4 * q < R) (hqt : q ≤ t) (htR : t ≤ R) (hJc : (J : ℝ) ≤ C.cutoff * t)
    (hJε : (J : ℝ) ≤ ε * t) :
    ∀ d k, d ≤ k → k ≤ length → ∀ τ ∈ Icc t R, ∀ word : List (Fin (S.count + 1 + p)),
      word.length ≤ D → ∀ z ∈ C.box R,
        ‖Elimination.complexProfileJet word (radialError C ε J (k - d) k q R τ) z‖ ≤
          errConst C d * (errorBase C ^ (J + 1) * (J.factorial : ℝ)) *
            (τ ^ ((slowWordDegree A.degree (k - d) k : ℝ) + (radialJetWeight S word : ℝ) - J) *
              logWeight q τ ^ length)
  | 0, k, _, hk, τ, _, word, _, z, _ => by
    have hJ1 : 1 ≤ J := (one_le_comparisonOrder (A := A) (D := D)).trans hJ
    rw [Nat.sub_zero, radialError_self C ε hk hJ1, complexProfileJet_zero_fun]
    simp [errConst]
  | d + 1, k, hdk, hk, τ, hτ, word, hword, z, hz => by
    have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
    have hJ1 : 1 ≤ J := (one_le_comparisonOrder (A := A) (D := D)).trans hJ
    have he : k - (d + 1) < length := by omega
    set e : Fin length := ⟨k - (d + 1), he⟩ with hedef
    have hek : e.val < k := by simp [hedef]; omega
    have he1 : e.val + 1 = k - d := by simp [hedef]; omega
    have hτq : τ ∈ Icc q R := ⟨hqt.trans hτ.1, hτ.2⟩
    have hcut : 0 < C.cutoff := C.cutoff_positive
    set a : ℝ := (J : ℝ) - ((slowWordDegree A.degree (k - (d + 1)) k : ℝ) +
      (radialJetWeight S word : ℝ)) with hadef
    have ha := order_large (A := A) (D := D) hJ (k - (d + 1)) k hword
    rw [← hadef] at ha
    set M : ℝ := errorBase C ^ (J + 1) * (J.factorial : ℝ) with hMdef
    have hM0 : 0 ≤ M := by have := one_le_errorBase C; positivity
    have hX := errConst_nonneg C d
    have hexp0 : -a = (slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J := by
      rw [hadef]; simp only [hedef]; ring
    have hexp1 : -a - 1 =
        (slowWordDegree A.degree e.val k : ℝ) + (radialJetWeight S word : ℝ) - J - 1 := by
      rw [hexp0]
    have hFb : ∀ s ∈ Icc τ R, ‖Elimination.complexProfileJet word (errorIntegrand C ε J e k q R s) z‖ ≤
        (2 ^ D * C.constant * errConst C d + 2 ^ D * formalConst C) * M *
          (s ^ (-a - 1) * (1 + Real.log (s / q)) ^ length) := by
      intro s hs
      have hsR : s ∈ Icc q R := ⟨hτq.1.trans hs.1, hs.2⟩
      have hst : s ∈ Icc t R := ⟨hτ.1.trans hs.1, hs.2⟩
      have hJs : (J : ℝ) ≤ C.cutoff * s :=
        hJc.trans (mul_le_mul_of_nonneg_left hst.1 hcut.le)
      have hIH : ∀ word' : List (Fin (S.count + 1 + p)), word'.length ≤ D →
          ‖Elimination.complexProfileJet word' (radialError C ε J (e.val + 1) k q R s) z‖ ≤
            errConst C d * (errorBase C ^ (J + 1) * (J.factorial : ℝ)) *
              (s ^ ((slowWordDegree A.degree (e.val + 1) k : ℝ) + (radialJetWeight S word' : ℝ) - J) *
                logWeight q s ^ length) := by
        intro word' hword'
        rw [he1]
        exact radialError_comparison ε hε0 hεG hJ hq hR hqt htR hJc hJε d k (by omega) hk s hst
          word' hword' z hz
      have h := norm_jet_errorIntegrand_le C ε J e hek hk hq hR hsR hJ1 hJs hX hz hIH word hword
      rw [hexp1, hMdef]
      simpa only [logWeight] using h
    have hER : ‖Elimination.complexProfileJet word (radialError C ε J e.val k q R R) z‖ ≤
        (4 / 3) * formalConst C * M * (R ^ (-a) * (1 + Real.log (R / q)) ^ length) := by
      have hJR : (J : ℝ) ≤ ε * R := hJε.trans (mul_le_mul_of_nonneg_left htR hε0.le)
      have h := norm_jet_radialError_outer C ε hε0 hεG (i := e.val) (k := k) hek.le hk hq hR hJ1 hJR
        word hword hz
      rw [hexp0, hMdef]
      calc _ ≤ _ := h
        _ = _ := by unfold logWeight; ring
    have hstep := inward_step (q := q) (t := τ) (R := R) (a := a) (S := length)
      (K0 := (4 / 3) * formalConst C)
      (K := 2 ^ D * C.constant * errConst C d + 2 ^ D * formalConst C) (M := M)
      hq0 hτq.1 hτ.2 ha
      (E := fun τ' => Elimination.complexProfileJet word (radialError C ε J e.val k q R τ') z)
      (F := fun s => Elimination.complexProfileJet word (errorIntegrand C ε J e k q R s) z)
      (jet_radialError_integral C ε J e hek hk hq hR hτq word hz) hFb hER
      (by have := formalConst_nonneg C; positivity)
      (by have := formalConst_nonneg C; have := C.constant_positive; positivity) hM0
    rw [hexp0] at hstep
    calc _ ≤ _ := hstep
      _ = _ := by simp only [errConst, logWeight, hMdef]; ring

end Hilbert16.AdditivePrimitives
