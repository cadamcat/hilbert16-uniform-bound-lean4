import Hilbert16.AdditivePrimitives.JetLeibniz
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.RadialBounds
import Hilbert16.AdditivePrimitives.RadialComparison
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialInner
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Inner bounds on a bounded range of inner anchors

When the inner anchor lies below a fixed radius `q₂`, the jets of the actual
primitives are first bounded at `min R q₂`, either by the comparison theorem
or directly by the outer normalization, and then propagated over the
remaining bounded interval by the triangular integral equations, whose
coefficients are bounded there.
Source: `06-additive.tex:949–968`.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators Interval

theorem rpow_le_of_bounded {s Q x N : ℝ} (hs : 1 ≤ s) (hsQ : s ≤ Q) (hx : x ≤ N) (hN : 0 ≤ N) :
    s ^ x ≤ Q ^ N :=
  (Real.rpow_le_rpow_of_exponent_le hs hx).trans (Real.rpow_le_rpow (by linarith) hsQ hN)

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

theorem betaBar_nonneg : 0 ≤ betaBar (A := A) (D := D) := by
  unfold betaBar
  have h1 : 0 ≤ ∑ e : Fin length, |(A.degree e : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

/-- The triangular integral equation between two interior radii. -/
theorem radialValue_mid (ε : ℝ) (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length)
    {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) {τ T : ℝ} (hqτ : q ≤ τ) (hτT : τ ≤ T)
    (hTR : T ≤ R) {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    radialValue C ε e.val k q R τ z = radialValue C ε e.val k q R T z -
      ∫ s in τ..T, radialIntegrand C q R e
        (fun w y => radialValue C ε (e.val + 1) k q R w y) s z := by
  have hV := radialValue_word C ε (q := q) (R := R) e hek
  have hY := paramAnalytic_radialValue C ε (i := e.val + 1) (k := k) (by omega) hk hq hR
  have hG := paramAnalytic_radialIntegrand C hq hR e hY
  have hc := hG.continuousOn_slice hz
  have h1 : IntervalIntegrable (fun s => radialIntegrand C q R e
      (fun w y => radialValue C ε (e.val + 1) k q R w y) s z) volume τ T :=
    (hc.mono (Icc_subset_Icc hqτ hTR)).intervalIntegrable_of_Icc hτT
  have h2 : IntervalIntegrable (fun s => radialIntegrand C q R e
      (fun w y => radialValue C ε (e.val + 1) k q R w y) s z) volume T R :=
    (hc.mono (Icc_subset_Icc (hqτ.trans hτT) le_rfl)).intervalIntegrable_of_Icc hTR
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hY' : radialSolution C ε q R (k - (e.val + 1)) k =
      fun w y => radialValue C ε (e.val + 1) k q R w y := rfl
  rw [hY'] at hV
  rw [hV]
  simp only
  rw [← hsplit]
  ring

theorem degree_le_sum (e : Fin length) :
    (A.degree e : ℝ) ≤ ∑ e : Fin length, |(A.degree e : ℝ)| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun e => |(A.degree e : ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ e))

theorem selected_weight_le (word : List (Fin (S.count + 1 + p))) (σ : Finset (Fin word.length)) :
    (radialJetWeight S (selectedJetWord word σ) : ℝ) ≤ (radialJetWeight S word : ℝ) := by
  have h := radialJetWeight_selected (S := S) (p := p) word σ
  have h0 := radialJetWeight_nonneg (S := S) (p := p) (selectedJetWord word (Finset.univ \ σ))
  have : radialJetWeight S (selectedJetWord word σ) ≤ radialJetWeight S word := by linarith
  exact_mod_cast this

/-- A crude bound for the jets of the integrand on a bounded radial range. -/
theorem norm_jet_radialIntegrand_crude (e : Fin length) {q R s Q Z : ℝ}
    (hq : C.threshold < q) (hR : 4 * q < R) (hs : s ∈ Icc q R) (hsQ : s ≤ Q)
    {Y : ℝ → ComplexSpace (S.count + 1 + p) → ℂ} (hY : ParamAnalytic (C.box R) Y q R) (hZ : 0 ≤ Z)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R)
    (hYb : ∀ word' : List (Fin (S.count + 1 + p)), word'.length ≤ D →
      ‖Elimination.complexProfileJet word' (Y s) z‖ ≤ Z)
    (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D) :
    ‖Elimination.complexProfileJet word (radialIntegrand C q R e Y s) z‖ ≤
      Q ^ (betaBar (A := A) (D := D)) * 2 ^ D * C.constant * Z := by
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hs1 : 1 ≤ s := by linarith [hs.1]
  have hs0 : 0 < s := by linarith
  have hU := isOpen_coefBox C R
  have hc : AnalyticOnNhd ℂ (C.coefficient q R e s) (C.box R) := C.analytic q R e s hq hR hs
  have hYs : AnalyticOnNhd ℂ (Y s) (C.box R) := hY.analytic s hs
  have hfun : radialIntegrand C q R e Y s = fun y =>
      (radialPower (A.degree e) s / (s : ℂ)) * (C.coefficient q R e s y * Y s y) := by
    funext y; unfold radialIntegrand; ring
  rw [hfun, complexProfileJet_const_mul hU (hc.mul hYs) _ word z hz,
    complexProfileJet_mul hU hc hYs word hz, norm_mul, norm_radialPower_div hs0]
  set wt : ℝ := (radialJetWeight S word : ℝ)
  have hQ : ∀ σ : Finset (Fin word.length),
      ‖Elimination.complexProfileJet (selectedJetWord word σ) (C.coefficient q R e s) z‖ *
        ‖Elimination.complexProfileJet (selectedJetWord word (Finset.univ \ σ)) (Y s) z‖ ≤
          C.constant * s ^ wt * Z := by
    intro σ
    have h1 := C.bounded q R e (selectedJetWord word σ) s z hq hR
      ((selectedJetWord_length_le word σ).trans hword) hs hz
    have h2 := hYb (selectedJetWord word (Finset.univ \ σ))
      ((selectedJetWord_length_le word _).trans hword)
    have hw : Real.rpow s (radialJetWeight S (selectedJetWord word σ) : ℝ) ≤ s ^ wt :=
      Real.rpow_le_rpow_of_exponent_le hs1 (selected_weight_le word σ)
    have hc0 := C.constant_positive
    calc _ ≤ (C.constant * Real.rpow s (radialJetWeight S (selectedJetWord word σ) : ℝ)) * Z :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hc0.le (Real.rpow_nonneg hs0.le _))
      _ ≤ (C.constant * s ^ wt) * Z := by gcongr
  have hL := norm_leibniz_le word hQ
  have h2D : (2 : ℝ) ^ word.length ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hword
  have hQ0 : 0 ≤ C.constant * s ^ wt * Z := by
    have := C.constant_positive; have := Real.rpow_nonneg hs0.le wt; positivity
  have hexp : (A.degree e : ℝ) - 1 + wt ≤ betaBar (A := A) (D := D) := by
    have h1 := degree_le_sum (A := A) e
    have h2 := radialJetWeight_le_card (S := S) (p := p) word
    have h3 : (word.length : ℝ) * ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)| ≤
        (D : ℝ) * ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hword) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    unfold betaBar; linarith
  have hpow : s ^ ((A.degree e : ℝ) - 1) * s ^ wt ≤ Q ^ (betaBar (A := A) (D := D)) := by
    rw [← Real.rpow_add hs0]
    exact rpow_le_of_bounded hs1 hsQ hexp (betaBar_nonneg (A := A) (D := D))
  calc s ^ ((A.degree e : ℝ) - 1) * ‖∑ σ ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        Elimination.complexProfileJet (selectedJetWord word σ) (C.coefficient q R e s) z *
          Elimination.complexProfileJet (selectedJetWord word (Finset.univ \ σ)) (Y s) z‖
      ≤ s ^ ((A.degree e : ℝ) - 1) * (2 ^ D * (C.constant * s ^ wt * Z)) :=
        mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_right h2D hQ0))
          (Real.rpow_nonneg hs0.le _)
    _ = (s ^ ((A.degree e : ℝ) - 1) * s ^ wt) * (2 ^ D * C.constant * Z) := by ring
    _ ≤ Q ^ (betaBar (A := A) (D := D)) * (2 ^ D * C.constant * Z) := by
        have := C.constant_positive
        gcongr
    _ = _ := by ring

/-- The constants of the bounded-range propagation. -/
def propConst (Y Q : ℝ) : ℕ → ℝ
  | 0 => 1
  | d + 1 => Y + Q * (Q ^ (betaBar (A := A) (D := D)) * 2 ^ D * C.constant * propConst Y Q d)

theorem propConst_nonneg {Y Q : ℝ} (hY : 0 ≤ Y) (hQ : 0 ≤ Q) : ∀ d, 0 ≤ propConst C Y Q d
  | 0 => zero_le_one
  | d + 1 => by
    have := propConst_nonneg hY hQ d
    have := C.constant_positive
    have : 0 ≤ Q ^ (betaBar (A := A) (D := D)) := Real.rpow_nonneg hQ _
    unfold propConst; positivity

theorem norm_jet_one {m : ℕ} (word : List (Fin m)) (z : ComplexSpace m) :
    ‖Elimination.complexProfileJet word (fun _ : ComplexSpace m => (1 : ℂ)) z‖ ≤ 1 := by
  cases word with
  | nil => simp [complexProfileJet]
  | cons i word =>
    rw [complexProfileJet_cons, coordDeriv]
    rcases word with _ | ⟨j, word⟩
    · simp [complexProfileJet]
    · have : Elimination.complexProfileJet (j :: word) (fun _ : ComplexSpace m => (1 : ℂ)) =
          fun _ => 0 := by
        rw [complexProfileJet_cons]
        have h0 : Elimination.complexProfileJet word (fun _ : ComplexSpace m => (1 : ℂ)) =
            fun _ => Elimination.complexProfileJet word (fun _ : ComplexSpace m => (1 : ℂ)) 0 := by
          induction word with
          | nil => rfl
          | cons l word ih =>
            rw [complexProfileJet_cons, ih]
            funext x; simp [coordDeriv]
        rw [h0]; funext x; simp [coordDeriv]
      rw [this]; simp

/-- Propagation of jet bounds over a bounded radial range. -/
theorem value_jet_propagate (ε : ℝ) {q R T Q Y : ℝ} (hq : C.threshold < q) (hR : 4 * q < R)
    (hqT : q ≤ T) (hTR : T ≤ R) (hTQ : T ≤ Q) (hY0 : 0 ≤ Y)
    (hYT : ∀ i k, i ≤ k → k ≤ length → ∀ word : List (Fin (S.count + 1 + p)),
      word.length ≤ D → ∀ z ∈ C.box R,
        ‖Elimination.complexProfileJet word (radialValue C ε i k q R T) z‖ ≤ Y) :
    ∀ d k, d ≤ k → k ≤ length → ∀ τ ∈ Icc q T, ∀ word : List (Fin (S.count + 1 + p)),
      word.length ≤ D → ∀ z ∈ C.box R,
        ‖Elimination.complexProfileJet word (radialValue C ε (k - d) k q R τ) z‖ ≤ propConst C Y Q d
  | 0, k, _, _, τ, _, word, _, z, _ => by
    rw [Nat.sub_zero]
    have : radialValue C ε k k q R τ = fun _ => 1 := by
      funext x; exact radialValue_self C ε k q R τ x
    rw [this]
    exact norm_jet_one word z
  | d + 1, k, hdk, hk, τ, hτ, word, hword, z, hz => by
    have hq1 : 1 < q := lt_trans C.threshold_large hq
    have hU := isOpen_coefBox C R
    have he : k - (d + 1) < length := by omega
    set e : Fin length := ⟨k - (d + 1), he⟩ with hedef
    have hek : e.val < k := by simp [hedef]; omega
    have he1 : e.val + 1 = k - d := by simp [hedef]; omega
    have hY := paramAnalytic_radialValue C ε (i := e.val + 1) (k := k) (by omega) hk hq hR
    have hG := (paramAnalytic_radialIntegrand C hq hR e hY).mono hτ.1 hTR
    have hVe := paramAnalytic_radialValue C ε (i := e.val) (k := k) hek.le hk hq hR
    have heq : ∀ y ∈ C.box R, radialValue C ε e.val k q R τ y =
        (fun y => radialValue C ε e.val k q R T y -
          ∫ s in τ..T, radialIntegrand C q R e
            (fun w y => radialValue C ε (e.val + 1) k q R w y) s y) y :=
      fun y hy => radialValue_mid C ε e hek hk hq hR hτ.1 hτ.2 hTR hy
    have hjet : Elimination.complexProfileJet word (radialValue C ε e.val k q R τ) z =
        Elimination.complexProfileJet word (radialValue C ε e.val k q R T) z -
          ∫ s in τ..T, Elimination.complexProfileJet word (radialIntegrand C q R e
            (fun w y => radialValue C ε (e.val + 1) k q R w y) s) z := by
      rw [complexProfileJet_congr hU heq word z hz,
        complexProfileJet_sub hU (hVe.analytic T ⟨hqT, hTR⟩) (hG.analyticOnNhd_integral hU hτ.2) word hz,
        hG.jet_integral hU hτ.2 word hz]
    have hZ := propConst_nonneg C hY0 (by linarith : (0 : ℝ) ≤ Q) d
    have hbound : ∀ s ∈ Ι τ T, ‖Elimination.complexProfileJet word (radialIntegrand C q R e
        (fun w y => radialValue C ε (e.val + 1) k q R w y) s) z‖ ≤
        Q ^ (betaBar (A := A) (D := D)) * 2 ^ D * C.constant * propConst C Y Q d := by
      intro s hs
      rw [uIoc_of_le hτ.2] at hs
      have hsR : s ∈ Icc q R := ⟨hτ.1.trans hs.1.le, hs.2.trans hTR⟩
      refine norm_jet_radialIntegrand_crude C e hq hR hsR (hs.2.trans hTQ) hY hZ hz ?_ word hword
      intro word' hword'
      rw [he1]
      exact value_jet_propagate ε hq hR hqT hTR hTQ hY0 hYT d k (by omega) hk s
        ⟨hτ.1.trans hs.1.le, hs.2⟩ word' hword' z hz
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hT := hYT e.val k hek.le hk word hword z hz
    have hlen : |T - τ| ≤ Q := by
      rw [abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1]
    show ‖Elimination.complexProfileJet word (radialValue C ε e.val k q R τ) z‖ ≤ _
    rw [hjet]
    have hB0 : 0 ≤ Q ^ (betaBar (A := A) (D := D)) * 2 ^ D * C.constant * propConst C Y Q d := by
      have := C.constant_positive
      have : 0 ≤ Q ^ (betaBar (A := A) (D := D)) := Real.rpow_nonneg (by linarith) _
      positivity
    calc _ ≤ ‖Elimination.complexProfileJet word (radialValue C ε e.val k q R T) z‖ +
          ‖∫ s in τ..T, Elimination.complexProfileJet word (radialIntegrand C q R e
            (fun w y => radialValue C ε (e.val + 1) k q R w y) s) z‖ := norm_sub_le _ _
      _ ≤ Y + (Q ^ (betaBar (A := A) (D := D)) * 2 ^ D * C.constant * propConst C Y Q d) * |T - τ| :=
          add_le_add hT hint
      _ ≤ Y + (Q ^ (betaBar (A := A) (D := D)) * 2 ^ D * C.constant * propConst C Y Q d) * Q := by
          gcongr
      _ = propConst C Y Q (d + 1) := by simp only [propConst]; ring

theorem logWeight_le {q t : ℝ} (hq : 1 ≤ q) (hqt : q ≤ t) : logWeight q t ≤ t := by
  unfold logWeight
  have hq0 : 0 < q := by linarith
  have ht0 : 0 < t := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos ht0 hq0)
  have h2 : t / q ≤ t := div_le_self ht0.le hq
  linarith

theorem exponent_le_betaBar (i k : ℕ) {word : List (Fin (S.count + 1 + p))}
    (hword : word.length ≤ D) (n : ℕ) :
    (slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ) - n ≤
      betaBar (A := A) (D := D) := by
  have := beta_le_betaBar (A := A) i k hword
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Crude jet bounds for formal truncations on a bounded radial range. -/
theorem norm_jet_formalWord_crude {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (J : ℕ) {q t R Q : ℝ}
    (hq : C.threshold < q) (hqt : q ≤ t) (htR : t ≤ R) (htQ : t ≤ Q)
    (word : List (Fin (S.count + 1 + p))) (hword : word.length ≤ D)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    ‖Elimination.complexProfileJet word (formalWord B i k J q t) z‖ ≤
      J * formalConst C * errorBase C ^ J * (J.factorial : ℝ) *
        Q ^ (betaBar (A := A) (D := D)) * Q ^ length := by
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  have hq0 : 0 < q := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hU := isOpen_coefBox C R
  have hT : ∀ j, AnalyticOnNhd ℂ (formalTerm B i k j q t) (C.box R) :=
    fun j => analyticOnNhd_formalTerm C hik hk j hq0 hqt htR
  have hfun : formalWord B i k J q t = fun y => ∑ j ∈ Finset.range J,
      radialPower (slowWordDegree A.degree i k - j) t * formalTerm B i k j q t y := rfl
  rw [hfun, complexProfileJet_sum hU _ (fun j _ => analyticOnNhd_const.mul (hT j)) word hz]
  have hFC := formalConst_nonneg C
  have hH := one_le_errorBase C
  have hterm : ∀ j ∈ Finset.range J, ‖Elimination.complexProfileJet word (fun y =>
      radialPower (slowWordDegree A.degree i k - j) t * formalTerm B i k j q t y) z‖ ≤
      formalConst C * errorBase C ^ J * (J.factorial : ℝ) *
        Q ^ (betaBar (A := A) (D := D)) * Q ^ length := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [complexProfileJet_const_mul hU (hT j) _ word z hz, norm_mul, norm_radialPower _ ht0]
    have h := norm_jet_formalTerm_le C hik hk j hq0 hqt htR hword hz
    have hpow : t ^ (((slowWordDegree A.degree i k - j : ℚ)) : ℝ) * t ^ (radialJetWeight S word : ℝ) ≤
        Q ^ (betaBar (A := A) (D := D)) := by
      rw [← Real.rpow_add ht0]
      refine rpow_le_of_bounded ht1 htQ ?_ (betaBar_nonneg (A := A) (D := D))
      have := exponent_le_betaBar (A := A) i k hword j
      push_cast; linarith
    have hl : logWeight q t ^ length ≤ Q ^ length :=
      pow_le_pow_left₀ (zero_le_one.trans (one_le_logWeight hq0 hqt))
        ((logWeight_le hq1.le hqt).trans htQ) _
    have hG : B.constant ^ (j + 1) * (j.factorial : ℝ) ≤ errorBase C ^ J * (J.factorial : ℝ) := by
      refine mul_le_mul ?_ (by exact_mod_cast Nat.factorial_le hj.le) (by positivity) (by positivity)
      calc B.constant ^ (j + 1) ≤ errorBase C ^ (j + 1) :=
            pow_le_pow_left₀ B.constant_positive.le (constant_le_errorBase C) _
        _ ≤ errorBase C ^ J := pow_le_pow_right₀ hH (by omega)
    have h0 : 0 ≤ t ^ (radialJetWeight S word : ℝ) := Real.rpow_nonneg ht0.le _
    have h0' : 0 ≤ logWeight q t ^ length :=
      pow_nonneg (zero_le_one.trans (one_le_logWeight hq0 hqt)) _
    calc t ^ (((slowWordDegree A.degree i k - j : ℚ)) : ℝ) *
          ‖Elimination.complexProfileJet word (formalTerm B i k j q t) z‖
        ≤ t ^ (((slowWordDegree A.degree i k - j : ℚ)) : ℝ) * (formalConst C *
            (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
              (t ^ (radialJetWeight S word : ℝ) * logWeight q t ^ length)) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht0.le _)
      _ = formalConst C * (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
            ((t ^ (((slowWordDegree A.degree i k - j : ℚ)) : ℝ) * t ^ (radialJetWeight S word : ℝ)) *
              logWeight q t ^ length) := by ring
      _ ≤ formalConst C * (errorBase C ^ J * (J.factorial : ℝ)) *
            (Q ^ (betaBar (A := A) (D := D)) * Q ^ length) := by
          have := B.constant_positive
          gcongr
          exact Real.rpow_nonneg (by linarith) _
      _ = _ := by ring
  calc _ ≤ ∑ j ∈ Finset.range J, formalConst C * errorBase C ^ J * (J.factorial : ℝ) *
        Q ^ (betaBar (A := A) (D := D)) * Q ^ length := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The radius below which the comparison is replaced by bounded propagation. -/
def smallRadius (ε : ℝ) : ℝ :=
  ((comparisonOrder (A := A) (D := D) + 1 : ℕ) : ℝ) / min C.cutoff ε

theorem smallRadius_spec {ε : ℝ} (hε0 : 0 < ε) :
    min C.cutoff ε * smallRadius C ε = ((comparisonOrder (A := A) (D := D) + 1 : ℕ) : ℝ) := by
  unfold smallRadius
  have : 0 < min C.cutoff ε := lt_min C.cutoff_positive hε0
  field_simp

theorem one_le_smallRadius {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 1 ≤ smallRadius C ε := by
  unfold smallRadius
  have hc : 0 < min C.cutoff ε := lt_min C.cutoff_positive hε0
  have hc1 : min C.cutoff ε ≤ 1 := (min_le_right _ _).trans hε1.le
  rw [le_div_iff₀ hc, one_mul]
  have : (1 : ℝ) ≤ ((comparisonOrder (A := A) (D := D) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  linarith

/-- The bound at the matching radius `min R q₂`. -/
def matchBound (ε : ℝ) : ℝ :=
  (errSum C * errorBase C ^ (comparisonOrder (A := A) (D := D) + 1) *
      ((comparisonOrder (A := A) (D := D)).factorial : ℝ) +
    comparisonOrder (A := A) (D := D) * formalConst C * errorBase C ^ comparisonOrder (A := A) (D := D) *
      ((comparisonOrder (A := A) (D := D)).factorial : ℝ)) *
      smallRadius C ε ^ (betaBar (A := A) (D := D)) * smallRadius C ε ^ length +
  (⌈smallRadius C ε⌉₊ : ℝ) * formalConst C * errorBase C ^ ⌈smallRadius C ε⌉₊ *
    ((⌈smallRadius C ε⌉₊).factorial : ℝ) * smallRadius C ε ^ (betaBar (A := A) (D := D)) *
      smallRadius C ε ^ length

theorem matchBound_parts_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 ≤ (errSum C * errorBase C ^ (comparisonOrder (A := A) (D := D) + 1) *
        ((comparisonOrder (A := A) (D := D)).factorial : ℝ) +
      comparisonOrder (A := A) (D := D) * formalConst C * errorBase C ^ comparisonOrder (A := A) (D := D) *
        ((comparisonOrder (A := A) (D := D)).factorial : ℝ)) *
        smallRadius C ε ^ (betaBar (A := A) (D := D)) * smallRadius C ε ^ length ∧
    0 ≤ (⌈smallRadius C ε⌉₊ : ℝ) * formalConst C * errorBase C ^ ⌈smallRadius C ε⌉₊ *
      ((⌈smallRadius C ε⌉₊).factorial : ℝ) * smallRadius C ε ^ (betaBar (A := A) (D := D)) *
        smallRadius C ε ^ length := by
  have h1 := one_le_smallRadius C hε0 hε1
  have h2 := errSum_nonneg C
  have h3 := formalConst_nonneg C
  have h4 := one_le_errorBase C
  have h5 : 0 ≤ smallRadius C ε ^ (betaBar (A := A) (D := D)) := Real.rpow_nonneg (by linarith) _
  have h6 : 0 ≤ smallRadius C ε := by linarith
  constructor <;> positivity

theorem matchBound_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 0 ≤ matchBound C ε := by
  have := matchBound_parts_nonneg C hε0 hε1
  unfold matchBound; linarith [this.1, this.2]

theorem value_jet_at_match (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hεG : 4 * B.constant * ε ≤ 1)
    {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) (hqq2 : q ≤ smallRadius C ε)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (word : List (Fin (S.count + 1 + p)))
    (hword : word.length ≤ D) {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    ‖Elimination.complexProfileJet word (radialValue C ε i k q R (min R (smallRadius C ε))) z‖ ≤
      matchBound C ε := by
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hqR : q ≤ R := by linarith
  have hU := isOpen_coefBox C R
  set q2 := smallRadius C ε with hq2
  have hq21 := one_le_smallRadius C hε0 hε1
  have hparts := matchBound_parts_nonneg C hε0 hε1
  rcases le_or_gt R q2 with hRq | hRq
  · -- the matching radius is the outer anchor
    rw [min_eq_left hRq]
    set K := outerOrder ε R
    have heq : ∀ y ∈ C.box R, radialValue C ε i k q R R y = formalWord B i k K q R y := by
      intro y hy
      rw [radialValue_outer C ε hik hk q R y, ← outerOrder, radialWordPartial_eq C hik hk K hq0 hqR le_rfl hy]
    rw [complexProfileJet_congr hU heq word z hz]
    have h := norm_jet_formalWord_crude C hik hk K hq hqR le_rfl hRq word hword hz
    have hKq : K ≤ ⌈q2⌉₊ := by
      have h1 : (⌊ε * R⌋₊ : ℝ) ≤ q2 := by
        refine (Nat.floor_le (mul_nonneg hε0.le (by linarith))).trans ?_
        have : ε * R ≤ R := by nlinarith
        linarith
      have h2 : ⌊ε * R⌋₊ ≤ ⌈q2⌉₊ := by
        have := Nat.le_ceil q2
        exact_mod_cast h1.trans this
      have h3 : 1 ≤ ⌈q2⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.le_ceil q2; rw [h0] at this; push_cast at this; linarith)
      exact max_le h3 h2
    have hmono : (K : ℝ) * formalConst C * errorBase C ^ K * (K.factorial : ℝ) ≤
        (⌈q2⌉₊ : ℝ) * formalConst C * errorBase C ^ ⌈q2⌉₊ * ((⌈q2⌉₊).factorial : ℝ) := by
      have hFC := formalConst_nonneg C
      have hH := one_le_errorBase C
      have e1 : (K : ℝ) ≤ ⌈q2⌉₊ := by exact_mod_cast hKq
      have e2 : errorBase C ^ K ≤ errorBase C ^ ⌈q2⌉₊ := pow_le_pow_right₀ hH hKq
      have e3 : (K.factorial : ℝ) ≤ ((⌈q2⌉₊).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hKq
      gcongr
    have hpow0 : 0 ≤ q2 ^ (betaBar (A := A) (D := D)) * q2 ^ length := by
      have : 0 ≤ q2 ^ (betaBar (A := A) (D := D)) := Real.rpow_nonneg (by linarith) _
      positivity
    unfold matchBound
    calc _ ≤ (K : ℝ) * formalConst C * errorBase C ^ K * (K.factorial : ℝ) *
          q2 ^ (betaBar (A := A) (D := D)) * q2 ^ length := h
      _ = ((K : ℝ) * formalConst C * errorBase C ^ K * (K.factorial : ℝ)) *
          (q2 ^ (betaBar (A := A) (D := D)) * q2 ^ length) := by ring
      _ ≤ ((⌈q2⌉₊ : ℝ) * formalConst C * errorBase C ^ ⌈q2⌉₊ * ((⌈q2⌉₊).factorial : ℝ)) *
          (q2 ^ (betaBar (A := A) (D := D)) * q2 ^ length) :=
          mul_le_mul_of_nonneg_right hmono hpow0
      _ ≤ _ := by linarith [hparts.1]
  · -- the matching radius is `q₂`
    rw [min_eq_right hRq.le]
    set J0 := comparisonOrder (A := A) (D := D)
    have hspec := smallRadius_spec C hε0
    rw [← hq2] at hspec
    have hc1 : min C.cutoff ε ≤ C.cutoff := min_le_left _ _
    have hc2 : min C.cutoff ε ≤ ε := min_le_right _ _
    have hJ0q : (J0 : ℝ) ≤ min C.cutoff ε * q2 := by
      rw [hspec]; push_cast; linarith
    have hJc : (J0 : ℝ) ≤ C.cutoff * q2 := hJ0q.trans (mul_le_mul_of_nonneg_right hc1 (by linarith))
    have hJe : (J0 : ℝ) ≤ ε * q2 := hJ0q.trans (mul_le_mul_of_nonneg_right hc2 (by linarith))
    have hsplit : radialValue C ε i k q R q2 = fun y => radialError C ε J0 i k q R q2 y +
        formalWord B i k J0 q q2 y := by
      funext y; unfold radialError; ring
    have hErr := (paramAnalytic_radialError C ε J0 hik hk hq hR).analytic q2 ⟨hqq2, hRq.le⟩
    have hFW := analyticOnNhd_formalWord C hik hk J0 hq0 hqq2 hRq.le
    rw [hsplit, show (fun y => radialError C ε J0 i k q R q2 y + formalWord B i k J0 q q2 y) =
      radialError C ε J0 i k q R q2 + formalWord B i k J0 q q2 from rfl,
      complexProfileJet_add hU hErr hFW word z hz]
    have hcomp := radialError_comparison C ε hε0 hεG (J := J0) le_rfl hq hR hqq2 hRq.le hJc hJe
      (k - i) k (Nat.sub_le k i) hk q2 ⟨le_rfl, hRq.le⟩ word hword z hz
    rw [Nat.sub_sub_self hik] at hcomp
    have hE : ‖Elimination.complexProfileJet word (radialError C ε J0 i k q R q2) z‖ ≤
        errSum C * errorBase C ^ (J0 + 1) * (J0.factorial : ℝ) *
          q2 ^ (betaBar (A := A) (D := D)) * q2 ^ length := by
      refine hcomp.trans ?_
      have hX := errConst_le_errSum C (d := k - i) (by omega)
      have hpow : q2 ^ ((slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ) - J0) ≤
          q2 ^ (betaBar (A := A) (D := D)) :=
        rpow_le_of_bounded hq21 le_rfl (exponent_le_betaBar (A := A) i k hword J0)
          (betaBar_nonneg (A := A) (D := D))
      have hl : logWeight q q2 ^ length ≤ q2 ^ length :=
        pow_le_pow_left₀ (zero_le_one.trans (one_le_logWeight hq0 hqq2)) (logWeight_le hq1.le hqq2) _
      have h0 : 0 ≤ errorBase C ^ (J0 + 1) * (J0.factorial : ℝ) := by
        have := one_le_errorBase C; positivity
      have h0' := errConst_nonneg C (k - i)
      calc errConst C (k - i) * (errorBase C ^ (J0 + 1) * (J0.factorial : ℝ)) *
            (q2 ^ ((slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ) - J0) *
              logWeight q q2 ^ length)
          ≤ errSum C * (errorBase C ^ (J0 + 1) * (J0.factorial : ℝ)) *
            (q2 ^ (betaBar (A := A) (D := D)) * q2 ^ length) := by
            have ha0 : 0 ≤ q2 ^ ((slowWordDegree A.degree i k : ℝ) + (radialJetWeight S word : ℝ) - J0) :=
              Real.rpow_nonneg (by linarith) _
            have hb0 : 0 ≤ logWeight q q2 ^ length :=
              pow_nonneg (zero_le_one.trans (one_le_logWeight hq0 hqq2)) _
            have hA0 : 0 ≤ q2 ^ (betaBar (A := A) (D := D)) := Real.rpow_nonneg (by linarith) _
            exact mul_le_mul (mul_le_mul_of_nonneg_right hX h0) (mul_le_mul hpow hl hb0 hA0)
              (mul_nonneg ha0 hb0) (mul_nonneg (errSum_nonneg C) h0)
        _ = _ := by ring
    have hF := norm_jet_formalWord_crude C hik hk J0 hq hqq2 hRq.le le_rfl word hword hz
    unfold matchBound
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hE hF
      _ = (errSum C * errorBase C ^ (J0 + 1) * (J0.factorial : ℝ) +
            J0 * formalConst C * errorBase C ^ J0 * (J0.factorial : ℝ)) *
            q2 ^ (betaBar (A := A) (D := D)) * q2 ^ length := by ring
      _ ≤ _ := by linarith [hparts.2]

end Hilbert16.AdditivePrimitives
