import Hilbert16.AdditivePrimitives.InwardIntegral
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.AdditivePrimitives.ParametricJets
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
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Jet estimates for formal radial truncations

Jets of a function composed with a diagonal scaling are the scaled jets.
Along the radial path the positive-profile slots are scaled by `w^r` and the
other slots by at most one, so a jet along a word costs the radial jet weight
of the word. Cauchy estimates on the margin between the radii of the slow
coefficients and of the formal primitives bound the jets of the formal
coefficients by their Gevrey bounds.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators Interval

section Scaling

variable {m : ℕ}

/-- Diagonal scaling as a continuous linear map. -/
def diagCLM (c : ComplexSpace m) : ComplexSpace m →L[ℂ] ComplexSpace m :=
  ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj i

@[simp] theorem diagCLM_apply (c y : ComplexSpace m) : diagCLM c y = fun i => c i * y i := by
  funext i; simp [diagCLM]

theorem diagCLM_single (c : ComplexSpace m) (i : Fin m) :
    diagCLM c (Pi.single i 1) = c i • Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The product of the scales along a word. -/
def wordScale (c : ComplexSpace m) (word : List (Fin m)) : ℂ := (word.map c).prod

/-- Jets of a function composed with a diagonal scaling. -/
theorem jet_comp_diag {U V : Set (ComplexSpace m)} (hU : IsOpen U) {f : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f V) (c : ComplexSpace m) (hmaps : ∀ y ∈ U, diagCLM c y ∈ V) :
    ∀ (word : List (Fin m)) {z : ComplexSpace m}, z ∈ U →
      Elimination.complexProfileJet word (fun y => f (diagCLM c y)) z =
        wordScale c word * Elimination.complexProfileJet word f (diagCLM c z)
  | [], _, _ => by simp [wordScale, complexProfileJet]
  | i :: word, z, hz => by
    rw [complexProfileJet_cons, complexProfileJet_cons, coordDeriv]
    have heq : Elimination.complexProfileJet word (fun y => f (diagCLM c y)) =ᶠ[𝓝 z]
        fun y => wordScale c word * Elimination.complexProfileJet word f (diagCLM c y) := by
      filter_upwards [hU.mem_nhds hz] with y hy using jet_comp_diag hU hf c hmaps word hy
    rw [heq.fderiv_eq]
    have hd : DifferentiableAt ℂ (Elimination.complexProfileJet word f) (diagCLM c z) :=
      (analyticOnNhd_jet hf word _ (hmaps z hz)).differentiableAt
    have hcomp : HasFDerivAt (fun y => Elimination.complexProfileJet word f (diagCLM c y))
        ((fderiv ℂ (Elimination.complexProfileJet word f) (diagCLM c z)).comp (diagCLM c)) z :=
      hd.hasFDerivAt.comp z (diagCLM c).hasFDerivAt
    rw [fderiv_const_mul hcomp.differentiableAt, hcomp.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, diagCLM_single,
      map_smul, smul_eq_mul, wordScale, List.map_cons, List.prod_cons, coordDeriv]
    ring

end Scaling

section Weights

variable {S : SlowProfileList} {p : ℕ}

/-- The radial weight of a slot. -/
def slotWeight (S : SlowProfileList) (p : ℕ) : Fin (S.count + 1 + p) → ℚ :=
  Fin.append (fun i => max (additiveSlowWeight S i) 0) (fun _ : Fin p => 0)

theorem radialJetWeight_eq (word : List (Fin (S.count + 1 + p))) :
    radialJetWeight S word = (word.map (slotWeight S p)).sum := rfl

theorem slotWeight_nonneg (i : Fin (S.count + 1 + p)) : 0 ≤ slotWeight S p i := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [slotWeight]
  · simp [slotWeight]

theorem radialJetWeight_nonneg (word : List (Fin (S.count + 1 + p))) :
    0 ≤ radialJetWeight S word := by
  rw [radialJetWeight_eq]
  exact List.sum_nonneg fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact slotWeight_nonneg i

theorem norm_radialScaleVec_le {q w : ℝ} (hq : 0 < q) (hqw : q ≤ w)
    (i : Fin (S.count + 1 + p)) :
    ‖radialScaleVec S (p := p) q w i‖ ≤ w ^ (slotWeight S p i : ℝ) := by
  have hw : 0 < w := hq.trans_le hqw
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [radialScaleVec, Fin.append_left, slotWeight, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (radialScale_nonneg S hq hw a)]
    unfold radialScale
    split_ifs with h
    · rw [max_eq_left h.le]; exact le_rfl
    · rw [max_eq_right (not_lt.mp h)]
      simp only [Rat.cast_zero, Real.rpow_zero]
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · rw [le_div_iff₀ hq]; linarith
      · exact_mod_cast not_lt.mp h
  · simp [radialScaleVec, slotWeight]

theorem norm_wordScale_le {q w : ℝ} (hq : 0 < q) (hqw : q ≤ w) :
    ∀ word : List (Fin (S.count + 1 + p)),
      ‖wordScale (radialScaleVec S (p := p) q w) word‖ ≤ w ^ (radialJetWeight S word : ℝ)
  | [] => by simp [wordScale, radialJetWeight]
  | i :: word => by
    have hw : 0 < w := hq.trans_le hqw
    rw [wordScale, List.map_cons, List.prod_cons, norm_mul]
    have h1 := norm_radialScaleVec_le (S := S) (p := p) hq hqw i
    have h2 := norm_wordScale_le hq hqw word
    rw [wordScale] at h2
    have hsplit : radialJetWeight S (i :: word) = slotWeight S p i + radialJetWeight S word := by
      simp [radialJetWeight_eq]
    rw [hsplit, Rat.cast_add, Real.rpow_add hw]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg hw.le _)

theorem selectedJetWord_length_le {n : ℕ} (word : List (Fin n)) (s : Finset (Fin word.length)) :
    (selectedJetWord word s).length ≤ word.length := by
  unfold selectedJetWord
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem sum_map_filter_add_not {α M : Type*} [AddCommMonoid M] (f : α → M) (P : α → Prop)
    [DecidablePred P] : ∀ l : List α,
      ((l.filter fun a => decide (P a)).map f).sum +
        ((l.filter fun a => decide (¬ P a)).map f).sum = (l.map f).sum
  | [] => by simp
  | a :: l => by
    have ih := sum_map_filter_add_not f P l
    by_cases h : P a
    · simp [List.filter_cons, h, ← ih, add_assoc]
    · simp [List.filter_cons, h, ← ih]
      abel

theorem radialJetWeight_selected (word : List (Fin (S.count + 1 + p)))
    (s : Finset (Fin word.length)) :
    radialJetWeight S (selectedJetWord word s) +
      radialJetWeight S (selectedJetWord word (Finset.univ \ s)) = radialJetWeight S word := by
  simp only [radialJetWeight_eq, selectedJetWord, List.map_map]
  have h := sum_map_filter_add_not (slotWeight S p ∘ fun i => word.get i) (fun i => i ∈ s)
    (List.finRange word.length)
  have hc : (List.filter (fun i => decide (i ∈ Finset.univ \ s)) (List.finRange word.length)) =
      List.filter (fun i => decide (¬ i ∈ s)) (List.finRange word.length) := by
    congr 1; funext i; simp
  rw [hc, h]
  conv_rhs => rw [← List.map_get_finRange word]
  rw [List.map_map]

end Weights

section FormalJets

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

theorem norm_radialLog_pow_le {q w : ℝ} (hq : 0 < q) (hqw : q ≤ w) {l N : ℕ} (hl : l ≤ N) :
    ‖radialLog q w ^ l‖ ≤ (1 + Real.log (w / q)) ^ N := by
  have hw : 0 < w := hq.trans_le hqw
  have hL : radialLog q w = ((Real.log (w / q) : ℝ) : ℂ) := by
    unfold radialLog; rw [Real.log_div hw.ne' hq.ne']; push_cast; ring
  have hL0 : 0 ≤ Real.log (w / q) := Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith)
  rw [hL, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
  calc Real.log (w / q) ^ l ≤ (1 + Real.log (w / q)) ^ l := by gcongr; linarith
    _ ≤ (1 + Real.log (w / q)) ^ N := pow_le_pow_right₀ (by linarith) hl

theorem radialArguments_eq_diag (q w : ℝ) (z : ComplexSpace (S.count + 1 + p)) :
    radialArguments S q w z = diagCLM (radialScaleVec S q w) z := by
  rw [radialArguments_eq, diagCLM_apply]

/-- Jet bounds for one slow order of the formal primitive along the radial path. -/
theorem norm_jet_formalTerm {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (j : ℕ) {q w R : ℝ}
    (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R) (word : List (Fin (S.count + 1 + p)))
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    ‖Elimination.complexProfileJet word (formalTerm B i k j q w) z‖ ≤
      ((k - i + 1 : ℕ) : ℝ) * (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
        ((word.length : ℝ) / coefMargin C) ^ word.length *
          w ^ (radialJetWeight S word : ℝ) * (1 + Real.log (w / q)) ^ (k - i) := by
  have hU := isOpen_coefBox C R
  set c := radialScaleVec S (p := p) q w
  have hmaps : ∀ y ∈ C.box R, diagCLM c y ∈ primBox B := fun y hy => by
    rw [← radialArguments_eq_diag]
    exact coefInnerBox_subset C (radialArguments_mem_innerBox C hq hqw hwR hy)
  have hcoef : ∀ l, AnalyticOnNhd ℂ (fun y => (B.polynomial i k j y).coeff l) (primBox B) :=
    fun l => B.analytic i k j l hik hk
  have hterm : ∀ l, AnalyticOnNhd ℂ (fun y => (B.polynomial i k j (radialArguments S q w y)).coeff l *
      radialLog q w ^ l) (C.box R) := by
    intro l y hy
    refine AnalyticAt.mul ?_ analyticAt_const
    exact (hcoef l (radialArguments S q w y) (by rw [radialArguments_eq_diag]; exact hmaps y hy)).comp
      (analyticOnNhd_radialArguments q w y (mem_univ _))
  have hfun : formalTerm B i k j q w = fun y => ∑ l ∈ Finset.range (k - i + 1),
      (B.polynomial i k j (radialArguments S q w y)).coeff l * radialLog q w ^ l := rfl
  rw [hfun, complexProfileJet_sum hU _ (fun l _ => hterm l) word hz]
  have hx : radialArguments S q w z ∈ coefInnerBox C := radialArguments_mem_innerBox C hq hqw hwR hz
  have hM : ∀ l ∈ Finset.range (k - i + 1), ∀ y ∈ Metric.closedBall (diagCLM c z) (coefMargin C),
      ‖(B.polynomial i k j y).coeff l‖ ≤ B.constant ^ (j + 1) * (j.factorial : ℝ) := by
    intro l hl y hy
    rw [← radialArguments_eq_diag] at hy
    have hyB := closedBall_subset_primBox C hx hy
    refine le_trans ?_ (B.gevrey i k j y hik hk hyB.1 hyB.2)
    exact Finset.single_le_sum (f := fun l => ‖(B.polynomial i k j y).coeff l‖)
      (fun _ _ => norm_nonneg _) hl
  have hball : Metric.closedBall (diagCLM c z) (coefMargin C) ⊆ primBox B := by
    rw [← radialArguments_eq_diag]; exact closedBall_subset_primBox C hx
  calc ‖∑ l ∈ Finset.range (k - i + 1), Elimination.complexProfileJet word
        (fun y => (B.polynomial i k j (radialArguments S q w y)).coeff l * radialLog q w ^ l) z‖
      ≤ ∑ l ∈ Finset.range (k - i + 1), (B.constant ^ (j + 1) * (j.factorial : ℝ)) *
          ((word.length : ℝ) / coefMargin C) ^ word.length *
            w ^ (radialJetWeight S word : ℝ) * (1 + Real.log (w / q)) ^ (k - i) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        have h1 : (fun y => (B.polynomial i k j (radialArguments S q w y)).coeff l *
            radialLog q w ^ l) = fun y => radialLog q w ^ l *
              (B.polynomial i k j (diagCLM c y)).coeff l := by
          funext y; rw [radialArguments_eq_diag, mul_comm]
        have hcomp : AnalyticOnNhd ℂ (fun y => (B.polynomial i k j (diagCLM c y)).coeff l)
            (C.box R) := fun y hy => (hcoef l _ (hmaps y hy)).comp ((diagCLM c).analyticAt y)
        rw [h1, complexProfileJet_const_mul hU hcomp _ word z hz,
          jet_comp_diag hU (hcoef l) c hmaps word hz, norm_mul, norm_mul]
        have hj := norm_complexProfileJet_le (hcoef l) (coefMargin_pos C) hball (hM l hl) word
        have hs := norm_wordScale_le (S := S) (p := p) hq hqw word
        have hL := norm_radialLog_pow_le hq hqw (Finset.mem_range_succ_iff.mp hl)
        have h0 : 0 ≤ B.constant ^ (j + 1) * (j.factorial : ℝ) := by
          have := B.constant_positive; positivity
        have h0' : 0 ≤ ((word.length : ℝ) / coefMargin C) ^ word.length := by
          have := coefMargin_pos C; positivity
        have hw0 : 0 ≤ w ^ (radialJetWeight S word : ℝ) :=
          Real.rpow_nonneg (hq.le.trans hqw) _
        have hl0 : 0 ≤ (1 + Real.log (w / q)) ^ (k - i) := by
          have : 0 ≤ Real.log (w / q) := Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith)
          positivity
        calc ‖radialLog q w ^ l‖ * (‖wordScale c word‖ *
              ‖Elimination.complexProfileJet word (fun y => (B.polynomial i k j y).coeff l)
                (diagCLM c z)‖)
            ≤ (1 + Real.log (w / q)) ^ (k - i) * (w ^ (radialJetWeight S word : ℝ) *
                ((B.constant ^ (j + 1) * (j.factorial : ℝ)) *
                  ((word.length : ℝ) / coefMargin C) ^ word.length)) := by
              gcongr
          _ = _ := by ring
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end FormalJets

section Abstract

theorem continuousOn_weight {q a : ℝ} {S : ℕ} (hq : 0 < q) {t R : ℝ} (ht : 0 < t) :
    ContinuousOn (fun s : ℝ => s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S) (Icc t R) := by
  refine ContinuousOn.mul ?_ ?_
  · exact continuousOn_id.rpow_const fun x hx => Or.inl (ht.trans_le hx.1).ne'
  · refine (continuousOn_const.add ?_).pow S
    refine Real.continuousOn_log.comp (continuousOn_id.div_const q) fun x hx => ?_
    exact (div_pos (ht.trans_le hx.1) hq).ne'

theorem weight_nonneg {q s a : ℝ} {S : ℕ} (hq : 0 < q) (hqs : q ≤ s) :
    0 ≤ s ^ (-a) * (1 + Real.log (s / q)) ^ S := by
  have : 0 ≤ Real.log (s / q) := Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith)
  have hs : 0 ≤ s ^ (-a) := Real.rpow_nonneg (hq.le.trans hqs) _
  positivity

/-- One inward comparison step with logarithmically weighted powers. -/
theorem inward_step {q t R a K0 K M : ℝ} {S : ℕ} (hq : 0 < q) (hqt : q ≤ t) (htR : t ≤ R)
    (ha : (S : ℝ) / 2 + 1 ≤ a) {E F : ℝ → ℂ} (hE : E t = E R - ∫ s in t..R, F s)
    (hFb : ∀ s ∈ Icc t R, ‖F s‖ ≤ K * M * (s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S))
    (hER : ‖E R‖ ≤ K0 * M * (R ^ (-a) * (1 + Real.log (R / q)) ^ S))
    (hK0 : 0 ≤ K0) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ‖E t‖ ≤ 2 ^ S * (K0 + K) * M * (t ^ (-a) * (1 + Real.log (t / q)) ^ S) := by
  have ht : 0 < t := hq.trans_le hqt
  have hint : IntervalIntegrable (fun s => K * M * (s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S))
      volume t R :=
    ((continuousOn_const.mul (continuousOn_weight (a := a) (S := S) hq ht))).intervalIntegrable_of_Icc htR
  have h1 : ‖∫ s in t..R, F s‖ ≤ K * M * (2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le htR
      (Eventually.of_forall fun s hs => hFb s ⟨hs.1.le, hs.2⟩) hint).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_weighted_tail_le hq hqt htR ha) (mul_nonneg hK hM)
  have h2 : ‖E R‖ ≤ K0 * M * (2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S)) :=
    hER.trans (mul_le_mul_of_nonneg_left (weighted_tail_point_le hq hqt htR (by linarith))
      (mul_nonneg hK0 hM))
  rw [hE]
  calc ‖E R - ∫ s in t..R, F s‖ ≤ ‖E R‖ + ‖∫ s in t..R, F s‖ := norm_sub_le _ _
    _ ≤ K0 * M * (2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S)) +
        K * M * (2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S)) := add_le_add h2 h1
    _ = _ := by ring

/-- Geometric control of a Gevrey tail below the optimal order. -/
theorem gevrey_tail_le {G R θ : ℝ} {J K : ℕ} (hG : 0 ≤ G) (hR : 0 < R) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hratio : G * K ≤ θ * R) :
    ∑ j ∈ Finset.Ico J K, G ^ (j + 1) * (j.factorial : ℝ) / R ^ j ≤
      (1 - θ)⁻¹ * (G ^ (J + 1) * (J.factorial : ℝ) / R ^ J) := by
  set a : ℕ → ℝ := fun j => G ^ (j + 1) * (j.factorial : ℝ) / R ^ j with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by simp only [ha]; positivity
  have hstep : ∀ j, j + 1 ≤ K → a (j + 1) ≤ θ * a j := by
    intro j hj
    simp only [ha]
    have hjK : G * ((j + 1 : ℕ) : ℝ) ≤ θ * R := by
      refine le_trans ?_ hratio
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hG
    rw [pow_succ G (j + 1), Nat.factorial_succ, pow_succ R j]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    calc G ^ (j + 1) * G * ((j + 1 : ℝ) * (j.factorial : ℝ))
        = (G * (j + 1 : ℝ)) * (G ^ (j + 1) * (j.factorial : ℝ)) := by ring
      _ ≤ (θ * R) * (G ^ (j + 1) * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hjK) (by positivity)
      _ = θ * (G ^ (j + 1) * (j.factorial : ℝ) / R ^ j) * (R ^ j * R) := by
          field_simp
  have hgeo : ∀ n, J + n ≤ K → ∀ i, i ≤ n → a (J + i) ≤ θ ^ i * a J := by
    intro n hn i hi
    induction i with
    | zero => simp
    | succ i ih =>
      calc a (J + (i + 1)) = a ((J + i) + 1) := by ring_nf
        _ ≤ θ * a (J + i) := hstep _ (by omega)
        _ ≤ θ * (θ ^ i * a J) := mul_le_mul_of_nonneg_left (ih (by omega)) hθ0
        _ = θ ^ (i + 1) * a J := by ring
  rcases le_or_gt K J with hKJ | hJK
  · rw [Finset.Ico_eq_empty_of_le hKJ, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (ha0 J)
  · obtain ⟨n, rfl⟩ : ∃ n, K = J + n := ⟨K - J, by omega⟩
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    calc ∑ i ∈ Finset.range n, a (J + i) ≤ ∑ i ∈ Finset.range n, θ ^ i * a J :=
          Finset.sum_le_sum fun i hi => hgeo n le_rfl i (Finset.mem_range.mp hi).le
      _ = (∑ i ∈ Finset.range n, θ ^ i) * a J := by rw [Finset.sum_mul]
      _ ≤ (1 - θ)⁻¹ * a J := by
          refine mul_le_mul_of_nonneg_right ?_ (ha0 J)
          rw [geom_sum_eq hθ.ne]
          have h1θ : 0 < 1 - θ := by linarith
          have hθn : 0 ≤ θ ^ n := pow_nonneg hθ0 n
          rw [div_le_iff_of_neg (by linarith : θ - 1 < 0)]
          rw [show (1 - θ)⁻¹ * (θ - 1) = -1 by field_simp; ring]
          linarith

end Abstract

section ErrorIdentity

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

/-- The box of the slow coefficients of `A`. -/
theorem primBox_subset_coefficientBox : primBox B ⊆
    {x | ‖fun i : Fin (S.count + 1) => x (Fin.castAdd p i)‖ < A.profileRadius ∧
      ‖(fun i : Fin p => x (Fin.natAdd (S.count + 1) i)) - A.parameterCenter‖ < A.parameterRadius} :=
  fun _ hx => ⟨hx.1.trans B.profileRadius_smaller, hx.2.trans B.parameterRadius_smaller⟩

theorem analyticOnNhd_slowCoefficient (e : Fin length) (a : ℕ) {q w R : ℝ} (hq : 0 < q)
    (hqw : q ≤ w) (hwR : w ≤ R) :
    AnalyticOnNhd ℂ (fun z => A.coefficient e a (radialArguments S q w z)) (C.box R) := by
  intro z hz
  have hx := primBox_subset_coefficientBox (B := B)
    (coefInnerBox_subset C (radialArguments_mem_innerBox C hq hqw hwR hz))
  exact (A.analytic e a _ hx).comp (analyticOnNhd_radialArguments q w z (mem_univ _))

theorem analyticOnNhd_radialSlowPartial (e : Fin length) (L0 : ℕ) {q w R : ℝ} (hq : 0 < q)
    (hqw : q ≤ w) (hwR : w ≤ R) :
    AnalyticOnNhd ℂ (radialSlowPartial A e L0 q w) (C.box R) := by
  intro z hz
  unfold radialSlowPartial
  exact Finset.analyticAt_fun_sum _ fun a _ =>
    analyticAt_const.mul (analyticOnNhd_slowCoefficient C e a hq hqw hwR z hz)

theorem continuousOn_radialSlowPartial (e : Fin length) (L0 : ℕ) {q R : ℝ} (hq : 0 < q) :
    ContinuousOn (fun wz : ℝ × ComplexSpace (S.count + 1 + p) =>
      radialSlowPartial A e L0 q wz.1 wz.2) (Icc q R ×ˢ C.box R) := by
  unfold radialSlowPartial
  refine continuousOn_finset_sum _ fun a _ => ?_
  refine ContinuousOn.mul ?_ ?_
  · refine (Complex.continuous_exp.comp_continuousOn ?_).pow a
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((Real.continuousOn_log.mono fun x hx => ne_of_gt hx).comp continuousOn_fst
        fun x hx => (hq.trans_le hx.1.1 : (0 : ℝ) < x.1))).neg
  · have hmaps : MapsTo (fun wz : ℝ × ComplexSpace (S.count + 1 + p) =>
        radialArguments S q wz.1 wz.2) (Icc q R ×ˢ C.box R)
        {x | ‖fun i : Fin (S.count + 1) => x (Fin.castAdd p i)‖ < A.profileRadius ∧
          ‖(fun i : Fin p => x (Fin.natAdd (S.count + 1) i)) - A.parameterCenter‖ <
            A.parameterRadius} := fun x hx =>
      primBox_subset_coefficientBox (B := B)
        (coefInnerBox_subset C (radialArguments_mem_innerBox C hq hx.1.1 hx.1.2 hx.2))
    refine (A.analytic e a).continuousOn.comp ?_ hmaps
    exact (continuousOn_radialArguments hq).mono fun x hx =>
      ⟨(hq.trans_le hx.1.1 : (0 : ℝ) < x.1), mem_univ _⟩

theorem paramAnalytic_formalWord {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (J : ℕ) {q R : ℝ}
    (hq : 0 < q) : ParamAnalytic (C.box R) (fun w z => formalWord B i k J q w z) q R :=
  ⟨fun w hw => analyticOnNhd_formalWord C hik hk J hq hw.1 hw.2, continuousOn_formalWord C hik hk J hq⟩

theorem paramAnalytic_radialValue (ε : ℝ) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) {q R : ℝ}
    (hq : C.threshold < q) (hR : 4 * q < R) :
    ParamAnalytic (C.box R) (fun w z => radialValue C ε i k q R w z) q R :=
  paramAnalytic_radialSolution C ε hq hR (k - i) k (Nat.sub_le k i) hk

/-- Actual minus formal primitive. -/
def radialError (ε : ℝ) (J i k : ℕ) (q R w : ℝ) (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  radialValue C ε i k q R w z - formalWord B i k J q w z

theorem paramAnalytic_radialError (ε : ℝ) (J : ℕ) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length)
    {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) :
    ParamAnalytic (C.box R) (fun w z => radialError C ε J i k q R w z) q R := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have h1 := paramAnalytic_radialValue C ε hik hk hq hR
  have h2 := paramAnalytic_formalWord C hik hk J hq0 (R := R)
  exact ⟨fun w hw => (h1.analytic w hw).sub (h2.analytic w hw), h1.continuous.sub h2.continuous⟩

theorem paramAnalytic_formalResidual (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length)
    (J : ℕ) {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) :
    ParamAnalytic (C.box R) (fun s z => formalResidual C e k J q R s z) q R := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  refine ⟨fun s hs => ?_, ?_⟩
  · intro z hz
    unfold formalResidual
    refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun b _ => ?_)
    refine (analyticAt_const.mul (analyticOnNhd_formalTerm C (by omega) hk b hq0 hs.1 hs.2 z hz)).mul ?_
    exact (C.analytic q R e s hq hR hs z hz).sub
      (analyticOnNhd_radialSlowPartial C e (J - b) hq0 hs.1 hs.2 z hz)
  · unfold formalResidual
    have hpos : ∀ x ∈ Icc q R ×ˢ C.box R, (0 : ℝ) < (x : ℝ × ComplexSpace (S.count + 1 + p)).1 :=
      fun x hx => hq0.trans_le hx.1.1
    refine ContinuousOn.mul ?_ (continuousOn_finset_sum _ fun b _ => ?_)
    · refine ContinuousOn.div ((continuousOn_radialPower _).comp continuousOn_fst hpos)
        (Complex.continuous_ofReal.comp_continuousOn continuousOn_fst) fun x hx => ?_
      exact Complex.ofReal_ne_zero.mpr (hpos x hx).ne'
    · refine ContinuousOn.mul (ContinuousOn.mul ((continuousOn_radialPower _).comp continuousOn_fst hpos)
        (continuousOn_formalTerm C (by omega) hk b hq0)) ?_
      exact (C.continuous q R e hq hR).sub (continuousOn_radialSlowPartial C e (J - b) hq0)

end ErrorIdentity

section ErrorIntegral

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

theorem radialIntegrand_sub (q R : ℝ) (e : Fin length)
    (Y₁ Y₂ : ℝ → ComplexSpace (S.count + 1 + p) → ℂ) (s : ℝ) (z : ComplexSpace (S.count + 1 + p)) :
    radialIntegrand C q R e (fun w y => Y₁ w y - Y₂ w y) s z =
      radialIntegrand C q R e Y₁ s z - radialIntegrand C q R e Y₂ s z := by
  unfold radialIntegrand; ring

/-- The inward integral equation of the error of a formal truncation. -/
theorem radialError_integral (ε : ℝ) (J : ℕ) (e : Fin length) {k : ℕ} (hek : e.val < k)
    (hk : k ≤ length) {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) {t : ℝ}
    (ht : t ∈ Icc q R) {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    radialError C ε J e.val k q R t z = radialError C ε J e.val k q R R z -
      ∫ s in t..R, (radialIntegrand C q R e (fun w y => radialError C ε J (e.val + 1) k q R w y) s z +
        formalResidual C e k J q R s z) := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hV := radialValue_word C ε (q := q) (R := R) e hek
  set Y' : ℝ → ComplexSpace (S.count + 1 + p) → ℂ := fun w y => radialValue C ε (e.val + 1) k q R w y
    with hY'
  have hY'eq : radialSolution C ε q R (k - (e.val + 1)) k = Y' := rfl
  rw [hY'eq] at hV
  have hG1 := paramAnalytic_radialIntegrand C hq hR e
    (paramAnalytic_radialValue C ε (i := e.val + 1) (k := k) (by omega) hk hq hR)
  have hFW' := paramAnalytic_formalWord C (i := e.val + 1) (k := k) (by omega) hk J hq0 (R := R)
  have hG2 := paramAnalytic_radialIntegrand C hq hR e hFW'
  have hRes := paramAnalytic_formalResidual C e hek hk J hq hR
  have hsub : Icc t R ⊆ Icc q R := Icc_subset_Icc ht.1 le_rfl
  have hc1 : ContinuousOn (fun s => radialIntegrand C q R e Y' s z) (Icc t R) :=
    (hG1.continuousOn_slice hz).mono hsub
  have hc2 : ContinuousOn (fun s => radialIntegrand C q R e (fun w y => formalWord B (e.val + 1) k J q w y) s z
      - formalResidual C e k J q R s z) (Icc t R) :=
    ((hG2.continuousOn_slice hz).sub (hRes.continuousOn_slice hz)).mono hsub
  have hFWD : ∀ s, formalWordDeriv B e k J q s z =
      radialIntegrand C q R e (fun w y => formalWord B (e.val + 1) k J q w y) s z -
        formalResidual C e k J q R s z := by
    intro s; rw [← formalResidual_eq C e hek J q R s z]; ring
  have hftc : ∫ s in t..R, formalWordDeriv B e k J q s z =
      formalWord B e.val k J q R z - formalWord B e.val k J q t z := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => formalWord B e.val k J q s z) (fun s hs => ?_) ?_
    · rw [uIcc_of_le ht.2] at hs
      exact hasDerivAt_formalWord C e hek hk J hq0 (ht.1.trans hs.1) hs.2 hz
    · simp_rw [hFWD]
      exact hc2.intervalIntegrable_of_Icc ht.2
  have hint1 : IntervalIntegrable (fun s => radialIntegrand C q R e Y' s z) volume t R :=
    hc1.intervalIntegrable_of_Icc ht.2
  have hint2 : IntervalIntegrable (fun s => formalWordDeriv B e k J q s z) volume t R := by
    simp_rw [hFWD]; exact hc2.intervalIntegrable_of_Icc ht.2
  have hpt : ∀ s, radialIntegrand C q R e Y' s z - formalWordDeriv B e k J q s z =
      radialIntegrand C q R e (fun w y => radialError C ε J (e.val + 1) k q R w y) s z +
        formalResidual C e k J q R s z := by
    intro s
    rw [hFWD]
    have : (fun w y => radialError C ε J (e.val + 1) k q R w y) =
        fun w y => Y' w y - formalWord B (e.val + 1) k J q w y := rfl
    rw [this, radialIntegrand_sub]
    ring
  have key : ∫ s in t..R, (radialIntegrand C q R e
        (fun w y => radialError C ε J (e.val + 1) k q R w y) s z + formalResidual C e k J q R s z) =
      (∫ s in t..R, radialIntegrand C q R e Y' s z) -
        (formalWord B e.val k J q R z - formalWord B e.val k J q t z) := by
    rw [← hftc, ← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr fun s _ => (hpt s).symm
  rw [key]
  unfold radialError
  rw [hV]
  simp only [intervalIntegral.integral_same, sub_zero]
  ring

end ErrorIntegral

section ErrorJets

variable {m : ℕ}

theorem complexProfileJet_sub {U : Set (ComplexSpace m)} (hU : IsOpen U) {f g : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (word : List (Fin m))
    {z : ComplexSpace m} (hz : z ∈ U) :
    Elimination.complexProfileJet word (fun y => f y - g y) z =
      Elimination.complexProfileJet word f z - Elimination.complexProfileJet word g z := by
  have hg' : AnalyticOnNhd ℂ (fun y => (-1 : ℂ) * g y) U := analyticOnNhd_const.mul hg
  have h1 : (fun y => f y - g y) = f + fun y => (-1 : ℂ) * g y := by funext y; simp; ring
  rw [h1, complexProfileJet_add hU hf hg' word z hz, complexProfileJet_const_mul hU hg _ word z hz]
  ring

theorem ParamAnalytic.add {U : Set (ComplexSpace m)} {G₁ G₂ : ℝ → ComplexSpace m → ℂ} {a b : ℝ}
    (h₁ : ParamAnalytic U G₁ a b) (h₂ : ParamAnalytic U G₂ a b) :
    ParamAnalytic U (fun s z => G₁ s z + G₂ s z) a b :=
  ⟨fun s hs => (h₁.analytic s hs).add (h₂.analytic s hs), h₁.continuous.add h₂.continuous⟩

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

/-- The integrand of the error equation. -/
def errorIntegrand (ε : ℝ) (J : ℕ) (e : Fin length) (k : ℕ) (q R s : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  radialIntegrand C q R e (fun w y => radialError C ε J (e.val + 1) k q R w y) s z +
    formalResidual C e k J q R s z

theorem paramAnalytic_errorIntegrand (ε : ℝ) (J : ℕ) (e : Fin length) {k : ℕ} (hek : e.val < k)
    (hk : k ≤ length) {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) :
    ParamAnalytic (C.box R) (fun s z => errorIntegrand C ε J e k q R s z) q R :=
  (paramAnalytic_radialIntegrand C hq hR e
    (paramAnalytic_radialError C ε J (i := e.val + 1) (k := k) (by omega) hk hq hR)).add
    (paramAnalytic_formalResidual C e hek hk J hq hR)

/-- The inward integral equation for the jets of the error. -/
theorem jet_radialError_integral (ε : ℝ) (J : ℕ) (e : Fin length) {k : ℕ} (hek : e.val < k)
    (hk : k ≤ length) {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) {t : ℝ}
    (ht : t ∈ Icc q R) (word : List (Fin (S.count + 1 + p))) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.box R) :
    Elimination.complexProfileJet word (radialError C ε J e.val k q R t) z =
      Elimination.complexProfileJet word (radialError C ε J e.val k q R R) z -
        ∫ s in t..R, Elimination.complexProfileJet word (errorIntegrand C ε J e k q R s) z := by
  have hU := isOpen_coefBox C R
  have hqR : q ≤ R := ht.1.trans ht.2
  have hErr := paramAnalytic_radialError C ε J (i := e.val) (k := k) hek.le hk hq hR
  have hG := (paramAnalytic_errorIntegrand C ε J e hek hk hq hR).mono ht.1 le_rfl
  have heq : ∀ y ∈ C.box R, radialError C ε J e.val k q R t y =
      (fun y => radialError C ε J e.val k q R R y -
        ∫ s in t..R, errorIntegrand C ε J e k q R s y) y :=
    fun y hy => radialError_integral C ε J e hek hk hq hR ht hy
  rw [complexProfileJet_congr hU heq word z hz,
    complexProfileJet_sub hU (hErr.analytic R ⟨hqR, le_rfl⟩)
      (hG.analyticOnNhd_integral hU ht.2) word hz,
    hG.jet_integral hU ht.2 word hz]

end ErrorJets

end Hilbert16.AdditivePrimitives
