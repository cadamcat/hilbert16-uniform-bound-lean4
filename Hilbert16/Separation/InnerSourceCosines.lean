import Mathlib.Analysis.Real.Pi.Bounds
import Hilbert16.Separation.BelowGoodTail
import Hilbert16.Separation.CollarDefects
/-!
Inner sources retain a reciprocal-rate cosine margin even in the upper
half of a selected good collar. The unused side-width margin and the
positive retained scales throughout the full room supply this estimate.
Source: §3, lines 284–290, 647–661 and 990–997.
-/

open Set Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Changing the lateral sign leaves every cosine unchanged. -/
theorem cos_signedPhase_InnerSourceCosines (geometry : AngularGeometry P) (sign : Bool)
    (j l : Fin m) (u v : ℝ) :
    Real.cos (signedPhase geometry sign j l u v) =
      Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) := by
  cases sign <;> simp [signedPhase, lateralSign]

/-- Positivity of the retained real scale forbids a zero of its cosine
anywhere in the original room. -/
theorem cos_signedPhase_pos (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) : 0 < Real.cos (signedPhase geometry sign j l u v) := by
  have hf := geometry.reference_positive sign j l u (by simpa only [atHeight_re] using hv.1)
  have hcos := retained_cosine_lower_bound geometry hjl hv
  rw [atHeight_re] at hcos
  rw [cos_signedPhase_InnerSourceCosines]
  exact (div_pos (Real.exp_pos _) (pow_pos (by linarith only [hf]) _)).trans_le hcos

/-- The good phase selects the positive-cosine component throughout each
positive-height vertical slice, including above the good contour. -/
theorem signedPhase_lt_pi_div_two (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (herror : geometry.error.value u < 1) :
    signedPhase geometry sign j l u v < Real.pi / 2 := by
  have hu : (geometry.room sign j).start < u := by simpa only [atHeight_re] using hv.1
  let a := (geometry.room sign j).good u
  let f := signedPhase geometry sign j l u
  have ha : atHeight sign u a ∈ (geometry.room sign j).domain := good_height_mem_band _ hu
  have hapos := ((geometry.room sign j).collar_small u hu).1
  have hfGood : f a < Real.pi / 2 :=
    (signedPhase_le_owning geometry ha hjl hapos.le herror.le).trans_lt
      (geometry.good_phase sign j u hu).2
  by_cases hva : v ≤ a
  · have hmono := (signedPhase_strictMonoOn geometry hu hjl herror).monotoneOn
    exact (hmono ((atHeight_mem_band_iff _ _ _).mp hv).2
      ((atHeight_mem_band_iff _ _ _).mp ha).2 hva).trans_lt hfGood
  · have hav := (lt_of_not_ge hva).le
    by_contra hbad
    have hfV : Real.pi / 2 ≤ f v := le_of_not_gt hbad
    have hmem (t : ℝ) (ht : t ∈ Icc a v) :
        atHeight sign u t ∈ (geometry.room sign j).domain := by
      apply (atHeight_mem_band_iff _ _ _).mpr
      have h₁ := ((atHeight_mem_band_iff _ _ _).mp ha).2.1
      have h₂ := ((atHeight_mem_band_iff _ _ _).mp hv).2.2
      exact ⟨hu, h₁.trans_le ht.1, ht.2.trans_lt h₂⟩
    have hcont : ContinuousOn f (Icc a v) := fun t ht =>
      (hasDerivAt_signedPhase geometry (l := l) (hmem t ht)).continuousAt.continuousWithinAt
    obtain ⟨t, ht, heq⟩ := (intermediate_value_Icc hav hcont) ⟨hfGood.le, hfV⟩
    have hpositive := cos_signedPhase_pos geometry (hmem t ht) hjl
    change 0 < Real.cos (f t) at hpositive
    rw [heq, Real.cos_pi_div_two] at hpositive
    exact (lt_irrefl 0) hpositive

/-- Comparable owning and retained rates transfer the owning margin;
widely separated rates instead make the retained phase uniformly central. -/
theorem retained_cosine_ge_reciprocal_rate_of_owning_bound (geometry : AngularGeometry P)
    {sign : Bool} {j l : Fin m} {z : ℂ} {c : ℝ}
    (hz : z ∈ (geometry.room sign j).domain) (hjl : j ≤ l)
    (hheight : 0 ≤ signedHeight sign z) (herror : geometry.error.value z.re ≤ 1 / 2)
    (hc : 0 < c) (hfloor : 1 ≤ P.rate l z.re)
    (hown : c / P.rate j z.re ≤ Real.cos (((geometry.determination sign j).logarithm j z).im)) :
    min (c / 8) (1 / 2) / P.rate l z.re ≤
      Real.cos (((geometry.determination sign j).logarithm l z).im) := by
  let v := signedHeight sign z
  let a := P.rate j z.re
  let b := P.rate l z.re
  let x := signedPhase geometry sign j j z.re v
  let y := signedPhase geometry sign j l z.re v
  have hvpos : 0 ≤ v := hheight
  have ha : 0 < a := geometry.rates_positive sign j z.re hz.1
  have hb : 0 < b := zero_lt_one.trans_le hfloor
  have hv : atHeight sign z.re v ∈ (geometry.room sign j).domain := by
    simpa only [v, atHeight_signedHeight] using hz
  have herr : geometry.error.value z.re < 1 := lt_of_le_of_lt herror (by norm_num)
  have hx : x < Real.pi / 2 := signedPhase_lt_pi_div_two geometry hv le_rfl herr
  have hy0 : 0 ≤ y := signedPhase_nonnegative geometry hv hjl hheight (herror.trans (by norm_num))
  have hyx : y ≤ x := signedPhase_le_owning geometry hv hjl hheight (herror.trans (by norm_num))
  have hcosx : c / a ≤ Real.cos x := by
    simpa only [x, cos_signedPhase_InnerSourceCosines, v, atHeight_signedHeight, a] using hown
  have hminpos : 0 < min (c / 8) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hresult : min (c / 8) (1 / 2) / b ≤ Real.cos y := by
    by_cases hab : a ≤ 8 * b
    · have hden : c / (8 * b) ≤ c / a := div_le_div_of_nonneg_left hc.le ha hab
      have hmin : min (c / 8) (1 / 2) / b ≤ c / (8 * b) := by
        simpa only [div_div] using div_le_div_of_nonneg_right (min_le_left (c / 8) (1 / 2)) hb.le
      exact (hmin.trans (hden.trans hcosx)).trans
        (Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by linarith only [hx, Real.pi_pos]) hyx)
    · have hxa := geometry.angular_imaginary sign j j (atHeight sign z.re v) le_rfl hv
      have hyb := geometry.angular_imaginary sign j l (atHeight sign z.re v) hjl hv
      rw [atHeight_re, atHeight_im] at hxa hyb
      have hxlinear : v * a / 2 ≤ x := by
        have hpay := mul_le_mul_of_nonneg_right herror (mul_nonneg hvpos ha.le)
        cases sign <;> simp only [lateralSign, Bool.false_eq_true, ↓reduceIte,
          one_mul, neg_one_mul, abs_neg, abs_of_nonneg hvpos] at hxa <;>
          dsimp only [x, signedPhase, lateralSign, a] <;>
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
          have h := (abs_le.mp hxa).1 <;> have h' := (abs_le.mp hxa).2 <;>
          dsimp only [a] at hpay <;> nlinarith only [h, h', hpay]
      have hylinear : y ≤ 3 / 2 * (v * b) := by
        have hpay := mul_le_mul_of_nonneg_right herror (mul_nonneg hvpos hb.le)
        cases sign <;> simp only [lateralSign, Bool.false_eq_true, ↓reduceIte,
          one_mul, neg_one_mul, abs_neg, abs_of_nonneg hvpos] at hyb <;>
          dsimp only [y, signedPhase, lateralSign, b] <;>
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
          have h := (abs_le.mp hyb).1 <;> have h' := (abs_le.mp hyb).2 <;>
          dsimp only [b] at hpay <;> nlinarith only [h, h', hpay]
      have hratio := mul_le_mul_of_nonneg_left (le_of_not_ge hab) hvpos
      have hy1 : y ≤ 1 := by nlinarith only [hxlinear, hylinear, hx, hratio, Real.pi_lt_four]
      have hhalf : (1 : ℝ) / 2 ≤ Real.cos y := by
        nlinarith only [Real.one_sub_sq_div_two_le_cos (x := y), sq_nonneg y,
          mul_nonneg hy0 (sub_nonneg.mpr hy1)]
      exact (div_le_self hminpos.le hfloor).trans ((min_le_right _ _).trans hhalf)
  simpa only [b, y, cos_signedPhase_InnerSourceCosines, v, atHeight_signedHeight] using hresult

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

end Hilbert16.Separation
