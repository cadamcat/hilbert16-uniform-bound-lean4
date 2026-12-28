import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeSine
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.Separation.GoodPhase
/-! # Quantitative vertical decrease of the owning scale -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The derivative of a real band scale in signed height coordinates. -/
def verticalScaleDerivative (G : AngularGeometry P) (sign : Bool) (j l : Fin m) (z : ℂ) : ℝ :=
  (Complex.exp ((G.determination sign j).logarithm l z) *
    fderiv ℝ ((G.determination sign j).logarithm l) z
      ((lateralSign sign : ℂ) * Complex.I)).re

theorem scale_re_hasDerivAt (G : AngularGeometry P) {sign : Bool} {j l : Fin m}
    {u t : ℝ} (ht : atHeight sign u t ∈ (G.room sign j).domain) :
    HasDerivAt (fun s : ℝ => ((G.determination sign j).scale l (atHeight sign u s)).re)
      (verticalScaleDerivative G sign j l (atHeight sign u t)) t := by
  have hlog := ((G.determination sign j).logarithm_smooth l).contDiffAt
    ((G.determination sign j).domain_open.mem_nhds (G.domain_inside sign j ht))
  have hd : DifferentiableAt ℝ ((G.determination sign j).logarithm l) (atHeight sign u t) :=
    hlog.differentiableAt (by simp)
  have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
  have hatt : HasDerivAt (fun s : ℝ => atHeight sign u s)
      ((lateralSign sign : ℂ) * Complex.I) t := by
    simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
      (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (u : ℂ)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hatt
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp.cexp
  simpa [BandDetermination.scale, verticalScaleDerivative, Function.comp_def] using hre

theorem fderiv_re_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (v : ℂ) : fderiv ℝ (fun w => (f w).re) z v = (fderiv ℝ f z v).re := by
  have h : HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (fderiv ℝ f z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  simp

theorem fderiv_im_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (v : ℂ) : fderiv ℝ (fun w => (f w).im) z v = (fderiv ℝ f z v).im := by
  have h : HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (fderiv ℝ f z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  simp

/-- The signed phase removes the orientation sign from the angular speed. -/
theorem verticalScaleDerivative_eq (G : AngularGeometry P) {sign : Bool} {j l : Fin m}
    {u t : ℝ} (ht : atHeight sign u t ∈ (G.room sign j).domain) :
    verticalScaleDerivative G sign j l (atHeight sign u t) =
      Real.exp (((G.determination sign j).logarithm l (atHeight sign u t)).re) *
        (Real.cos (signedPhase G sign j l u t) * (lateralSign sign *
          fderiv ℝ (fun w => ((G.determination sign j).logarithm l w).re)
            (atHeight sign u t) Complex.I) -
        Real.sin (signedPhase G sign j l u t) *
          fderiv ℝ (fun w => ((G.determination sign j).logarithm l w).im)
            (atHeight sign u t) Complex.I) := by
  have hd : DifferentiableAt ℝ ((G.determination sign j).logarithm l) (atHeight sign u t) :=
    (((G.determination sign j).logarithm_smooth l).contDiffAt
      ((G.determination sign j).domain_open.mem_nhds (G.domain_inside sign j ht))).differentiableAt
      (by simp)
  rw [fderiv_re_apply hd, fderiv_im_apply hd]
  have hw : fderiv ℝ ((G.determination sign j).logarithm l) (atHeight sign u t)
      ((lateralSign sign : ℂ) * Complex.I) =
      lateralSign sign • fderiv ℝ ((G.determination sign j).logarithm l)
        (atHeight sign u t) Complex.I := by
    rw [← Complex.real_smul, ContinuousLinearMap.map_smul]
  unfold verticalScaleDerivative
  rw [hw]
  cases sign <;>
    simp [signedPhase, lateralSign, Complex.mul_re, Complex.exp_re, Complex.exp_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

private theorem vertical_factor_le {e Λ φ a b : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 10)
    (hΛ : 0 ≤ Λ) (ha : |a| ≤ e * Λ) (hb : |b - Λ| ≤ e * Λ)
    (hsin : 1 / 2 ≤ Real.sin φ) :
    Real.cos φ * a - Real.sin φ * b ≤ -(7 / 20) * Λ := by
  have hcos : Real.cos φ * a ≤ e * Λ := by
    calc
      Real.cos φ * a ≤ |Real.cos φ * a| := le_abs_self _
      _ = |Real.cos φ| * |a| := abs_mul _ _
      _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one φ) (abs_nonneg a)
      _ ≤ e * Λ := by simpa using ha
  have hb' : (1 - e) * Λ ≤ b := by linarith [(abs_le.mp hb).1]
  have hb0 : 0 ≤ b := (mul_nonneg (by linarith) hΛ).trans hb'
  have hsinb : (1 / 2) * ((1 - e) * Λ) ≤ Real.sin φ * b :=
    (mul_le_mul_of_nonneg_left hb' (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hsin hb0)
  have heΛ := mul_le_mul_of_nonneg_right he hΛ
  nlinarith

/-- A sine margin and small logarithmic error give a decrease at a fixed fraction of the
reference scale times its angular speed. -/
theorem owning_verticalScaleDerivative_le (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u t : ℝ} (ht : atHeight sign u t ∈ (G.room sign j).domain)
    (he : G.error.value u ≤ 1 / 10)
    (hsin : 1 / 2 ≤ Real.sin (signedPhase G sign j j u t)) :
    verticalScaleDerivative G sign j j (atHeight sign u t) ≤
      -(1 / 4) * Real.exp (P.referenceLog j u) * P.rate j u := by
  have hu : (G.room sign j).start < u := by simpa only [atHeight_re] using ht.1
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hu
  have he0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have ha := G.vertical_real_speed sign j j (atHeight sign u t) (le_refl j) ht
  have hb := G.angular_speed sign j j (atHeight sign u t) (le_refl j) ht
  have hlog := G.angular_real sign j j (atHeight sign u t) (le_refl j) ht
  rw [atHeight_re] at ha hb hlog
  have ha' : |lateralSign sign *
      fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).re)
        (atHeight sign u t) Complex.I| ≤ G.error.value u * P.rate j u := by
    cases sign <;> simpa [lateralSign] using ha
  have hfactor := vertical_factor_le he0 he hΛ.le ha' hb hsin
  have hexp : (9 / 10) * Real.exp (P.referenceLog j u) ≤
      Real.exp (((G.determination sign j).logarithm j (atHeight sign u t)).re) := by
    have hlow : P.referenceLog j u - G.error.value u ≤
        ((G.determination sign j).logarithm j (atHeight sign u t)).re := by
      linarith [(abs_le.mp hlog).1]
    have hE : 9 / 10 ≤ Real.exp (-G.error.value u) := by
      linarith [Real.add_one_le_exp (-G.error.value u)]
    calc
      (9 / 10) * Real.exp (P.referenceLog j u) ≤
          Real.exp (-G.error.value u) * Real.exp (P.referenceLog j u) :=
        mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
      _ = Real.exp (P.referenceLog j u - G.error.value u) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hlow
  rw [verticalScaleDerivative_eq G ht]
  have hstep := mul_le_mul_of_nonneg_left hfactor
    (Real.exp_pos (((G.determination sign j).logarithm j (atHeight sign u t)).re)).le
  have hscale := mul_le_mul_of_nonneg_right hexp hΛ.le
  have hpos : 0 ≤ Real.exp (P.referenceLog j u) * P.rate j u := by positivity
  nlinarith

end Hilbert16.MixedLayers.ChargeLeadTransition
