import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.TerminalData
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The bounded rooms of a residual certificate -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem additiveB_norm_complexify {n : ℕ} (x : Space n) :
    ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

private theorem additiveB_complexify_sub {n : ℕ} (x y : Space n) :
    complexify (x - y) = complexify x - complexify y := by
  ext j
  simp [complexify]

private theorem additiveB_complexify_zero {n : ℕ} :
    complexify (0 : Space n) = 0 := by
  ext j
  simp [complexify]

private theorem additiveB_complex_norm_sub_real (x y : ℝ) :
    ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

@[fun_prop] private theorem additiveB_complexify_continuous (n : ℕ) :
    Continuous (@complexify n) := by
  exact continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)

private theorem additiveBComplexBounded_complexify_layout {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (y : Space a) :
    additiveBComplexBounded C (complexify y) =
      (((C.layout y).2.2.1 : ℂ), complexify (C.layout y).2.2.2.1,
        complexify (C.layout y).2.2.2.2.1, complexify (C.layout y).2.2.2.2.2.1,
        ((C.layout y).2.2.2.2.2.2.1 : ℂ),
        complexify (C.layout y).2.2.2.2.2.2.2) := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => (complexify y j).re) = y := by
    funext j
    simp [complexify]
  have him : (fun j : Fin a => (complexify y j).im) = 0 := by
    funext j
    simp [complexify]
  rw [hre, him]
  simp [C.layout.map_zero, additiveB_complexify_zero]

private theorem additiveB_withoutClocks_layout {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (x : Space a) :
    C.layout (PrimitiveCertificate.withoutClocks (.additiveB S C) x) =
      (0, 0, (C.layout x).2.2.1, (C.layout x).2.2.2.1,
        (C.layout x).2.2.2.2.1, (C.layout x).2.2.2.2.2.1,
        (C.layout x).2.2.2.2.2.2.1, (C.layout x).2.2.2.2.2.2.2) := by
  dsimp [PrimitiveCertificate.withoutClocks]
  exact C.layout.apply_symm_apply _

private theorem additiveBComplexBounded_add {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (w v : ComplexSpace a) :
    additiveBComplexBounded C (w + v) =
      additiveBComplexBounded C w + additiveBComplexBounded C v := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((w + v) j).re) =
      (fun j => (w j).re) + (fun j => (v j).re) := by
    ext j
    simp
  have him : (fun j : Fin a => ((w + v) j).im) =
      (fun j => (w j).im) + (fun j => (v j).im) := by
    ext j
    simp
  rw [hre, him, C.layout.map_add, C.layout.map_add]
  ext <;> simp [complexify] <;> ring

/- Proof sketch. `additiveBComplexBounded C` is the composition of the continuous ℝ-linear maps
`w ↦ (Re w, Im w)`, `C.layout`, the slot projections and `complexify`, hence continuous (indeed
ℂ-linear); `additiveBBoundedBox` is open (strict norm inequalities), so (1). For (2) and (3):
`C.layout (Re (complexify y)) = C.layout y` and `Im (complexify y) = 0`, so the complex bounded
point of `complexify y` is the complexification of the bounded slots of `C.layout y`
(`Complex.ofReal_re`, `Complex.ofReal_im`, `map_zero`); for `x ∈ K.domain` take
`y := withoutClocks x = C.layout.symm (0, 0, δ, χ, e, d, z, η)` (`C.admitted`: `|δ|`, `‖χ‖`, `‖e‖`,
`‖d‖ < amplitude`, `|z - center| < inputRadius`, `‖η - center‖ < parameterSlack`), for `y` in
the closure the non-strict bounds of `additiveBBoundedClosure`; then `amplitude ≤ c m < 3/2 c m`
(`m > 0`: `P.profileRadius`, `A.formal.fastRadius`, `T.geometry.tilt` positive) and likewise
for the state and parameter slots (`‖complexify v‖ = ‖v‖`). (4): continuity at zero gives a ball
whose bounded-point perturbations fit inside the quarter-radius gap; additivity translates the
same radius to every point. -/
/-- The bounded room of fraction `3/2` of a fitting residual certificate is open, contains the
complexified real points and closed bounded box, and has a ball margin in the room of
fraction `7/4`. Source: `06-additive.tex:129–163,1173–1208`. -/
theorem additiveBChargeRoom_facts {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c : ℝ} (hc : 0 < c)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    (hamp : C.amplitude ≤ c *
      min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius))
    (hin : C.inputRadius ≤ c * P.ordinaryRadius) (hpar : C.parameterSlack ≤ c * P.ordinaryRadius) :
    IsOpen (additiveBChargeRoom C (3 / 2 * (c * min (min (min P.profileRadius A.formal.fastRadius)
      T.geometry.tilt) (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (3 / 2 * (c * P.ordinaryRadius)) (3 / 2 * (c * P.ordinaryRadius))) ∧
      (∀ x ∈ K.domain, complexify ((PrimitiveCertificate.additiveB S C).withoutClocks x) ∈
        additiveBChargeRoom C (3 / 2 * (c * min (min (min P.profileRadius A.formal.fastRadius)
          T.geometry.tilt) (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (3 / 2 * (c * P.ordinaryRadius)) (3 / 2 * (c * P.ordinaryRadius))) ∧
      (∀ y ∈ additiveBBoundedClosure C, complexify y ∈
        additiveBChargeRoom C (3 / 2 * (c * min (min (min P.profileRadius A.formal.fastRadius)
          T.geometry.tilt) (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (3 / 2 * (c * P.ordinaryRadius)) (3 / 2 * (c * P.ordinaryRadius))) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ w ∈ additiveBChargeRoom C
        (3 / 2 * (c * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (3 / 2 * (c * P.ordinaryRadius)) (3 / 2 * (c * P.ordinaryRadius)),
        Metric.ball w ρ ⊆ additiveBChargeRoom C
          (7 / 4 * (c * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (7 / 4 * (c * P.ordinaryRadius)) (7 / 4 * (c * P.ordinaryRadius)) := by
  let m : ℝ := min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
    (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  let r : ℝ := 3 / 2 * (c * m)
  let o : ℝ := 3 / 2 * (c * P.ordinaryRadius)
  let R : ℝ := 7 / 4 * (c * m)
  let O : ℝ := 7 / 4 * (c * P.ordinaryRadius)
  have hm : 0 < m := lt_min (lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive)
    T.geometry.tilt_positive)
    (mul_pos (div_pos P.ordinaryRadius_positive T.stateRadius_positive)
      A.formal.fastRadius_positive)
  have ho : 0 < P.ordinaryRadius := P.ordinaryRadius_positive
  have hcm : 0 < c * m := mul_pos hc hm
  have hco : 0 < c * P.ordinaryRadius := mul_pos hc ho
  have hr : C.amplitude < r := by dsimp [r, m]; nlinarith [hamp, hcm]
  have hs : C.inputRadius < o := by dsimp [o]; nlinarith [hin, hco]
  have hp : C.parameterSlack < o := by dsimp [o]; nlinarith [hpar, hco]
  have hr' : C.amplitude < R := by dsimp [R, m]; nlinarith [hamp, hcm]
  have hs' : C.inputRadius < O := by dsimp [O]; nlinarith [hin, hco]
  have hp' : C.parameterSlack < O := by dsimp [O]; nlinarith [hpar, hco]
  have hboxOpen (r σ ρ : ℝ) : IsOpen (additiveBBoundedBox S r σ ρ) := by
    unfold additiveBBoundedBox
    have hcδ : Continuous (fun y : AdditiveBBoundedPoint S => y.1) := by fun_prop
    have hcχ : Continuous (fun y : AdditiveBBoundedPoint S => y.2.1) := by fun_prop
    have hce : Continuous (fun y : AdditiveBBoundedPoint S => y.2.2.1) := by fun_prop
    have hcd : Continuous (fun y : AdditiveBBoundedPoint S => y.2.2.2.1) := by fun_prop
    have hcz : Continuous (fun y : AdditiveBBoundedPoint S => y.2.2.2.2.1) := by fun_prop
    have hcη : Continuous (fun y : AdditiveBBoundedPoint S => y.2.2.2.2.2) := by fun_prop
    have h1 : IsOpen {y : AdditiveBBoundedPoint S | ‖y.1‖ < r} :=
      isOpen_lt (continuous_norm.comp hcδ) continuous_const
    have h2 : IsOpen {y : AdditiveBBoundedPoint S | ‖y.2.1‖ < r} :=
      isOpen_lt (continuous_norm.comp hcχ) continuous_const
    have h3 : IsOpen {y : AdditiveBBoundedPoint S | ‖y.2.2.1‖ < r} :=
      isOpen_lt (continuous_norm.comp hce) continuous_const
    have h4 : IsOpen {y : AdditiveBBoundedPoint S | ‖y.2.2.2.1‖ < r} :=
      isOpen_lt (continuous_norm.comp hcd) continuous_const
    have h5 : IsOpen {y : AdditiveBBoundedPoint S |
        ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ < σ} :=
      isOpen_lt (continuous_norm.comp (hcz.sub continuous_const)) continuous_const
    have h6 : IsOpen {y : AdditiveBBoundedPoint S |
        ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < ρ} :=
      isOpen_lt (continuous_norm.comp (hcη.sub continuous_const)) continuous_const
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  have hcontinuous : Continuous (additiveBComplexBounded C) := by
    unfold additiveBComplexBounded
    fun_prop
  have hFzero : additiveBComplexBounded C 0 = 0 := by
    unfold additiveBComplexBounded
    have hRe : (fun j : Fin a => ((0 : ComplexSpace a) j).re) = (0 : Space a) := by
      ext j
      simp
    have hIm : (fun j : Fin a => ((0 : ComplexSpace a) j).im) = (0 : Space a) := by
      ext j
      simp
    rw [hRe, hIm]
    ext <;> simp [C.layout.map_zero, additiveB_complexify_zero]
  have hopen : IsOpen (additiveBChargeRoom C r o o) := by
    exact (hboxOpen r o o).preimage hcontinuous
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [r, o, m] using hopen
  · intro x hx
    let y := (PrimitiveCertificate.additiveB S C).withoutClocks x
    have hadm := (C.admitted x).mp hx
    dsimp at hadm
    rcases hadm with ⟨_, _, hδ, hχ, he, hd, hz, hη⟩
    have hlayout : C.layout y =
        (0, 0, (C.layout x).2.2.1, (C.layout x).2.2.2.1,
          (C.layout x).2.2.2.2.1, (C.layout x).2.2.2.2.2.1,
          (C.layout x).2.2.2.2.2.2.1, (C.layout x).2.2.2.2.2.2.2) :=
      additiveB_withoutClocks_layout C x
    change additiveBComplexBounded C (complexify y) ∈ additiveBBoundedBox S r o o
    rw [additiveBComplexBounded_complexify_layout, hlayout]
    change ‖((C.layout x).2.2.1 : ℂ)‖ < r ∧
      ‖complexify (C.layout x).2.2.2.1‖ < r ∧
      ‖complexify (C.layout x).2.2.2.2.1‖ < r ∧
      ‖complexify (C.layout x).2.2.2.2.2.1‖ < r ∧
      ‖((C.layout x).2.2.2.2.2.2.1 : ℂ) - (S.stateCenter : ℂ)‖ < o ∧
      ‖complexify (C.layout x).2.2.2.2.2.2.2 - complexify S.parameterCenter‖ < o
    exact ⟨by simpa [Complex.norm_real, Real.norm_eq_abs] using lt_trans hδ hr,
      by simpa only [additiveB_norm_complexify] using lt_trans hχ hr,
      by simpa only [additiveB_norm_complexify] using lt_trans he hr,
      by simpa only [additiveB_norm_complexify] using lt_trans hd hr,
      by simpa only [additiveB_complex_norm_sub_real] using lt_trans hz hs,
      by
        rw [← additiveB_complexify_sub, additiveB_norm_complexify]
        exact lt_trans hη hp⟩
  · intro y hy
    change additiveBComplexBounded C (complexify y) ∈ additiveBBoundedBox S r o o
    rcases hy with ⟨_, _, hδ, hχ, he, hd, hz, hη⟩
    rw [additiveBComplexBounded_complexify_layout]
    change ‖((C.layout y).2.2.1 : ℂ)‖ < r ∧
      ‖complexify (C.layout y).2.2.2.1‖ < r ∧
      ‖complexify (C.layout y).2.2.2.2.1‖ < r ∧
      ‖complexify (C.layout y).2.2.2.2.2.1‖ < r ∧
      ‖((C.layout y).2.2.2.2.2.2.1 : ℂ) - (S.stateCenter : ℂ)‖ < o ∧
      ‖complexify (C.layout y).2.2.2.2.2.2.2 - complexify S.parameterCenter‖ < o
    exact ⟨by simpa [Complex.norm_real, Real.norm_eq_abs] using lt_of_le_of_lt hδ hr,
      by simpa only [additiveB_norm_complexify] using lt_of_le_of_lt hχ hr,
      by simpa only [additiveB_norm_complexify] using lt_of_le_of_lt he hr,
      by simpa only [additiveB_norm_complexify] using lt_of_le_of_lt hd hr,
      by simpa only [additiveB_complex_norm_sub_real] using lt_of_le_of_lt hz hs,
      by
        rw [← additiveB_complexify_sub, additiveB_norm_complexify]
        exact lt_of_le_of_lt hη hp⟩
  · let d : ℝ := min (c * m) (c * P.ordinaryRadius) / 4
    have hdpos : 0 < d := by
      dsimp [d]
      exact div_pos (lt_min hcm hco) (by norm_num)
    have hdleft : d ≤ (c * m) / 4 := by
      dsimp [d]
      exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hdright : d ≤ (c * P.ordinaryRadius) / 4 := by
      dsimp [d]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hdleftRaw : min (c * m) (c * P.ordinaryRadius) / 4 ≤ (c * m) / 4 := by
      exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hdrightRaw : min (c * m) (c * P.ordinaryRadius) / 4 ≤
        (c * P.ordinaryRadius) / 4 := by
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hcmRaw : 0 < c * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) := by
      simpa [m] using hcm
    have hgapProfile : r + d ≤ R := by
      dsimp [r, R, d, m]
      nlinarith [hdleftRaw, hcmRaw]
    have hgapOrdinary : o + d ≤ O := by
      dsimp [o, O, d]
      nlinarith [hdrightRaw, hco]
    let F := additiveBComplexBounded C
    have hpre : IsOpen (F ⁻¹' Metric.ball (0 : AdditiveBBoundedPoint S) d) := by
      exact Metric.isOpen_ball.preimage hcontinuous
    have hzero : (0 : ComplexSpace a) ∈ F ⁻¹' Metric.ball (0 : AdditiveBBoundedPoint S) d := by
      simp [F, hFzero, hdpos]
    obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.mp hpre 0 hzero
    refine ⟨ρ, hρ, ?_⟩
    intro w hw z hz
    have hwbox : F w ∈ additiveBBoundedBox S r o o := hw
    have hzdist : dist z w < ρ := by simpa [Metric.mem_ball] using hz
    let v : ComplexSpace a := z - w
    have hv : v ∈ Metric.ball (0 : ComplexSpace a) ρ := by
      simpa [v, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hzdist
    have hvF : F v ∈ Metric.ball (0 : AdditiveBBoundedPoint S) d := by
      apply hρball
      simpa [F, Metric.mem_ball, dist_eq_norm] using hv
    have hvnorm : ‖F v‖ < d := by
      simpa [Metric.mem_ball, dist_zero_right] using hvF
    have hadd : F (w + v) = F w + F v := additiveBComplexBounded_add C w v
    have hdecomp : w + v = z := by simp [v]
    change F z ∈ additiveBBoundedBox S R O O
    rw [← hdecomp, hadd]
    rcases hwbox with ⟨hwδ, hwχ, hwe, hwd, hwz, hwη⟩
    have hvδ : ‖(F v).1‖ < d := (norm_fst_le (F v)).trans_lt hvnorm
    have hvχ : ‖(F v).2.1‖ < d := by
      exact (norm_fst_le (F v).2).trans_lt ((norm_snd_le (F v)).trans_lt hvnorm)
    have hve : ‖(F v).2.2.1‖ < d := by
      exact (norm_fst_le (F v).2.2).trans_lt
        ((norm_snd_le (F v).2).trans_lt ((norm_snd_le (F v)).trans_lt hvnorm))
    have hvd : ‖(F v).2.2.2.1‖ < d := by
      exact (norm_fst_le (F v).2.2.2).trans_lt
        ((norm_snd_le (F v).2.2).trans_lt
          ((norm_snd_le (F v).2).trans_lt ((norm_snd_le (F v)).trans_lt hvnorm)))
    have hvz : ‖(F v).2.2.2.2.1‖ < d := by
      exact (norm_fst_le (F v).2.2.2.2).trans_lt
        ((norm_snd_le (F v).2.2.2).trans_lt
          ((norm_snd_le (F v).2.2).trans_lt
            ((norm_snd_le (F v).2).trans_lt ((norm_snd_le (F v)).trans_lt hvnorm))))
    have hvη : ‖(F v).2.2.2.2.2‖ < d := by
      exact (norm_snd_le (F v).2.2.2.2).trans_lt
        ((norm_snd_le (F v).2.2.2).trans_lt
          ((norm_snd_le (F v).2.2).trans_lt
            ((norm_snd_le (F v).2).trans_lt ((norm_snd_le (F v)).trans_lt hvnorm))))
    change ‖(F w + F v).1‖ < R ∧ ‖(F w + F v).2.1‖ < R ∧
      ‖(F w + F v).2.2.1‖ < R ∧ ‖(F w + F v).2.2.2.1‖ < R ∧
      ‖(F w + F v).2.2.2.2.1 - (S.stateCenter : ℂ)‖ < O ∧
      ‖(F w + F v).2.2.2.2.2 - complexify S.parameterCenter‖ < O
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hle := norm_add_le (F w).1 (F v).1
      calc
        ‖(F w).1 + (F v).1‖ ≤ ‖(F w).1‖ + ‖(F v).1‖ := hle
        _ < r + d := add_lt_add hwδ hvδ
        _ ≤ R := hgapProfile
    · have hle := norm_add_le (F w).2.1 (F v).2.1
      calc
        ‖(F w).2.1 + (F v).2.1‖ ≤ ‖(F w).2.1‖ + ‖(F v).2.1‖ := hle
        _ < r + d := add_lt_add hwχ hvχ
        _ ≤ R := hgapProfile
    · have hle := norm_add_le (F w).2.2.1 (F v).2.2.1
      calc
        ‖(F w).2.2.1 + (F v).2.2.1‖ ≤ ‖(F w).2.2.1‖ + ‖(F v).2.2.1‖ := hle
        _ < r + d := add_lt_add hwe hve
        _ ≤ R := hgapProfile
    · have hle := norm_add_le (F w).2.2.2.1 (F v).2.2.2.1
      calc
        ‖(F w).2.2.2.1 + (F v).2.2.2.1‖ ≤
            ‖(F w).2.2.2.1‖ + ‖(F v).2.2.2.1‖ := hle
        _ < r + d := add_lt_add hwd hvd
        _ ≤ R := hgapProfile
    · have hle : ‖((F w).2.2.2.2.1 - (S.stateCenter : ℂ)) + (F v).2.2.2.2.1‖ ≤
          ‖(F w).2.2.2.2.1 - (S.stateCenter : ℂ)‖ + ‖(F v).2.2.2.2.1‖ := norm_add_le _ _
      have hrewrite : (F w).2.2.2.2.1 + (F v).2.2.2.2.1 - (S.stateCenter : ℂ) =
          ((F w).2.2.2.2.1 - (S.stateCenter : ℂ)) + (F v).2.2.2.2.1 := by abel
      change ‖(F w).2.2.2.2.1 + (F v).2.2.2.2.1 - (S.stateCenter : ℂ)‖ < O
      rw [hrewrite]
      calc
        ‖((F w).2.2.2.2.1 - (S.stateCenter : ℂ)) + (F v).2.2.2.2.1‖ ≤
            ‖(F w).2.2.2.2.1 - (S.stateCenter : ℂ)‖ + ‖(F v).2.2.2.2.1‖ := hle
        _ < o + d := add_lt_add hwz hvz
        _ ≤ O := hgapOrdinary
    · have hle : ‖((F w).2.2.2.2.2 - complexify S.parameterCenter) +
          (F v).2.2.2.2.2‖ ≤
          ‖(F w).2.2.2.2.2 - complexify S.parameterCenter‖ + ‖(F v).2.2.2.2.2‖ :=
          norm_add_le _ _
      have hrewrite : (F w).2.2.2.2.2 + (F v).2.2.2.2.2 - complexify S.parameterCenter =
          ((F w).2.2.2.2.2 - complexify S.parameterCenter) + (F v).2.2.2.2.2 := by abel
      change ‖(F w).2.2.2.2.2 + (F v).2.2.2.2.2 - complexify S.parameterCenter‖ < O
      rw [hrewrite]
      calc
        ‖((F w).2.2.2.2.2 - complexify S.parameterCenter) + (F v).2.2.2.2.2‖ ≤
            ‖(F w).2.2.2.2.2 - complexify S.parameterCenter‖ + ‖(F v).2.2.2.2.2‖ := hle
        _ < o + d := add_lt_add hwη hvη
        _ ≤ O := hgapOrdinary

end Hilbert16.AdditiveB
