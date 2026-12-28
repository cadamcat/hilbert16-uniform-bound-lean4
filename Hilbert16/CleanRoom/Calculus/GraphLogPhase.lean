import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphBackgroundPathDefect
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.Separation.RateDefects
/-! # The uniform horizontal phase at actual served good contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

private def phaseCoefficientMass {m k : ℕ} (F : FlagSignature m k) : ℝ :=
  ∑ r : Fin m, ∑ l : Fin m, |F.coefficient r l|

private theorem phaseCoefficientMass_nonneg {m k : ℕ} (F : FlagSignature m k) :
    0 ≤ phaseCoefficientMass F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem graphLog_pathDefect_bound {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (inside : z ∈ (G.room sign j).domain) {K x : ℝ} (Kpos : 0 ≤ K) (one : 1 ≤ x)
    (scales : ∀ l, j ≤ l → ‖(G.determination sign j).scale l z‖ ≤ Real.exp (2 * x))
    (backgrounds : ∀ r, ‖pathDefect (fun w => (G.determination sign j).background w r) z‖ ≤ K) :
    ‖pathDefect ((G.determination sign j).logarithm j) z‖ ≤
      Real.exp (((m : ℝ) * (K + phaseCoefficientMass F + 2)) * x) := by
  classical
  let M := phaseCoefficientMass F
  let V := Real.exp (2 * x)
  let Q := Real.exp ((K + M + 2) * x)
  have xpos : 0 ≤ x := zero_le_one.trans one
  have Mpos : 0 ≤ M := phaseCoefficientMass_nonneg F
  have Vone : 1 ≤ V := Real.one_le_exp (by positivity)
  have Qone : 1 ≤ Q := Real.one_le_exp (mul_nonneg (by positivity) xpos)
  have paid : (M + K) * V ≤ Q := by
    have factor : M + K ≤ Real.exp ((K + M) * x) := by
      refine (show M + K ≤ Real.exp (K + M) from by linarith [Real.add_one_le_exp (K + M)]).trans ?_
      exact Real.exp_le_exp.mpr (le_mul_of_one_le_right (add_nonneg Kpos Mpos) one)
    refine (mul_le_mul_of_nonneg_right factor (zero_le_one.trans Vone)).trans_eq ?_
    dsimp [V, Q]
    rw [← Real.exp_add]
    congr 1
    ring
  have inner : ∀ d (r : Fin m), m - r.val ≤ d → j ≤ r →
      ‖pathDefect ((G.determination sign j).logarithm r) z‖ ≤ Q ^ d := by
    intro d
    induction d with
    | zero =>
      intro r depth
      exact (by have := r.isLt; omega : False).elim
    | succ d ih =>
      intro r depth kept
      by_cases free : r ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := free
        rw [band_free_logarithm_defect G inside l, norm_zero]
        exact pow_nonneg (zero_le_one.trans Qone) _
      rw [band_dependent_logarithm_defect G inside free]
      have mass : (∑ l, |F.coefficient r l|) ≤ M :=
        Finset.single_le_sum (f := fun a : Fin m => ∑ l, |F.coefficient a l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
      have qpow : 1 ≤ Q ^ d := one_le_pow₀ Qone
      have each (l : Fin m) :
          ‖(F.coefficient r l : ℂ) * (G.determination sign j).scale l z *
            pathDefect ((G.determination sign j).logarithm l) z‖ ≤ |F.coefficient r l| * V * Q ^ d := by
        by_cases nonzero : F.coefficient r l = 0
        · simp [nonzero]
        have later : r < l := lt_of_not_ge (fun early => nonzero (F.triangular r l early))
        have shallower : m - l.val ≤ d := by have := Fin.lt_def.mp later; omega
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (scales l (kept.trans later.le)) (abs_nonneg _))
          (ih l shallower (kept.trans later.le)) (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (zero_le_one.trans Vone))
      calc
        _ ≤ (∑ l, ‖(F.coefficient r l : ℂ) * (G.determination sign j).scale l z *
              pathDefect ((G.determination sign j).logarithm l) z‖) + K :=
          (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (backgrounds r))
        _ ≤ (∑ l, |F.coefficient r l| * V * Q ^ d) + K :=
          add_le_add (Finset.sum_le_sum fun l _ => each l) le_rfl
        _ ≤ M * V * Q ^ d + K := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right mass (zero_le_one.trans Vone)) (zero_le_one.trans qpow)) le_rfl
        _ ≤ (M + K) * V * Q ^ d := by
          have enlarge := (le_mul_of_one_le_right Kpos Vone).trans
            (le_mul_of_one_le_right (mul_nonneg Kpos (zero_le_one.trans Vone)) qpow)
          nlinarith only [enlarge]
        _ ≤ Q ^ (d + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right paid (zero_le_one.trans qpow)
  have bound := inner m j (Nat.sub_le _ _) le_rfl
  refine bound.trans_eq ?_
  rw [show Q ^ m = Real.exp ((m : ℝ) * ((K + M + 2) * x)) from
    (Real.exp_nat_mul ((K + M + 2) * x) m).symm]
  rw [mul_assoc]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The selected differentiated background sources and vertical speed
control the own horizontal phase uniformly at ready points below the side.
Only the numerical rate and gap bounds are used at these points.
Source: 02-flags.tex:352–364,389–407,581–597; 04-calculus.tex:101–127. -/
theorem graph_horizontal_phase_on_served_bands (B : DifferentiatedPacketBounds A E)
    (empty : [] ∈ R.derivatives) :
    ∃ d : ℝ, 0 < d ∧ ∀ i sign (j : Fin m) z,
      z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow B.threshold z.re →
      (A.test i).geometry.error.value z.re ≤ 1 →
      (∀ l, j ≤ l → (A.test i).path.referenceLog l z.re ≤ (A.test i).path.referenceLog j z.re) →
      |fderiv ℝ (fun w => (((A.test i).geometry.determination sign j).logarithm j w).im) z 1| ≤
        Real.exp (d * (A.test i).path.referenceLog j z.re) := by
  let K := (B.sourceCount : ℝ) * B.constant
  let dD := (m : ℝ) * (K + phaseCoefficientMass F + 2)
  let dV := A.commonBound * (2 : ℝ) ^ A.polylogBound + (A.polylogBound : ℝ) + 1
  have Kpos : 0 ≤ K := mul_nonneg (by positivity) B.constant_positive.le
  have dDpos : 0 ≤ dD := mul_nonneg (by positivity)
    (by have := phaseCoefficientMass_nonneg F; positivity)
  have dVpos : 0 ≤ dV := by dsimp [dV]; positivity [A.commonBound_positive]
  refine ⟨max dD dV + 1, by linarith [le_max_left dD dV], ?_⟩
  intro i sign j z inside ready error ordered
  let T := A.test i
  let x := T.path.referenceLog j z.re
  let f := (T.geometry.determination sign j).logarithm j
  have one : 1 < x := T.geometry.reference_positive sign j j z.re inside.1.1
  have xpos : 0 ≤ x := zero_le_one.trans one.le
  have scales (l : Fin m) (kept : j ≤ l) : ‖(T.geometry.determination sign j).scale l z‖ ≤ Real.exp (2 * x) := by
    rw [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have real := (abs_le.mp (T.geometry.angular_real sign j l z kept inside.1)).2
    linarith [ordered l kept]
  have defect := graphLog_pathDefect_bound T.geometry inside.1 Kpos one.le scales
    (fun r => graphBackground_pathDefect_le B empty i sign j r inside ready)
  have hdiff : DifferentiableAt ℝ f z := band_logarithm_differentiableAt T.geometry inside.1 j
  have imag : fderiv ℝ (fun w => (f w).im) z 1 = (fderiv ℝ f z 1).im :=
    congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.imCLM.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
  have real : fderiv ℝ (fun w => (f w).re) z Complex.I = (fderiv ℝ f z Complex.I).re :=
    congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.reCLM.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
  have relation : (fderiv ℝ f z 1).im = (pathDefect f z).re - (fderiv ℝ f z Complex.I).re := by
    simp [pathDefect, Complex.sub_re, Complex.mul_re]
  have vert := T.geometry.vertical_real_speed sign j j z le_rfl inside.1
  rw [real] at vert
  have rate : T.path.rate j z.re ≤ Real.exp (dV * x) := by
    have p : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg one.le]
    have base := (T.geometry.real_rate_bounds sign j j z.re inside.1.1).2
    have increase := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [Real.log_nonneg one.le] : 1 ≤ 1 + Real.log x) (A.polylog_bound i))
      (mul_nonneg T.geometry.constant_positive.le xpos)
    have cap := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (A.geometry_bound i) xpos) (pow_nonneg p A.polylogBound)
    exact base.trans (increase.trans (cap.trans
      (Hilbert16.PackageProofs.PathEstimates.polylog_rate_le_exponential A.commonBound_positive one)))
  have vertExp : |(fderiv ℝ f z Complex.I).re| ≤ Real.exp (dV * x) :=
    vert.trans ((mul_le_mul_of_nonneg_right error (T.geometry.rates_positive sign j z.re inside.1.1).le).trans
      (by simpa only [one_mul] using rate))
  have scale : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have large (c : ℝ) (hc : c ≤ max dD dV) :
      Real.exp (c * x) ≤ Real.exp (max dD dV * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc xpos)
  rw [imag, relation]
  calc
    _ ≤ |(pathDefect f z).re| + |(fderiv ℝ f z Complex.I).re| := abs_sub _ _
    _ ≤ Real.exp (dD * x) + Real.exp (dV * x) :=
      add_le_add ((Complex.abs_re_le_norm _).trans defect) vertExp
    _ ≤ 2 * Real.exp (max dD dV * x) := by
      linarith [large dD (le_max_left dD dV), large dV (le_max_right dD dV)]
    _ ≤ Real.exp x * Real.exp (max dD dV * x) :=
      mul_le_mul_of_nonneg_right scale (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

#print axioms graph_horizontal_phase_on_served_bands

end Hilbert16.CleanRoom
