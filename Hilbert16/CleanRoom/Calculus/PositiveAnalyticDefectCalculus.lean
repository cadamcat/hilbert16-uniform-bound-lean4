import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticGrowth
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # The anti-Cauchy–Riemann operator in the independent coordinates

On a smooth function the independent defect commutes with the independent jets, by the symmetry
of second real derivatives. It is a derivation, it is additive, and on a holomorphic function of
a smooth tuple it is the sum of the complex partial derivatives times the defects of the
coordinates. Along a holomorphic input, the defect in the path parameter is the sum of the
independent defects weighted by the conjugate derivatives of the input coordinates.
Source: `04-calculus.tex:20–31,101–127,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped Topology BigOperators

section Calculus

variable {d : ℕ}

/-- Symmetry of the second real derivative of a function smooth at a point. -/
theorem secondFDeriv_symm_at {F : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F x) (a b : ComplexSpace d) :
    fderiv ℝ (fun y => fderiv ℝ F y a) x b = fderiv ℝ (fun y => fderiv ℝ F y b) x a := by
  have hsymm : IsSymmSndFDerivAt ℝ F x := hF.isSymmSndFDerivAt (by simp)
  have hD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    ((hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ c : ComplexSpace d, fderiv ℝ (fun y => fderiv ℝ F y c) x =
      (fderiv ℝ (fderiv ℝ F) x).flip c := by
    intro c
    have h := hD.clm_apply (hasFDerivAt_const c x)
    rw [h.fderiv]
    simp
  rw [key a, key b, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact hsymm b a

theorem inputDefect_eq (j : Fin d) (g : ComplexSpace d → ℂ) (y : ComplexSpace d) :
    inputDefect j g y =
      fderiv ℝ g y (Pi.single j Complex.I) - Complex.I * fderiv ℝ g y (Pi.single j 1) := by
  simp [inputDefect, complexIndependentJet]

/-- **The independent defect commutes with the independent jets of a smooth function.** -/
theorem inputDefect_jet_comm {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (j : Fin d)
    (word : List (ComplexDerivativeSlot d)) :
    ∀ x ∈ U, inputDefect j (complexIndependentJet word f) x =
      complexIndependentJet word (inputDefect j f) x := by
  induction word with
  | nil => intro x _; rfl
  | cons s rest ih =>
    intro x hx
    obtain ⟨k, imag⟩ := s
    set J := complexIndependentJet rest f with hJ
    have hJs : ContDiffOn ℝ (⊤ : ℕ∞) J U := independentJet_smooth hU hf rest
    have hJa : ContDiffAt ℝ (⊤ : ℕ∞) J x := hJs.contDiffAt (hU.mem_nhds hx)
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ J) x :=
      hJa.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hdiffT : DifferentiableAt ℝ (fun y => fderiv ℝ J y (Pi.single j Complex.I)) x :=
      (hfd.clm_apply contDiffAt_const).differentiableAt (by simp)
    have hdiffF : DifferentiableAt ℝ (fun y => fderiv ℝ J y (Pi.single j 1)) x :=
      (hfd.clm_apply contDiffAt_const).differentiableAt (by simp)
    have hLHS_fun : complexIndependentJet ((k, imag) :: rest) f = fun y =>
        fderiv ℝ J y (Pi.single k (if imag then Complex.I else 1)) := rfl
    have hlin : ∀ v : ComplexSpace d,
        fderiv ℝ (fun y => fderiv ℝ J y (Pi.single j Complex.I) -
          Complex.I * fderiv ℝ J y (Pi.single j 1)) x v =
          fderiv ℝ (fun y => fderiv ℝ J y (Pi.single j Complex.I)) x v -
            Complex.I * fderiv ℝ (fun y => fderiv ℝ J y (Pi.single j 1)) x v := by
      intro v
      have hh : HasFDerivAt (fun y => fderiv ℝ J y (Pi.single j Complex.I) -
          Complex.I * fderiv ℝ J y (Pi.single j 1))
          (fderiv ℝ (fun y => fderiv ℝ J y (Pi.single j Complex.I)) x -
            Complex.I • fderiv ℝ (fun y => fderiv ℝ J y (Pi.single j 1)) x) x :=
        hdiffT.hasFDerivAt.sub (hdiffF.hasFDerivAt.const_mul Complex.I)
      rw [hh.fderiv]
      simp
    have hIH' : (fun y => fderiv ℝ J y (Pi.single j Complex.I) -
        Complex.I * fderiv ℝ J y (Pi.single j 1)) =ᶠ[nhds x]
        complexIndependentJet rest (inputDefect j f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (inputDefect_eq j J y).symm.trans (ih y hy)
    rw [inputDefect_eq, hLHS_fun,
      secondFDeriv_symm_at hJa (Pi.single k (if imag then Complex.I else 1))
        (Pi.single j Complex.I),
      secondFDeriv_symm_at hJa (Pi.single k (if imag then Complex.I else 1)) (Pi.single j 1),
      ← hlin, hIH'.fderiv_eq]
    rfl

theorem inputDefect_smooth {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (j : Fin d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (inputDefect j f) U :=
  (independentJet_smooth hU hf [(j, true)]).sub
    (contDiffOn_const.mul (independentJet_smooth hU hf [(j, false)]))

/-- The independent defect is a derivation. -/
theorem inputDefect_mul (j : Fin d) {f g : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    inputDefect j (fun y => f y * g y) x = inputDefect j f x * g x + f x * inputDefect j g x := by
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [inputDefect_eq, inputDefect_eq, inputDefect_eq, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem inputDefect_const_mul (j : Fin d) (c : ℂ) {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (hf : DifferentiableAt ℝ f x) :
    inputDefect j (fun y => c * f y) x = c * inputDefect j f x := by
  have h : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f x) x := hf.hasFDerivAt.const_mul c
  rw [inputDefect_eq, inputDefect_eq, h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The independent defect is additive over finite sums. -/
theorem inputDefect_sum (j : Fin d) {ι : Type} (I : Finset ι) (f : ι → ComplexSpace d → ℂ)
    {x : ComplexSpace d} (hf : ∀ a ∈ I, DifferentiableAt ℝ (f a) x) :
    inputDefect j (fun y => ∑ a ∈ I, f a y) x = ∑ a ∈ I, inputDefect j (f a) x := by
  have h : HasFDerivAt (fun y => ∑ a ∈ I, f a y) (∑ a ∈ I, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt
  rw [inputDefect_eq, h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, inputDefect_eq]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- The independent defect of a finite product. -/
theorem inputDefect_prod (j : Fin d) {ι : Type} [DecidableEq ι] (I : Finset ι)
    (f : ι → ComplexSpace d → ℂ) {x : ComplexSpace d}
    (hf : ∀ a ∈ I, DifferentiableAt ℝ (f a) x) :
    inputDefect j (fun y => ∏ a ∈ I, f a y) x =
      ∑ a ∈ I, (∏ b ∈ I.erase a, f b x) * inputDefect j (f a) x := by
  have h : HasFDerivAt (fun y => ∏ a ∈ I, f a y)
      (∑ a ∈ I, (∏ b ∈ I.erase a, f b x) • fderiv ℝ (f a) x) x :=
    HasFDerivAt.finsetProd fun a ha => (hf a ha).hasFDerivAt
  rw [inputDefect_eq, h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    inputDefect_eq]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem complexLinear_apply_eq_sum {s : ℕ} (L : ComplexSpace s →L[ℂ] ℂ) (u : ComplexSpace s) :
    L u = ∑ i, u i * L (Pi.single i 1) := by
  have hu : u = ∑ i, u i • (Pi.single i 1 : ComplexSpace s) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

/-- **The chain rule for a holomorphic function of a smooth tuple.** -/
theorem inputDefect_comp {s : ℕ} (j : Fin d) {h : ComplexSpace s → ℂ}
    {y : ComplexSpace d → ComplexSpace s} {x : ComplexSpace d}
    (hh : DifferentiableAt ℂ h (y x)) (hy : DifferentiableAt ℝ y x) :
    inputDefect j (fun x => h (y x)) x =
      ∑ i, analyticCoordinateJet [i] h (y x) * inputDefect j (fun x => y x i) x := by
  have hcomp : HasFDerivAt (fun x => h (y x))
      (((fderiv ℂ h (y x)).restrictScalars ℝ).comp (fderiv ℝ y x)) x :=
    (hh.hasFDerivAt.restrictScalars ℝ).comp x hy.hasFDerivAt
  have hcoord : ∀ i (v : ComplexSpace d), fderiv ℝ (fun x => y x i) x v = fderiv ℝ y x v i := by
    intro i v
    rw [(hasFDerivAt_pi'.mp hy.hasFDerivAt i).fderiv]
    rfl
  have happ : ∀ v : ComplexSpace d, fderiv ℝ (fun x => h (y x)) x v =
      ∑ i, fderiv ℝ y x v i * analyticCoordinateJet [i] h (y x) := by
    intro v
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', complexLinear_apply_eq_sum]
    rfl
  rw [inputDefect_eq, happ, happ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inputDefect_eq, hcoord, hcoord]
  ring

end Calculus

section Lifted

variable {Tag : Type} {d : ℕ}

theorem realLinear_apply_eq_sum' (K : ComplexSpace d →L[ℝ] ℂ) (x : ComplexSpace d) :
    K x = ∑ c : Fin d, ((((x c).re : ℝ) : ℂ) * K (Pi.single c 1) +
      (((x c).im : ℝ) : ℂ) * K (Pi.single c Complex.I)) := by
  have hx : x = ∑ c : Fin d, Pi.single c (x c) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsplit : (Pi.single c (x c) : ComplexSpace d) =
      (x c).re • (Pi.single c 1 : ComplexSpace d) +
        (x c).im • (Pi.single c Complex.I : ComplexSpace d) := by
    funext i
    by_cases h : i = c
    · subst h
      simp [Complex.real_smul]
    · simp [h]
  rw [hsplit, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem defect_coordinate' (P Q a : ℂ) :
    ((Complex.I * a).re : ℂ) * P + ((Complex.I * a).im : ℂ) * Q -
        Complex.I * ((a.re : ℂ) * P + (a.im : ℂ) * Q) =
      (Q - Complex.I * P) * starRingEnd ℂ a := by
  have hconj : starRingEnd ℂ a = (a.re : ℂ) - (a.im : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp)
  have hre : (Complex.I * a).re = -a.im := by simp
  have him : (Complex.I * a).im = a.re := by simp
  rw [hconj, hre, him]
  push_cast
  linear_combination (-(P * (a.im : ℂ))) * Complex.I_sq

/-- **The path defect of a lifted evaluation along a holomorphic input** is the sum of its
independent defects weighted by the conjugate derivatives of the input coordinates. -/
theorem liftedDefect_path_eq {g : LiftedFunction Tag d} {Dset : Set ℂ}
    {input : ℂ → ComplexSpace d} (V : LiftedEvaluation g Dset input) (hD : IsOpen Dset) {z : ℂ}
    (hz : z ∈ Dset) (hinput : DifferentiableAt ℂ input z) (w : List (ComplexDerivativeSlot d)) :
    liftedDefect V w .path z =
      ∑ c : Fin d, liftedDefect V w (.independent c) z *
        starRingEnd ℂ (deriv (fun ζ => input ζ c) z) := by
  obtain ⟨W, r, hW, hzW, -, hrep⟩ := V.locally_represented z hz
  have hzWD : z ∈ W ∩ Dset := ⟨hzW, hz⟩
  have hin : input z ∈ g.domain r := (hrep z hzWD).1
  have hJd : DifferentiableAt ℝ (complexIndependentJet w (g.value r)) (input z) :=
    ((independentJet_smooth (g.domain_open r) (g.smooth r) w).differentiableOn (by simp))
      |>.differentiableAt ((g.domain_open r).mem_nhds hin)
  have hev : V.jet w =ᶠ[𝓝 z] (complexIndependentJet w (g.value r)) ∘ input := by
    filter_upwards [(hW.inter hD).mem_nhds hzWD] with ζ hζ
    exact (hrep ζ hζ).2 w
  have hinp : HasFDerivAt input
      (ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv input z))) z := by
    have h := hinput.hasDerivAt.hasFDerivAt
    unfold HasFDerivAt at h ⊢
    rw [hasFDerivAtFilter_iff_isLittleO] at h
    rw [hasFDerivAtFilter_iff_isLittleO]
    exact h
  have hcomp := HasFDerivAt.comp (x := z) hJd.hasFDerivAt hinp
  have hfd : ∀ v : ℂ, fderiv ℝ (V.jet w) z v =
      fderiv ℝ (complexIndependentJet w (g.value r)) (input z) (v • deriv input z) := by
    intro v
    rw [hev.fderiv_eq (𝕜 := ℝ), hcomp.fderiv (𝕜 := ℝ)]
    rfl
  have hP : ∀ c : Fin d,
      fderiv ℝ (complexIndependentJet w (g.value r)) (input z) (Pi.single c 1) =
        V.jet ((c, false) :: w) z := by
    intro c
    rw [(hrep z hzWD).2 ((c, false) :: w)]
    rfl
  have hQ : ∀ c : Fin d,
      fderiv ℝ (complexIndependentJet w (g.value r)) (input z) (Pi.single c Complex.I) =
        V.jet ((c, true) :: w) z := by
    intro c
    rw [(hrep z hzWD).2 ((c, true) :: w)]
    rfl
  have hcoord : ∀ c : Fin d, deriv (fun ζ => input ζ c) z = deriv input z c := fun c =>
    ((hasDerivAt_pi.1 hinput.hasDerivAt) c).deriv
  simp only [liftedDefect]
  rw [hfd Complex.I, hfd 1,
    realLinear_apply_eq_sum' (fderiv ℝ (complexIndependentJet w (g.value r)) (input z))
      (Complex.I • deriv input z),
    realLinear_apply_eq_sum' (fderiv ℝ (complexIndependentJet w (g.value r)) (input z))
      (1 • deriv input z)]
  simp only [hP, hQ, hcoord, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact defect_coordinate' _ _ _

/-- The independent defect of a lifted evaluation at a point is the jet of the defect of any
representative at the evaluation's determination. -/
theorem liftedDefect_independent_eq {g : LiftedFunction Tag d} {Dset : Set ℂ}
    {input : ℂ → ComplexSpace d} (V : LiftedEvaluation g Dset input) {z : ℂ} (hz : z ∈ Dset)
    (r : RepresentativeAt g V.lift (input z)) (w : List (ComplexDerivativeSlot d)) (c : Fin d) :
    liftedDefect V w (.independent c) z =
      complexIndependentJet w (inputDefect c (g.value r.representative)) (input z) := by
  simp only [liftedDefect]
  rw [evaluation_jet_at_representative V hz r, evaluation_jet_at_representative V hz r,
    ← inputDefect_jet_comm (g.domain_open _) (g.smooth _) c w (input z) r.contains]
  rfl

end Lifted

#print axioms inputDefect_jet_comm
#print axioms inputDefect_comp
#print axioms inputDefect_prod
#print axioms liftedDefect_path_eq
#print axioms liftedDefect_independent_eq

end Hilbert16.CleanRoom.PositiveAnalytic
