import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
/-!
# The path defect as a combination of the independent defects

For a lifted evaluation along a holomorphic input, the anti-Cauchy–Riemann defect along the path
parameter is the sum of the independent defects weighted by the conjugate derivatives of the input
coordinates: with `J` the real-smooth jet at the input, `dJ (v) = ∑_c ∂_c J v_c + ∂̄_c J v̄_c`, so
`dJ (i a) − i dJ (a) = −2 i ∑_c ∂̄_c J ā_c`.
Source: `04-calculus.tex:20–31,101–109`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Left composition with a continuous linear map preserves `C^n` on an open set, for each finite
order `n`. The induction covers all target spaces at once, since the derivative of the composite is
the composite of the derivative with the map `B ↦ A ∘ B` on linear maps. -/
private theorem contDiffOn_clm_comp_nat (n : ℕ) :
    ∀ {E M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup M]
      [NormedSpace ℝ M] [NormedAddCommGroup N] [NormedSpace ℝ N] {U : Set E} {φ : E → M}
      (A : M →L[ℝ] N), IsOpen U → ContDiffOn ℝ (n : WithTop ℕ∞) φ U →
        ContDiffOn ℝ (n : WithTop ℕ∞) (fun x => A (φ x)) U := by
  induction n with
  | zero =>
    intro E M N _ _ _ _ _ _ U φ A _ hφ
    rw [Nat.cast_zero] at hφ ⊢
    exact contDiffOn_zero.2 (A.continuous.comp_continuousOn (contDiffOn_zero.1 hφ))
  | succ n ih =>
    intro E M N _ _ _ _ _ _ U φ A hU hφ
    rw [Nat.cast_succ] at hφ ⊢
    obtain ⟨hdiff, -, hfφ⟩ := (contDiffOn_succ_iff_fderiv_of_isOpen hU).1 hφ
    refine contDiffOn_succ_of_fderivWithin ?_ (fun h => absurd h (by simp)) ?_
    · exact A.differentiable.differentiableOn.comp hdiff (Set.mapsTo_univ _ _)
    · have heq : ∀ x ∈ U, fderivWithin ℝ (fun y => A (φ y)) U x =
          ContinuousLinearMap.compL ℝ E M N A (fderiv ℝ φ x) := by
        intro x hx
        have hφx : DifferentiableAt ℝ φ x := hdiff.differentiableAt (hU.mem_nhds hx)
        rw [fderivWithin_of_isOpen hU hx]
        show fderiv ℝ (A ∘ φ) x = ContinuousLinearMap.compL ℝ E M N A (fderiv ℝ φ x)
        rw [fderiv_comp x A.differentiableAt hφx, ContinuousLinearMap.fderiv]
        rfl
      exact (ih (ContinuousLinearMap.compL ℝ E M N A) hU hfφ).congr (fun x hx => heq x hx)

/-- Left composition with a fixed continuous linear map preserves real-smooth functions on open
sets. -/
private theorem contDiffOn_clm_comp {E M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup N] [NormedSpace ℝ N]
    {U : Set E} {φ : E → M} (A : M →L[ℝ] N) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A (φ x)) U :=
  contDiffOn_infty.2 fun n => contDiffOn_clm_comp_nat n A hU (contDiffOn_infty.1 hφ n)

/-- Independent jets of a function that is real-smooth on an open set are real-smooth there. -/
private theorem independentJet_contDiffOn {n : ℕ} {U : Set (ComplexSpace n)} (hU : IsOpen U)
    {f : ComplexSpace n → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (word : List (ComplexDerivativeSlot n)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet word f) U := by
  induction word with
  | nil => exact hf
  | cons p rest ih =>
    obtain ⟨j, b⟩ := p
    have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (complexIndependentJet rest f)) U :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 ih).2
    show ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => fderiv ℝ (complexIndependentJet rest f) x (Pi.single j (if b then Complex.I else 1))) U
    exact contDiffOn_clm_comp
      (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (if b then Complex.I else 1) : ComplexSpace n)) hU hfd

/-- A real-linear functional on complex coordinates is the sum of its values on the real and
imaginary unit vectors of each coordinate, weighted by the real and imaginary parts of the input. -/
private theorem realLinear_apply_eq_sum {d : ℕ} (K : ComplexSpace d →L[ℝ] ℂ) (x : ComplexSpace d) :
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

/-- The coordinate identity behind the path defect: multiplying by `I` and conjugating
the coordinate `a` gives the combination with `P` and `Q` in the statement. -/
private theorem defect_coordinate (P Q a : ℂ) :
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

/-- The path defect of a lifted evaluation along a holomorphic input is the combination of its
independent defects with the conjugate derivatives of the input coordinates.

Proof sketch. By `V.locally_represented z hz` take an open `W ∋ z` and a representative `r` with
`V.jet w' ζ = complexIndependentJet w' (g.value r) (input ζ)` for `ζ ∈ W ∩ Dset` and every word `w'`; so
`V.jet w =ᶠ[𝓝 z] J ∘ input` with `J := complexIndependentJet w (g.value r)`, and `J` is real-differentiable at
`input z` (`g.smooth r` is `ContDiffOn ℝ ⊤` on the open `g.domain r`; the independent jets of such a
function are again `ContDiffOn ℝ ⊤` there, by induction on the word: `fderiv` of a smooth function applied to a
constant vector). Then `fderiv ℝ (V.jet w) z v = fderiv ℝ J (input z) (v • deriv input z)` (chain rule;
`fderiv ℝ input z v = v • deriv input z` for the holomorphic input, `HasDerivAt.hasFDerivAt.restrictScalars`).
Decompose `v • a = ∑_c Pi.single c ((v a_c).re • 1 + (v a_c).im • I)` and use `ℝ`-linearity:
`fderiv ℝ J x (Pi.single c 1) = V.jet ((c, false) :: w) z`, `… (Pi.single c I) = V.jet ((c, true) :: w) z`
(`complexIndependentJet` cons). With `v = I` and `v = 1` the difference is
`∑_c (V.jet ((c,true)::w) z − I · V.jet ((c,false)::w) z) · conj a_c` (`Complex.ext_iff`/`ring` on real and
imaginary parts), which is the claim (`liftedDefect`).
Source: `04-calculus.tex:20–31,101–109`. -/
theorem liftedDefect_path_eq_sum {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d} {Dset : Set ℂ}
    {input : ℂ → ComplexSpace d} (V : LiftedEvaluation g Dset input) (hD : IsOpen Dset) {z : ℂ}
    (hz : z ∈ Dset) (hinput : DifferentiableAt ℂ input z) (w : List (ComplexDerivativeSlot d)) :
    liftedDefect V w .path z =
      ∑ c : Fin d, liftedDefect V w (.independent c) z *
        starRingEnd ℂ (deriv (fun ζ => input ζ c) z) := by
  obtain ⟨W, r, hW, hzW, -, hrep⟩ := V.locally_represented z hz
  have hzWD : z ∈ W ∩ Dset := ⟨hzW, hz⟩
  have hin : input z ∈ g.domain r := (hrep z hzWD).1
  have hJd : DifferentiableAt ℝ (complexIndependentJet w (g.value r)) (input z) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen (g.domain_open r)).1
      (independentJet_contDiffOn (g.domain_open r) (g.smooth r) w)).1.differentiableAt
      ((g.domain_open r).mem_nhds hin)
  have hev : V.jet w =ᶠ[𝓝 z] (complexIndependentJet w (g.value r)) ∘ input := by
    filter_upwards [(hW.inter hD).mem_nhds hzWD] with ζ hζ
    exact (hrep ζ hζ).2 w
  have hinp : HasFDerivAt input
      (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (deriv input z)))
      z := by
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
    realLinear_apply_eq_sum (fderiv ℝ (complexIndependentJet w (g.value r)) (input z))
      (Complex.I • deriv input z),
    realLinear_apply_eq_sum (fderiv ℝ (complexIndependentJet w (g.value r)) (input z))
      (1 • deriv input z)]
  simp only [hP, hQ, hcoord, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact defect_coordinate _ _ _

end Hilbert16.AdditiveA
