import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Hilbert16.Blueprint.PacketBounds
/-!
# Path defects of a controlled family with room growth

`logPlusNorm` takes a scalar. The ordinary value takes values in `ComplexSpace n`,
so the bound is the logarithm of the maximum of 1 and the norm of its derivative.

The path anti-Cauchy–Riemann operator of a scalar composed with a holomorphic
input is the sum of the independent defects against the conjugates of the input
derivatives. A logarithmic bound on the ordinary derivative, together with the
same shape of bound on the free coordinates and a gap against the leading scale,
is absorbed by a slightly slower exponential.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set ContinuousLinearMap
open scoped Topology

/-- The room-growth bound of a controlled family with a given constant `K₀`, on the room points of
each member's forward range (`ControlledPacketTests.ordinary_room_growth` gives some `K₀`). -/
def OrdinaryRoomGrowthWith {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (K₀ : ℝ) : Prop :=
  ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
    z ∈ ((A.test i).geometry.room sign j).domain →
    (A.test i).workingAnchor - R.backstep ≤ z.re →
    A.threshold.Ready (A.test i).path z.re →
    Real.log (max 1 ‖deriv ((A.test i).ordinary.value) z‖) ≤
      K₀ *
        ((((A.test i).geometry.determination sign j).scale j z).re +
          (A.test i).path.enteringExceptional j)

/-- Every controlled family has its room-growth bound with some constant. -/
theorem ControlledPacketTests.exists_roomGrowthWith {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    ∃ K₀ : ℝ, OrdinaryRoomGrowthWith A K₀ :=
  A.ordinary_room_growth

private theorem im_I_mul (c : ℂ) : (Complex.I * c).im = c.re := by
  rw [Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private theorem single_re_im {d : ℕ} (j : Fin d) (c : ℂ) :
    (Pi.single j c : ComplexSpace d) =
      c.re • (Pi.single j (1 : ℂ) : ComplexSpace d) +
        c.im • (Pi.single j (Complex.I) : ComplexSpace d) := by
  ext t
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply]
  split_ifs
  · rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one]
    exact (RCLike.re_add_im c).symm
  · simp

private theorem complex_slot_ring (A B c : ℂ) :
    (↑(-c.im) * A + (c.re : ℂ) * B) -
        Complex.I * ((c.re : ℂ) * A + (c.im : ℂ) * B) =
      (B - Complex.I * A) * star c := by
  rw [Complex.ofReal_neg, RCLike.star_def, RCLike.conj_eq_re_sub_im]
  apply Complex.ext <;> simp <;> ring

private theorem fderiv_single_re_im {d : ℕ} (F : ComplexSpace d → ℂ) (x : ComplexSpace d)
    (j : Fin d) (c : ℂ) :
    (fderiv ℝ F x) (Pi.single j c) =
      (c.re : ℂ) * (fderiv ℝ F x) (Pi.single j 1) +
        (c.im : ℂ) * (fderiv ℝ F x) (Pi.single j Complex.I) := by
  rw [single_re_im j c, map_add, map_smul, map_smul, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul]
  rfl

private theorem scaled_single {d : ℕ} (j : Fin d) (c : ℂ) :
    Complex.I • Pi.single j c = Pi.single j (Complex.I * c) := by
  ext t
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- One real-linear slot of the chain rule. The derivative in the codomain is
only real-linear, so the complex factor is expanded before it is applied. -/
private theorem path_one_slot {d : ℕ} (F : ComplexSpace d → ℂ) (x : ComplexSpace d)
    (j : Fin d) (c : ℂ) :
    (fderiv ℝ F x) (Complex.I • Pi.single j c) -
        Complex.I * (fderiv ℝ F x) (Pi.single j c) =
      inputDefect j F x * star c := by
  rw [scaled_single]
  have hIm : (Complex.I * c).im = c.re := im_I_mul c
  have hRe : (Complex.I * c).re = -c.im := Complex.I_mul_re c
  rw [fderiv_single_re_im F x j (Complex.I * c), fderiv_single_re_im F x j c, hIm, hRe]
  have hdefect : inputDefect j F x =
      (fderiv ℝ F x) (Pi.single j Complex.I) -
        Complex.I * (fderiv ℝ F x) (Pi.single j 1) := by
    simp [inputDefect, complexIndependentJet]
  rw [hdefect]
  exact complex_slot_ring ((fderiv ℝ F x) (Pi.single j 1))
    ((fderiv ℝ F x) (Pi.single j Complex.I)) c

private theorem sum_single {d : ℕ} (v : ComplexSpace d) :
    v = ∑ j, Pi.single j (v j) := by
  ext t
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
  · simp
  · intro b _ hb
    simp [hb]

/-- The path anti-Cauchy–Riemann operator agrees for two maps that agree near
the point. -/
theorem path_operator_congr {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    fderiv ℝ f₁ z Complex.I - Complex.I * fderiv ℝ f₁ z 1 =
      fderiv ℝ f₂ z Complex.I - Complex.I * fderiv ℝ f₂ z 1 := by
  rw [h.fderiv_eq]

/-- A holomorphic curve into the domain turns the path anti-Cauchy–Riemann
operator into the sum of the independent defects against the conjugate
derivative. -/
theorem path_defect_eq_sum_conj {d : ℕ} {F : ComplexSpace d → ℂ} {u : ℂ → ComplexSpace d}
    {z : ℂ} (hF : DifferentiableAt ℝ F (u z)) (hu : DifferentiableAt ℂ u z) :
    fderiv ℝ (F ∘ u) z Complex.I - Complex.I * fderiv ℝ (F ∘ u) z 1 =
      ∑ j, inputDefect j F (u z) * star (deriv u z j) := by
  have hRu : DifferentiableAt ℝ u z := hu.restrictScalars ℝ
  have hsmul (v : ℂ) : fderiv ℝ u z v = v • deriv u z := by
    rw [hu.fderiv_restrictScalars ℝ]
    exact fderiv_eq_smul_deriv v
  set L := fderiv ℝ F (u z)
  set γ := deriv u z
  rw [fderiv_comp z hF hRu, comp_apply, comp_apply, hsmul Complex.I, hsmul 1, one_smul]
  have hI : Complex.I • γ = ∑ j, Complex.I • Pi.single j (γ j) := by
    have hγ : γ = ∑ j, Pi.single j (γ j) := sum_single γ
    conv_lhs => rw [hγ]
    rw [Finset.smul_sum]
  have hγsum : γ = ∑ j, Pi.single j (γ j) := sum_single γ
  nth_rw 2 [hγsum]
  rw [hI, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact path_one_slot F (u z) j (γ j)

private theorem norm_le_exp_of_log_max {E : Type*} [NormedAddCommGroup E] {v : E} {B : ℝ}
    (h : Real.log (max 1 ‖v‖) ≤ B) : ‖v‖ ≤ Real.exp B := by
  have hpos : (0 : ℝ) < max 1 ‖v‖ :=
    lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (le_max_left 1 ‖v‖)
  calc
    ‖v‖ ≤ max 1 ‖v‖ := le_max_right 1 ‖v‖
    _ = Real.exp (Real.log (max 1 ‖v‖)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

/-- Each ordinary component is at most the exponential of the room-growth
right-hand side, at the room points of the forward range. -/
theorem ordinary_deriv_component_le {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {K₀ : ℝ} (hGrowth : OrdinaryRoomGrowthWith A K₀) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hf : (A.test i).workingAnchor - R.backstep ≤ z.re)
    (hready : A.threshold.Ready (A.test i).path z.re) (t : Fin n) :
    ‖deriv ((A.test i).ordinary.value) z t‖ ≤
      Real.exp (K₀ *
        ((((A.test i).geometry.determination sign j).scale j z).re +
          (A.test i).path.enteringExceptional j)) := by
  set v : ComplexSpace n := deriv ((A.test i).ordinary.value) z
  have hvec : ‖v‖ ≤ Real.exp (K₀ *
      ((((A.test i).geometry.determination sign j).scale j z).re +
        (A.test i).path.enteringExceptional j)) :=
    norm_le_exp_of_log_max (hGrowth i sign j z hz hf hready)
  have hcomp : ‖v t‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg v)).1 le_rfl t
  exact hcomp.trans hvec

end Hilbert16.Blueprint
