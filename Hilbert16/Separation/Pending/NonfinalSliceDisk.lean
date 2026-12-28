import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeAlgebra
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeBounds
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.Pending.NonfinalZeroMargin
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RootNarrowing
/-!
If the determination barrier has positive real part β at a slice point strictly
between the good contour and the side, and the geometry error near the slice is
small against β, then every slice point between the good contour and that point
carries a disk of radius β over four times the speed scale that lies below the
side, inside the pure outer piece of the clipped domain and past the cut.
Source: 03-separation.tex:321–433; 02-flags.tex:355–360, 389–406, 581–634.
-/

open Set Filter Metric Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}


private lemma re_fderiv_apply {L : ℂ → ℂ} {q v : ℂ} (hL : DifferentiableAt ℝ L q) :
    fderiv ℝ (fun w => (L w).re) q v = (fderiv ℝ L q v).re := by
  have h1 : HasFDerivAt (fun w => (L w).re) (Complex.reCLM.comp (fderiv ℝ L q)) q :=
    Complex.reCLM.hasFDerivAt.comp q hL.hasFDerivAt
  rw [h1.fderiv]
  rfl

private lemma im_fderiv_apply {L : ℂ → ℂ} {q v : ℂ} (hL : DifferentiableAt ℝ L q) :
    fderiv ℝ (fun w => (L w).im) q v = (fderiv ℝ L q v).im := by
  have h1 : HasFDerivAt (fun w => (L w).im) (Complex.imCLM.comp (fderiv ℝ L q)) q :=
    Complex.imCLM.hasFDerivAt.comp q hL.hasFDerivAt
  rw [h1.fderiv]
  rfl

private lemma norm_fderiv_le_basis {f : ℂ → ℂ} {z v : ℂ} (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ f z v‖ ≤ (‖fderiv ℝ f z (1 : ℂ)‖ + ‖fderiv ℝ f z Complex.I‖) * ‖v‖ := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    conv_lhs => rw [← Complex.re_add_im v]
    simp [Algebra.smul_def, mul_comm]
  calc ‖fderiv ℝ f z v‖
      = ‖fderiv ℝ f z (v.re • (1 : ℂ) + v.im • Complex.I)‖ := by conv_lhs => rw [hv]
    _ = ‖v.re • fderiv ℝ f z 1 + v.im • fderiv ℝ f z Complex.I‖ := by
        rw [map_add, map_smul, map_smul]
    _ = ‖(v.re : ℂ) * fderiv ℝ f z 1 + (v.im : ℂ) * fderiv ℝ f z Complex.I‖ := by
        simp [Algebra.smul_def]
    _ ≤ ‖(v.re : ℂ) * fderiv ℝ f z 1‖ + ‖(v.im : ℂ) * fderiv ℝ f z Complex.I‖ := norm_add_le _ _
    _ = |v.re| * ‖fderiv ℝ f z 1‖ + |v.im| * ‖fderiv ℝ f z Complex.I‖ := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖v‖ * ‖fderiv ℝ f z 1‖ + ‖v‖ * ‖fderiv ℝ f z Complex.I‖ := by
        gcongr
        · exact Complex.abs_re_le_norm v
        · exact Complex.abs_im_le_norm v
    _ = (‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z Complex.I‖) * ‖v‖ := by ring

/-- The horizontal derivative is the vertical derivative rotated, plus the defect. -/
private lemma fderiv_one_eq_defect {L : ℂ → ℂ} {z : ℂ} (_hL : DifferentiableAt ℝ L z) :
    fderiv ℝ L z (1 : ℂ) =
      -Complex.I * fderiv ℝ L z Complex.I + Complex.I * pathDefect L z := by
  have hpd : pathDefect L z =
      fderiv ℝ L z Complex.I - Complex.I * fderiv ℝ L z (1 : ℂ) := rfl
  have h1 : Complex.I * fderiv ℝ L z (1 : ℂ) =
      fderiv ℝ L z Complex.I - pathDefect L z := by
    rw [hpd, sub_sub_self]
  have hback : fderiv ℝ L z (1 : ℂ) =
      -Complex.I * (Complex.I * fderiv ℝ L z (1 : ℂ)) := by
    rw [neg_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  rw [hback, h1, mul_sub]
  simp [sub_eq_add_neg, neg_mul, neg_neg]

private lemma im_fderiv_one {L : ℂ → ℂ} {z : ℂ} (hL : DifferentiableAt ℝ L z) :
    (fderiv ℝ L z (1 : ℂ)).im =
      -(fderiv ℝ L z Complex.I).re + (pathDefect L z).re := by
  rw [fderiv_one_eq_defect hL]
  simp [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im]

private lemma fderiv_scale_apply {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {B : BandDetermination P} {r : Fin m} {z v : ℂ}
    (hL : DifferentiableAt ℝ (B.logarithm r) z) :
    fderiv ℝ (B.scale r) z v =
      B.scale r z * fderiv ℝ (B.logarithm r) z v := by
  unfold BandDetermination.scale
  have hfun : (fun w => Complex.exp (B.logarithm r w)) = Complex.exp ∘ B.logarithm r := by
    funext w
    rfl
  have hcomp :=
    (Complex.hasStrictFDerivAt_exp_real (B.logarithm r z)).hasFDerivAt.comp z hL.hasFDerivAt
  rw [hfun, hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]

private lemma fderiv_inverseLogPower_apply {L : ℂ → ℂ} {z v : ℂ} {K : ℝ}
    (hL : DifferentiableAt ℝ L z) (hRe : 0 < (L z).re) :
    fderiv ℝ (fun w => inverseLogPower K (L w)) z v =
      inverseLogPower K (L z) * (-(K : ℂ) * (L z)⁻¹) * fderiv ℝ L z v := by
  have hslit : L z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hRe)
  simp only [inverseLogPower]
  have hlog := (Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt.comp z hL.hasFDerivAt
  have hmul := hlog.const_mul (-(K : ℂ))
  have hexp :=
    (Complex.hasStrictFDerivAt_exp_real (-(K : ℂ) * Complex.log (L z))).hasFDerivAt.comp z hmul
  have hfun : (fun w => Complex.exp (-(K : ℂ) * Complex.log (L w))) =
      Complex.exp ∘ fun y => -(K : ℂ) * (Complex.log ∘ L) y := by
    funext w
    rfl
  rw [hfun, hexp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, smul_apply, smul_eq_mul]
  ring

/-- Real derivative of the determination barrier, at a logarithm in the positive half-plane. -/
private lemma fderiv_barrier_apply {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} {z v : ℂ}
    (hz : z ∈ (geometry.room sign j).domain)
    (hRe : 0 < ((geometry.determination sign j).logarithm j z).re) :
    fderiv ℝ ((geometry.determination sign j).barrier j geometry.sideWeight geometry.sidePower) z v =
      ((geometry.determination sign j).scale j z *
          fderiv ℝ ((geometry.determination sign j).logarithm j) z v) *
        (1 - inverseLogPower geometry.sidePower ((geometry.determination sign j).logarithm j z) +
          (geometry.sidePower : ℂ) *
            inverseLogPower geometry.sidePower ((geometry.determination sign j).logarithm j z) /
            ((geometry.determination sign j).logarithm j z)) -
      (geometry.sideWeight : ℂ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
          (geometry.determination sign j).scale i z *
            fderiv ℝ ((geometry.determination sign j).logarithm i) z v := by
  classical
  let B := geometry.determination sign j
  let W := geometry.sideWeight
  let K := geometry.sidePower
  let L := B.logarithm j z
  let g := inverseLogPower K L
  let later := Finset.univ.filter (fun i : Fin m => j < i)
  have hlog (r : Fin m) : DifferentiableAt ℝ (B.logarithm r) z :=
    band_logarithm_differentiableAt geometry hz r
  have hscale (r : Fin m) : DifferentiableAt ℝ (B.scale r) z := by
    unfold BandDetermination.scale
    exact ((Complex.hasStrictFDerivAt_exp_real (B.logarithm r z)).hasFDerivAt.comp z
      (hlog r).hasFDerivAt).differentiableAt
  have hinv : DifferentiableAt ℝ (fun w => inverseLogPower K (B.logarithm j w)) z := by
    have hslit : L ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hRe)
    have hdiff :=
      ((Complex.hasStrictFDerivAt_exp_real (-(K : ℂ) * Complex.log L)).hasFDerivAt.comp z
        (((Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt.comp z
          (hlog j).hasFDerivAt).const_mul (-(K : ℂ)))).differentiableAt
    have hfun : (fun w => inverseLogPower K (B.logarithm j w)) =
        Complex.exp ∘ fun y => -(K : ℂ) * (Complex.log ∘ B.logarithm j) y := by
      funext w
      rfl
    rw [hfun]
    exact hdiff
  have hprod : DifferentiableAt ℝ
      (fun w => B.scale j w * inverseLogPower K (B.logarithm j w)) z :=
    (hscale j).mul hinv
  have hsum : DifferentiableAt ℝ (fun w => ∑ i ∈ later, B.scale i w) z :=
    DifferentiableAt.fun_sum fun i _ => hscale i
  have hlead : DifferentiableAt ℝ
      (fun w => B.scale j w - B.scale j w * inverseLogPower K (B.logarithm j w)) z :=
    (hscale j).sub hprod
  have hrest : DifferentiableAt ℝ (fun w => (W : ℂ) * ∑ i ∈ later, B.scale i w) z :=
    hsum.const_mul (W : ℂ)
  have hform : B.barrier j W K =
      fun w => (B.scale j w - B.scale j w * inverseLogPower K (B.logarithm j w)) -
        (W : ℂ) * ∑ i ∈ later, B.scale i w := by
    funext w
    have hdiv : B.scale j w / Complex.exp ((K : ℂ) * Complex.log (B.logarithm j w)) =
        B.scale j w * inverseLogPower K (B.logarithm j w) := by
      simp [inverseLogPower, div_eq_mul_inv, ← Complex.exp_neg, neg_mul]
    rw [BandDetermination.barrier, hdiv]
    ring
  have hsc (r : Fin m) :
      fderiv ℝ (B.scale r) z v = B.scale r z * fderiv ℝ (B.logarithm r) z v :=
    fderiv_scale_apply (hlog r)
  have hinv_apply :
      fderiv ℝ (fun w => inverseLogPower K (B.logarithm j w)) z v =
        g * (-(K : ℂ) * L⁻¹) * fderiv ℝ (B.logarithm j) z v := by
    simpa [g, L, K] using fderiv_inverseLogPower_apply (hlog j) hRe
  have hcalc :
      fderiv ℝ (fun w =>
        (B.scale j w - B.scale j w * inverseLogPower K (B.logarithm j w)) -
          (W : ℂ) * ∑ i ∈ later, B.scale i w) z v =
        (B.scale j z * fderiv ℝ (B.logarithm j) z v) * (1 - g + (K : ℂ) * g / L) -
          (W : ℂ) * ∑ i ∈ later, B.scale i z * fderiv ℝ (B.logarithm i) z v := by
    rw [fderiv_fun_sub hlead hrest, fderiv_fun_sub (hscale j) hprod,
      fderiv_fun_mul (hscale j) hinv, fderiv_const_mul hsum (W : ℂ),
      fderiv_fun_sum fun i _ => hscale i]
    simp only [sub_apply, add_apply, smul_apply, sum_apply, smul_eq_mul,
      hsc, hinv_apply, div_eq_mul_inv]
    ring
  rw [hform]
  simpa [B, W, K, L, g, later] using hcalc

private lemma differentiableAt_barrier {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain)
    (hRe : 0 < ((geometry.determination sign j).logarithm j z).re) :
    DifferentiableAt ℝ
      ((geometry.determination sign j).barrier j geometry.sideWeight geometry.sidePower) z := by
  classical
  let B := geometry.determination sign j
  let W := geometry.sideWeight
  let K := geometry.sidePower
  let later := Finset.univ.filter (fun i : Fin m => j < i)
  have hlog (r : Fin m) : DifferentiableAt ℝ (B.logarithm r) z :=
    band_logarithm_differentiableAt geometry hz r
  have hscale (r : Fin m) : DifferentiableAt ℝ (B.scale r) z := by
    unfold BandDetermination.scale
    exact ((Complex.hasStrictFDerivAt_exp_real (B.logarithm r z)).hasFDerivAt.comp z
      (hlog r).hasFDerivAt).differentiableAt
  have hinv : DifferentiableAt ℝ (fun w => inverseLogPower K (B.logarithm j w)) z := by
    have hslit : B.logarithm j z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hRe)
    have hdiff :=
      ((Complex.hasStrictFDerivAt_exp_real
        (-(K : ℂ) * Complex.log (B.logarithm j z))).hasFDerivAt.comp z
        (((Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt.comp z
          (hlog j).hasFDerivAt).const_mul (-(K : ℂ)))).differentiableAt
    have hfun : (fun w => inverseLogPower K (B.logarithm j w)) =
        Complex.exp ∘ fun y => -(K : ℂ) * (Complex.log ∘ B.logarithm j) y := by
      funext w
      rfl
    rw [hfun]
    exact hdiff
  have hprod : DifferentiableAt ℝ
      (fun w => B.scale j w * inverseLogPower K (B.logarithm j w)) z :=
    (hscale j).mul hinv
  have hsum : DifferentiableAt ℝ (fun w => ∑ i ∈ later, B.scale i w) z :=
    DifferentiableAt.fun_sum fun i _ => hscale i
  have hlead : DifferentiableAt ℝ
      (fun w => B.scale j w - B.scale j w * inverseLogPower K (B.logarithm j w)) z :=
    (hscale j).sub hprod
  have hrest : DifferentiableAt ℝ (fun w => (W : ℂ) * ∑ i ∈ later, B.scale i w) z :=
    hsum.const_mul (W : ℂ)
  have hform : B.barrier j W K =
      fun w => (B.scale j w - B.scale j w * inverseLogPower K (B.logarithm j w)) -
        (W : ℂ) * ∑ i ∈ later, B.scale i w := by
    funext w
    have hdiv : B.scale j w / Complex.exp ((K : ℂ) * Complex.log (B.logarithm j w)) =
        B.scale j w * inverseLogPower K (B.logarithm j w) := by
      simp [inverseLogPower, div_eq_mul_inv, ← Complex.exp_neg, neg_mul]
    rw [BandDetermination.barrier, hdiv]
    ring
  exact (hlead.sub hrest).congr_of_eventuallyEq (EventuallyEq.of_eq hform)

/-- A point strictly above the good collar and strictly below the side lies in the pure outer piece. -/
private lemma mem_pure_outer_of_collar_side {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) (p : Fin m) {z : ℂ}
    (hstart : geometry.commonStart < z.re)
    (hlow : (geometry.room sign p).good z.re - (geometry.room sign p).collarWidth z.re <
      signedHeight sign z)
    (hside : signedHeight sign z < (geometry.room sign p).side z.re) :
    z ∈ (geometry.room sign p).domain ∧
      z ∈ coupledInterior geometry sign p p ∧
      0 < signedHeight sign z := by
  have hpstart : (geometry.room sign p).start < z.re := by rwa [geometry.common_start]
  have horder := (geometry.room sign p).ordered z.re hpstart
  have hsmall := (geometry.room sign p).collar_small z.re hpstart
  have hpos : 0 < signedHeight sign z := by linarith
  have hupper : signedHeight sign z < (geometry.room sign p).upper z.re := by
    linarith [horder.2.2, (geometry.room sign p).side_positive z.re hpstart]
  have hdomain : z ∈ (geometry.room sign p).domain :=
    ⟨hpstart, horder.1.trans hlow, hupper⟩
  refine ⟨hdomain, ⟨hdomain, ?_, fun h => (lt_irrefl p h).elim⟩, hpos⟩
  intro hposIdx
  have hprev_lt : p.val - 1 < m := (Nat.sub_lt hposIdx Nat.one_pos).trans p.isLt
  let prev : Fin m := ⟨p.val - 1, hprev_lt⟩
  have hprevstart : (geometry.room sign prev).start < z.re := by rwa [geometry.common_start]
  have hsucc : prev.val + 1 = p.val := Nat.sub_add_cancel (Nat.succ_le_of_lt hposIdx)
  have hnext : prev.val + 1 < m := by
    rw [hsucc]
    exact p.isLt
  have hnextp : (⟨prev.val + 1, hnext⟩ : Fin m) = p := by
    apply Fin.ext
    simpa [prev] using hsucc
  have hnest := geometry.contours_nested sign prev hnext z.re hstart
  rw [hnextp] at hnest
  have hprevorder := ((geometry.room sign prev).ordered z.re hprevstart).2.1
  linarith [(geometry.room sign prev).side_positive z.re hprevstart]

/-- The exponential decay of later scales dominates any fixed polynomial weight. -/
private lemma later_weight_exp_small {N : ℝ} (hN : (1 : ℝ) ≤ N) :
    N * Real.exp (-(512 : ℝ) * N) * (512 / 511) * (513 / 128) / 2 ≤ (1 / 128 : ℝ) := by
  have hsplit : Real.exp (-(512 : ℝ) * N) =
      Real.exp (-N) * Real.exp (-(511 : ℝ) * N) := by
    rw [← Real.exp_add]
    ring_nf
  have hNexp : N * Real.exp (-N) ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one N
  have h511 : -(511 : ℝ) * N ≤ -511 := by nlinarith
  have hexp511 : Real.exp (-(511 : ℝ) * N) ≤ Real.exp (-511) := Real.exp_le_exp.mpr h511
  have hprod : N * Real.exp (-(512 : ℝ) * N) ≤ Real.exp (-512) := by
    calc N * Real.exp (-(512 : ℝ) * N)
        = (N * Real.exp (-N)) * Real.exp (-(511 : ℝ) * N) := by rw [hsplit]; ring
      _ ≤ Real.exp (-1) * Real.exp (-511) := by
          gcongr
      _ = Real.exp (-512) := by rw [← Real.exp_add]; ring_nf
  have hexp512 : (513 : ℝ) ≤ Real.exp 512 := by
    have h := Real.add_one_le_exp (512 : ℝ)
    linarith
  have hinv : Real.exp (-512) ≤ 1 / 513 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp512
  have hcoeff : (512 / 511 : ℝ) * (513 / 128) / 2 * (1 / 513) ≤ 1 / 128 := by
    norm_num
  calc N * Real.exp (-(512 : ℝ) * N) * (512 / 511) * (513 / 128) / 2
      ≤ Real.exp (-512) * (512 / 511) * (513 / 128) / 2 := by gcongr
    _ ≤ (1 / 513) * (512 / 511) * (513 / 128) / 2 := by gcongr
    _ = (512 / 511) * (513 / 128) / 2 * (1 / 513) := by ring
    _ ≤ 1 / 128 := hcoeff

private lemma norm_fderiv_I_sub_mul_I {L : ℂ → ℂ} {z : ℂ} {rate a b : ℝ}
    (hL : DifferentiableAt ℝ L z)
    (hre : |fderiv ℝ (fun w => (L w).re) z Complex.I| ≤ a)
    (him : |fderiv ℝ (fun w => (L w).im) z Complex.I - rate| ≤ b) :
    ‖fderiv ℝ L z Complex.I - Complex.I * (rate : ℂ)‖ ≤ a + b := by
  have hre_eq : (fderiv ℝ L z Complex.I).re =
      fderiv ℝ (fun w => (L w).re) z Complex.I := (re_fderiv_apply hL).symm
  have him_eq : (fderiv ℝ L z Complex.I).im =
      fderiv ℝ (fun w => (L w).im) z Complex.I := (im_fderiv_apply hL).symm
  have hdecomp : fderiv ℝ L z Complex.I - Complex.I * (rate : ℂ) =
      ((fderiv ℝ (fun w => (L w).re) z Complex.I : ℝ) : ℂ) +
        Complex.I * (((fderiv ℝ (fun w => (L w).im) z Complex.I - rate) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hre_eq, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
    · simp [him_eq, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
  rw [hdecomp]
  calc ‖((fderiv ℝ (fun w => (L w).re) z Complex.I : ℝ) : ℂ) +
          Complex.I * (((fderiv ℝ (fun w => (L w).im) z Complex.I - rate) : ℝ) : ℂ)‖
      ≤ ‖((fderiv ℝ (fun w => (L w).re) z Complex.I : ℝ) : ℂ)‖ +
          ‖Complex.I * (((fderiv ℝ (fun w => (L w).im) z Complex.I - rate) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = |fderiv ℝ (fun w => (L w).re) z Complex.I| +
          |fderiv ℝ (fun w => (L w).im) z Complex.I - rate| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
    _ ≤ a + b := by gcongr

private lemma exp_one_div_512_le : Real.exp ((1 : ℝ) / 512) ≤ 512 / 511 := by
  have h := Real.add_one_le_exp (-(1 / 512 : ℝ))
  have h1 : (511 : ℝ) / 512 ≤ Real.exp (-(1 / 512)) := by
    have hEq : (511 : ℝ) / 512 = 1 + -(1 / 512) := by norm_num
    linarith
  have hinv : (Real.exp (-(1 / 512)))⁻¹ ≤ ((511 : ℝ) / 512)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h1
  rw [Real.exp_neg, inv_inv] at hinv
  simpa [inv_div] using hinv

private lemma exp_one_ge_five_halves : (5 : ℝ) / 2 ≤ Real.exp 1 := by
  have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  norm_num at h
  linarith

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  norm_num at h
  exact h

private lemma leading_speed_factor_le :
    (9306 / 2048 : ℝ) * (512 / 511) ≤ (127 / 64) * (5 / 2) := by
  norm_num

private lemma later_both_small {N : ℝ} (hN : (1 : ℝ) ≤ N) :
    N * Real.exp (-(512 : ℝ) * N) * Real.exp ((1 : ℝ) / 512 - 1) * (513 / 128) ≤
      (1 / 128 : ℝ) := by
  have hmain : (2 : ℝ) * Real.exp (1 / 512) ≤ (512 / 511) * Real.exp 1 := by
    calc (2 : ℝ) * Real.exp (1 / 512)
        ≤ (2 : ℝ) * (512 / 511) := by gcongr; exact exp_one_div_512_le
      _ ≤ Real.exp 1 * (512 / 511) := by gcongr; exact two_le_exp_one
      _ = (512 / 511) * Real.exp 1 := by ring
  have hcmp : Real.exp ((1 : ℝ) / 512 - 1) ≤ (512 / 511) / 2 := by
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    have hdiv : Real.exp (1 / 512) ≤ ((512 / 511) / 2) * Real.exp 1 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
    exact hdiv
  calc N * Real.exp (-(512 : ℝ) * N) * Real.exp ((1 : ℝ) / 512 - 1) * (513 / 128)
      ≤ N * Real.exp (-(512 : ℝ) * N) * ((512 / 511) / 2) * (513 / 128) := by gcongr
    _ = N * Real.exp (-(512 : ℝ) * N) * (512 / 511) * (513 / 128) / 2 := by ring
    _ ≤ 1 / 128 := later_weight_exp_small hN

private lemma later_vertical_ratio_small {N : ℝ} (hN : (1 : ℝ) ≤ N) :
    N * Real.exp (-(512 : ℝ) * N) * Real.exp ((1 : ℝ) / 256) * (513 / 512) ≤
      (1 / 32 : ℝ) := by
  have hsplit : Real.exp (-(512 : ℝ) * N) =
      Real.exp (-N) * Real.exp (-(511 : ℝ) * N) := by
    rw [← Real.exp_add]
    ring_nf
  have hNexp : N * Real.exp (-N) ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one N
  have h511 : -(511 : ℝ) * N ≤ -511 := by nlinarith
  have hprod : N * Real.exp (-(512 : ℝ) * N) ≤ Real.exp (-512) := by
    calc N * Real.exp (-(512 : ℝ) * N)
        = (N * Real.exp (-N)) * Real.exp (-(511 : ℝ) * N) := by rw [hsplit]; ring
      _ ≤ Real.exp (-1) * Real.exp (-511) := by gcongr
      _ = Real.exp (-512) := by rw [← Real.exp_add]; ring_nf
  have hexpShift : Real.exp (-512) * Real.exp ((1 : ℝ) / 256) ≤ Real.exp (-511) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hexp511 : Real.exp (-511) ≤ 1 / 512 := by
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h := Real.add_one_le_exp (511 : ℝ)
    linarith
  have hcoeff : (1 / 512 : ℝ) * (513 / 512) ≤ 1 / 32 := by norm_num
  calc N * Real.exp (-(512 : ℝ) * N) * Real.exp ((1 : ℝ) / 256) * (513 / 512)
      ≤ Real.exp (-512) * Real.exp ((1 : ℝ) / 256) * (513 / 512) := by gcongr
    _ ≤ Real.exp (-511) * (513 / 512) := by gcongr
    _ ≤ (1 / 512) * (513 / 512) := by gcongr
    _ ≤ 1 / 32 := hcoeff

private lemma sign_drop_margin :
    (1 / 4 : ℝ) ≤ 1 / 2 - 5 / 64 - 1 / 32 - 9 / 4096 := by
  norm_num

private lemma good_slope_factor : (1662 : ℝ) / 40920 ≤ 1 := by
  norm_num

private lemma exp_eighteen_ge_two_pow : (2 : ℝ) ^ 18 ≤ Real.exp 18 := by
  have hpow : (2 : ℝ) ^ 18 ≤ Real.exp 1 ^ 18 :=
    pow_le_pow_left₀ (by norm_num) two_le_exp_one 18
  have hnat : Real.exp 1 ^ 18 = Real.exp (18 * 1) := (Real.exp_nat_mul (1 : ℝ) 18).symm
  rw [hnat] at hpow
  simpa using hpow


private abbrev slicePrepProp {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) (ub u v : ℝ) (δ : ℝ) : Prop :=
  let geometry := (A.test i).geometry
  let path := (A.test i).path
  let room := geometry.room sign p
  let B := geometry.determination sign p
  let W := geometry.sideWeight
  let K := geometry.sidePower
  let Λ := path.rate p u
  let f0 := path.referenceLog p u
  let β := (B.barrier p W K (atHeight sign u v)).re
  let S := Real.exp (f0 + 1) * Λ
  let ρ := β / (4 * S)
  let N : ℝ := (|Q.sideWeight| + 1) * ((m : ℝ) + 1)
  0 < Λ ∧ 0 < S ∧ 0 < β ∧ 0 < ρ ∧ ρ ≤ 1 / (2048 * Λ) ∧ ρ < 1 / 2 ∧
    ub + 1 / 2 ≤ u ∧ room.start < u ∧
    (∀ x : ℝ, |x - u| ≤ 1 / (2048 * Λ) → |x - u| ≤ 1 / 64) ∧
    (∀ x : ℝ, |x - u| ≤ 1 / (2048 * Λ) → geometry.commonStart < x) ∧
    (∀ x : ℝ, |x - u| ≤ 1 / (2048 * Λ) → room.start < x) ∧
    (∀ r : Fin m, ∀ {x : ℝ}, room.start < x → 0 < path.rate r x) ∧
    (∀ r : Fin m, p ≤ r → ∀ x : ℝ, |x - u| ≤ 1 / (2048 * Λ) →
      path.rate r x ≤ 2 * Λ) ∧
    (∀ r : Fin m, p ≤ r → ∀ {z : ℂ}, |z.re - u| ≤ 1 / (2048 * Λ) →
      z ∈ room.domain → |(B.logarithm r z).re - path.referenceLog r u| ≤ 1 / 512) ∧
    (∀ z : ℂ, |z.re - u| ≤ 1 / (2048 * Λ) →
      z ∈ coupledInterior geometry sign p p →
      z ∈ coupledDomain (rootClippedGeometry geometry) sign p →
      ‖fderiv ℝ (B.barrier p W K) z (1 : ℂ)‖ +
        ‖fderiv ℝ (B.barrier p W K) z Complex.I‖ ≤ 2 * S) ∧
    2 * S * ρ = β / 2 ∧
    (∀ x : ℝ, room.start < x →
      |(B.barrier p W K (atHeight sign x (room.side x))).re| ≤ geometry.error.value x) ∧
    (1 : ℝ) ≤ N ∧
    (∀ r : Fin m, Differentiable ℝ (deriv (path.referenceLog r))) ∧
    (∀ r : Fin m, ∀ {x : ℝ}, room.start < x →
      |deriv (fun t => (path.rate r t)⁻¹) x| ≤ geometry.error.value x) ∧
    (∀ x : ℝ, |x - u| ≤ 1 / (2048 * Λ) → (5 / 6) * Λ ≤ path.rate p x) ∧
    (∀ r : Fin m, p ≤ r → ∀ {z : ℂ}, |z.re - u| ≤ 1 / (2048 * Λ) →
      z ∈ room.domain →
      Real.exp (path.referenceLog r u - 1 / 512) ≤ ‖B.scale r z‖ ∧
        ‖B.scale r z‖ ≤ Real.exp (path.referenceLog r u + 1 / 512)) ∧
    (64 : ℝ) * N * δ ≤ Real.exp f0 * Λ ∧
    ρ ≤ 1 / (4 * Real.exp f0 * Λ)

set_option maxHeartbeats 4000000 in
private lemma nonfinal_slice_prep    {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) {i : ι} {sign : Bool} {ub u v t : ℝ}
    (hmargin : max (A.test i).geometry.commonStart ub + 1 / 2 ≤ u)
    (herrorNear : ∀ x : ℝ, |x - u| ≤ 1 / 64 → (A.test i).geometry.error.value x ≤ 1 / 1024)
    (hrate : 2 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (hspeed : 64 ≤ (A.test i).path.rate p u)
    (hlog : 18 ≤ (A.test i).path.referenceLog p u)
    (hgap : ∀ r : Fin m, p < r → 2 ^ 9 * (|Q.sideWeight| + 1) * (m + 1) ≤
      (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u)
    (hscaleLarge : 2 ^ 12 * (A.test i).geometry.constant * (A.test i).path.rate p u ≤
      (A.test i).geometry.epsilon p * Real.exp ((A.test i).path.referenceLog p u))
    {δ : ℝ}
    (hdefect : ∀ r : Fin m, p ≤ r → ∀ w : ℂ, |w.re - u| ≤ 1 / 64 →
      w ∈ coupledInterior (A.test i).geometry sign p p →
      w ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
      ‖pathDefect (((A.test i).geometry.determination sign p).scale r) w‖ ≤ δ)
    (hdefectSmall : 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) * δ ≤
      Real.exp ((A.test i).path.referenceLog p u) * (A.test i).path.rate p u)
    (hv : v ∈ Ioo (((A.test i).geometry.room sign p).good u)
      (((A.test i).geometry.room sign p).side u))
    (ht : t ∈ Icc (((A.test i).geometry.room sign p).good u) v)
    (hβle : (((A.test i).geometry.determination sign p).barrier p
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (atHeight sign u v)).re ≤ 2)
    (herr : ∀ x : ℝ, |x - u| ≤ 1 / 64 → 16 * (A.test i).geometry.error.value x ≤
      (((A.test i).geometry.determination sign p).barrier p
        (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (atHeight sign u v)).re) :
    slicePrepProp Q i sign ub u v δ := by
  classical
  let geometry := (A.test i).geometry
  let path := (A.test i).path
  let room := geometry.room sign p
  let B := geometry.determination sign p
  let W := geometry.sideWeight
  let K := geometry.sidePower
  let Λ := path.rate p u
  let f0 := path.referenceLog p u
  let zV := atHeight sign u v
  let β := (B.barrier p W K zV).re
  let S := Real.exp (f0 + 1) * Λ
  let ρ := β / (4 * S)
  have hβ0 : 0 ≤ β := by
    have herru := herr u (by norm_num)
    linarith [geometry.error.nonnegative u, herru]
  have hΛpos : 0 < Λ := by linarith [hspeed]
  have hSpos : 0 < S := by positivity
  have hW0 : 0 ≤ W := geometry.sideWeight_positive.le
  have hW2 : 2 ≤ W := geometry.sideWeight_large
  have hK2 : 2 ≤ K := geometry.sidePower_lower
  have hK4 : K ≤ 4 := geometry.sidePower_upper
  have hWabs : W ≤ |Q.sideWeight| := (Q.side_weight_bound i).trans (le_abs_self _)
  let N : ℝ := (|Q.sideWeight| + 1) * ((m : ℝ) + 1)
  have hN1 : (1 : ℝ) ≤ N := by
    have hm : (1 : ℕ) ≤ m := by
      have := p.isLt
      omega
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [abs_nonneg Q.sideWeight, hWabs, hW2, hm']
  have hstart_margin : geometry.commonStart + 1 / 2 ≤ u := by
    linarith [le_max_left geometry.commonStart ub, hmargin]
  have hub_margin : ub + 1 / 2 ≤ u := by
    linarith [le_max_right geometry.commonStart ub, hmargin]
  have hu_room : room.start < u := by
    have hstart : room.start = geometry.commonStart := by
      simpa [room] using geometry.common_start sign p
    linarith [hstart_margin, hstart]
  have hΛinv_nonneg : (0 : ℝ) ≤ 1 / (2048 * Λ) :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) hΛpos.le)
  have hwindow_half : 1 / (2048 * Λ) < 1 / 2 := by
    rw [one_div_lt_one_div (mul_pos (by norm_num) hΛpos) (by norm_num)]
    nlinarith [hspeed]
  have hwindow_strip (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) : |x - u| ≤ 1 / 64 := by
    have hle : 1 / (2048 * Λ) ≤ 1 / 64 := by
      rw [one_div_le_one_div (mul_pos (by norm_num) hΛpos) (by norm_num)]
      nlinarith [hspeed]
    exact hx.trans hle
  have hwindow_start (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) : geometry.commonStart < x := by
    have habs : |x - u| < 1 / 2 := lt_of_le_of_lt hx hwindow_half
    have hlow : u - |x - u| ≤ x := by linarith [neg_abs_le (x - u)]
    linarith [hstart_margin, habs, hlow]
  have hwindow_room (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) : room.start < x := by
    have hstart : room.start = geometry.commonStart := by
      simpa [room] using geometry.common_start sign p
    rw [hstart]
    exact hwindow_start x hx
  have hrate_diff (r : Fin m) : Differentiable ℝ (deriv (path.referenceLog r)) := by
    have hderiv := (path.referenceLog_smooth r).differentiable_iteratedDeriv 1 (by simp)
    simpa [iteratedDeriv_one] using hderiv
  have hlog_diff (r : Fin m) : Differentiable ℝ (path.referenceLog r) :=
    (path.referenceLog_smooth r).differentiable (by simp)
  have hrate_pos (r : Fin m) {x : ℝ} (hx : room.start < x) : 0 < path.rate r x := by
    have hx' : (geometry.room sign r).start < x := by
      rw [geometry.common_start]
      simpa [room, geometry.common_start] using hx
    exact geometry.rates_positive sign r x hx'
  have hinv_deriv (r : Fin m) {x : ℝ} (hx : room.start < x) :
      |deriv (fun t => (path.rate r t)⁻¹) x| ≤ geometry.error.value x := by
    have hpos := hrate_pos r hx
    simp only [FreePath.rate]
    rw [deriv_fun_inv'' (hrate_diff r x) hpos.ne', abs_div, abs_neg]
    have hden : 0 < (deriv (path.referenceLog r) x) ^ 2 := by
      simpa [FreePath.rate] using sq_pos_of_pos hpos
    rw [abs_of_pos hden]
    rw [div_le_iff₀ hden]
    have hsec := geometry.second_rate_small sign p r x hx
    have hratedef : path.rate r = deriv (path.referenceLog r) := by
      funext t
      simp [FreePath.rate]
    rw [hratedef] at hsec
    exact hsec
  have hphi (r : Fin m) (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) :
      |(path.rate r x)⁻¹ - (path.rate r u)⁻¹| ≤ |x - u| / 1024 := by
    have hxroom := hwindow_room x hx
    have hx64 := hwindow_strip x hx
    by_cases hxu : x = u
    · simp [hxu]
    · have hbound {c : ℝ} (hcroom : room.start < c) (hc64 : |c - u| ≤ 1 / 64) :
          |deriv (fun t => (path.rate r t)⁻¹) c| ≤ 1 / 1024 :=
        (hinv_deriv r hcroom).trans (herrorNear c hc64)
      rcases lt_or_gt_of_ne hxu with hlt | hgt
      · have hcont : ContinuousOn (fun t => (path.rate r t)⁻¹) (Icc x u) := by
          intro t ht
          have htroom : room.start < t := by linarith [hxroom, ht.1]
          exact ((hrate_diff r t).continuousAt.inv₀
            (hrate_pos r htroom).ne').continuousWithinAt
        have hdiff : DifferentiableOn ℝ (fun t => (path.rate r t)⁻¹) (Ioo x u) := by
          intro t ht
          have htroom : room.start < t := by linarith [hxroom, ht.1]
          exact ((hrate_diff r t).inv (hrate_pos r htroom).ne').differentiableWithinAt
        obtain ⟨c, hc, hslope⟩ :=
          exists_deriv_eq_slope (fun t => (path.rate r t)⁻¹) hlt hcont hdiff
        have hcroom : room.start < c := by linarith [hxroom, hc.1]
        have hc64 : |c - u| ≤ 1 / 64 := by
          have habsx : |x - u| = u - x := by
            rw [abs_of_neg (by linarith : x - u < 0)]
            ring
          have hcle : |c - u| ≤ |x - u| := by
            rw [habsx, abs_le]
            constructor
            · linarith [hc.1]
            · linarith [hc.2, hlt]
          exact hcle.trans hx64
        have hder := hbound hcroom hc64
        have hmul : deriv (fun t => (path.rate r t)⁻¹) c * (u - x) =
            (path.rate r u)⁻¹ - (path.rate r x)⁻¹ := by
          rw [hslope]
          field_simp [sub_ne_zero.mpr hlt.ne]
        have habs : |(path.rate r x)⁻¹ - (path.rate r u)⁻¹| =
            |deriv (fun t => (path.rate r t)⁻¹) c| * |x - u| := by
          rw [← abs_neg, neg_sub, ← hmul, abs_mul, abs_sub_comm]
        rw [habs]
        have hle : |deriv (fun t => (path.rate r t)⁻¹) c| * |x - u| ≤
            (1 / 1024) * |x - u| :=
          mul_le_mul_of_nonneg_right hder (abs_nonneg _)
        have hid : (1 / 1024) * |x - u| = |x - u| / 1024 := by ring
        rw [← hid]
        exact hle
      · have hcont : ContinuousOn (fun t => (path.rate r t)⁻¹) (Icc u x) := by
          intro t ht
          have htroom : room.start < t := by linarith [hu_room, ht.1]
          exact ((hrate_diff r t).continuousAt.inv₀
            (hrate_pos r htroom).ne').continuousWithinAt
        have hdiff : DifferentiableOn ℝ (fun t => (path.rate r t)⁻¹) (Ioo u x) := by
          intro t ht
          have htroom : room.start < t := by linarith [hu_room, ht.1]
          exact ((hrate_diff r t).inv (hrate_pos r htroom).ne').differentiableWithinAt
        obtain ⟨c, hc, hslope⟩ :=
          exists_deriv_eq_slope (fun t => (path.rate r t)⁻¹) hgt hcont hdiff
        have hcroom : room.start < c := by linarith [hu_room, hc.1]
        have hc64 : |c - u| ≤ 1 / 64 := by
          have habsx : |x - u| = x - u := by
            rw [abs_of_pos (by linarith : 0 < x - u)]
          have hcle : |c - u| ≤ |x - u| := by
            rw [habsx, abs_le]
            constructor
            · linarith [hc.1, hgt]
            · linarith [hc.2]
          exact hcle.trans hx64
        have hder := hbound hcroom hc64
        have hmul : deriv (fun t => (path.rate r t)⁻¹) c * (x - u) =
            (path.rate r x)⁻¹ - (path.rate r u)⁻¹ := by
          rw [hslope]
          field_simp [sub_ne_zero.mpr hgt.ne]
        have habs : |(path.rate r x)⁻¹ - (path.rate r u)⁻¹| =
            |deriv (fun t => (path.rate r t)⁻¹) c| * |x - u| := by
          rw [← hmul, abs_mul]
        rw [habs]
        have hle : |deriv (fun t => (path.rate r t)⁻¹) c| * |x - u| ≤
            (1 / 1024) * |x - u| :=
          mul_le_mul_of_nonneg_right hder (abs_nonneg _)
        have hid : (1 / 1024) * |x - u| = |x - u| / 1024 := by ring
        rw [← hid]
        exact hle
  have hrate_at_u (r : Fin m) (hr : p ≤ r) : path.rate r u ≤ Λ := by
    rcases lt_or_eq_of_le hr with hlt | rfl
    · exact (geometry.real_rate_order sign p p r u hu_room hlt).le
    · rfl
  have hrate_sandwich (r : Fin m) (hr : p ≤ r) (x : ℝ)
      (hx : |x - u| ≤ 1 / (2048 * Λ)) :
      path.rate r u * (2 ^ 21 / (2 ^ 21 + 1)) ≤ path.rate r x ∧
        path.rate r x ≤ path.rate r u * (2 ^ 21 / (2 ^ 21 - 1)) := by
    have hposu := hrate_pos r hu_room
    have hposx := hrate_pos r (hwindow_room x hx)
    have hΔ := hphi r x hx
    have hsmall : |x - u| / 1024 ≤ (path.rate r u)⁻¹ / 2 ^ 21 := by
      have hΛle : path.rate r u ≤ Λ := hrate_at_u r hr
      have hstep : |x - u| / 1024 ≤ 1 / (2 ^ 21 * Λ) := by
        have hcoe : (1024 : ℝ) * 2048 = 2 ^ 21 := by norm_num
        have hxmul : |x - u| * (2048 * Λ) ≤ 1 :=
          (le_div_iff₀ (mul_pos (by norm_num) hΛpos)).mp hx
        rw [div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) hΛpos)]
        have hleft : |x - u| * (2 ^ 21 * Λ) = 1024 * (|x - u| * (2048 * Λ)) := by
          rw [← hcoe]
          ring
        rw [hleft]
        have hright : (1 : ℝ) * 1024 = 1024 * 1 := by ring
        rw [hright]
        exact mul_le_mul_of_nonneg_left hxmul (by norm_num)
      have hrec : 1 / (2 ^ 21 * Λ) ≤ (path.rate r u)⁻¹ / 2 ^ 21 := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hΛpos) (by norm_num)]
        have hge : 1 ≤ Λ * (path.rate r u)⁻¹ := by
          have hinv : 0 ≤ (path.rate r u)⁻¹ := inv_nonneg.mpr hposu.le
          have hmul := mul_le_mul_of_nonneg_right hΛle hinv
          simpa [mul_inv_cancel₀ hposu.ne'] using hmul
        have hpow : (0 : ℝ) ≤ 2 ^ 21 := by norm_num
        calc (1 : ℝ) * 2 ^ 21
            = 2 ^ 21 := by ring
          _ ≤ (2 ^ 21) * (Λ * (path.rate r u)⁻¹) := le_mul_of_one_le_right hpow hge
          _ = (path.rate r u)⁻¹ * (2 ^ 21 * Λ) := by ring
      exact hstep.trans hrec
    have hball : |(path.rate r x)⁻¹ - (path.rate r u)⁻¹| ≤ (path.rate r u)⁻¹ / 2 ^ 21 :=
      hΔ.trans hsmall
    have hlowφ : (path.rate r u)⁻¹ * (1 - 1 / 2 ^ 21) ≤ (path.rate r x)⁻¹ := by
      have := abs_le.mp hball
      linarith
    have hhighφ : (path.rate r x)⁻¹ ≤ (path.rate r u)⁻¹ * (1 + 1 / 2 ^ 21) := by
      have := abs_le.mp hball
      linarith
    have hfactor_pos : (0 : ℝ) < 1 - 1 / 2 ^ 21 := by norm_num
    have hposlow : 0 < (path.rate r u)⁻¹ * (1 - 1 / 2 ^ 21) := by positivity
    have hposhigh : 0 < (path.rate r u)⁻¹ * (1 + 1 / 2 ^ 21) := by positivity
    have hposφx : 0 < (path.rate r x)⁻¹ := by positivity
    have hupper : path.rate r x ≤ ((path.rate r u)⁻¹ * (1 - 1 / 2 ^ 21))⁻¹ := by
      rw [← inv_inv (path.rate r x)]
      exact (inv_le_inv₀ hposφx hposlow).mpr hlowφ
    have hlower : ((path.rate r u)⁻¹ * (1 + 1 / 2 ^ 21))⁻¹ ≤ path.rate r x := by
      rw [← inv_inv (path.rate r x)]
      exact (inv_le_inv₀ hposhigh hposφx).mpr hhighφ
    have hlow_id : ((path.rate r u)⁻¹ * (1 + 1 / 2 ^ 21))⁻¹ =
        path.rate r u * (2 ^ 21 / (2 ^ 21 + 1)) := by
      have hplus : (1 : ℝ) + 1 / 2 ^ 21 = (2 ^ 21 + 1) / 2 ^ 21 := by norm_num
      rw [hplus, mul_inv, inv_inv]
      field_simp [hposu.ne']
    have hhigh_id : ((path.rate r u)⁻¹ * (1 - 1 / 2 ^ 21))⁻¹ =
        path.rate r u * (2 ^ 21 / (2 ^ 21 - 1)) := by
      have hminus : (1 : ℝ) - 1 / 2 ^ 21 = (2 ^ 21 - 1) / 2 ^ 21 := by norm_num
      rw [hminus, mul_inv, inv_inv]
      field_simp [hposu.ne']
    refine ⟨?_, ?_⟩
    · rw [← hlow_id]
      exact hlower
    · rw [← hhigh_id]
      exact hupper
  have hrate_le (r : Fin m) (hr : p ≤ r) (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) :
      path.rate r x ≤ 2 * Λ := by
    have hsand := (hrate_sandwich r hr x hx).2
    have hratio : 2 ^ 21 / (2 ^ 21 - 1) ≤ (2 : ℝ) := by norm_num
    have hposu := hrate_pos r hu_room
    have : path.rate r u * (2 ^ 21 / (2 ^ 21 - 1)) ≤ 2 * Λ := by
      have hru := hrate_at_u r hr
      nlinarith [hratio, hru, hposu]
    exact hsand.trans this
  have hrate_ge_own (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) :
      (5 / 6) * Λ ≤ path.rate p x := by
    have hsand := (hrate_sandwich p le_rfl x hx).1
    have hratio : (5 / 6 : ℝ) ≤ 2 ^ 21 / (2 ^ 21 + 1) := by norm_num
    nlinarith [hsand, hratio, hΛpos]
  have href_close (r : Fin m) (hr : p ≤ r) (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) :
      |path.referenceLog r x - path.referenceLog r u| ≤ 1 / 1024 := by
    by_cases hxu : x = u
    · simp [hxu]
    · have hrate_on {c : ℝ} (hc : |c - u| ≤ |x - u|) :
          |path.rate r c| ≤ 2 * Λ := by
        have hcwin : |c - u| ≤ 1 / (2048 * Λ) := hc.trans hx
        have hcroom : room.start < c := hwindow_room c hcwin
        have hpos := hrate_pos r hcroom
        have hle := hrate_le r hr c hcwin
        rw [abs_of_pos hpos]
        exact hle
      rcases lt_or_gt_of_ne hxu with hlt | hgt
      · have hcont : ContinuousOn (path.referenceLog r) (Icc x u) :=
          (hlog_diff r).continuous.continuousOn
        have hdiff : DifferentiableOn ℝ (path.referenceLog r) (Ioo x u) :=
          (hlog_diff r).differentiableOn
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (path.referenceLog r) hlt hcont hdiff
        have hratec : deriv (path.referenceLog r) c = path.rate r c := rfl
        have hcabs : |c - u| ≤ |x - u| := by
          have habsx : |x - u| = u - x := by
            rw [abs_of_neg (by linarith : x - u < 0)]
            ring
          rw [habsx, abs_le]
          constructor
          · linarith [hc.1]
          · linarith [hc.2, hlt]
        have hmul : path.rate r c * (u - x) = path.referenceLog r u - path.referenceLog r x := by
          rw [← hratec, hslope]
          field_simp [sub_ne_zero.mpr hlt.ne]
        have habs : |path.referenceLog r x - path.referenceLog r u| =
            |path.rate r c| * |x - u| := by
          rw [← abs_neg, neg_sub, ← hmul, abs_mul, abs_sub_comm]
        rw [habs]
        have hstep : |path.rate r c| * |x - u| ≤ (2 * Λ) * (1 / (2048 * Λ)) :=
          mul_le_mul (hrate_on hcabs) hx (abs_nonneg _) (by positivity)
        have hnum : (2 * Λ) * (1 / (2048 * Λ)) = 1 / 1024 := by
          field_simp [hΛpos.ne']
          norm_num
        linarith [hstep, hnum]
      · have hcont : ContinuousOn (path.referenceLog r) (Icc u x) :=
          (hlog_diff r).continuous.continuousOn
        have hdiff : DifferentiableOn ℝ (path.referenceLog r) (Ioo u x) :=
          (hlog_diff r).differentiableOn
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (path.referenceLog r) hgt hcont hdiff
        have hratec : deriv (path.referenceLog r) c = path.rate r c := rfl
        have hcabs : |c - u| ≤ |x - u| := by
          have habsx : |x - u| = x - u := by
            rw [abs_of_pos (by linarith : 0 < x - u)]
          rw [habsx, abs_le]
          constructor
          · linarith [hc.1, hgt]
          · linarith [hc.2]
        have hmul : path.rate r c * (x - u) = path.referenceLog r x - path.referenceLog r u := by
          rw [← hratec, hslope]
          field_simp [sub_ne_zero.mpr hgt.ne]
        have habs : |path.referenceLog r x - path.referenceLog r u| =
            |path.rate r c| * |x - u| := by
          rw [← hmul, abs_mul]
        rw [habs]
        have hstep : |path.rate r c| * |x - u| ≤ (2 * Λ) * (1 / (2048 * Λ)) :=
          mul_le_mul (hrate_on hcabs) hx (abs_nonneg _) (by positivity)
        have hnum : (2 * Λ) * (1 / (2048 * Λ)) = 1 / 1024 := by
          field_simp [hΛpos.ne']
          norm_num
        linarith [hstep, hnum]
  have hRe_close (r : Fin m) (hr : p ≤ r) {z : ℂ}
      (hx : |z.re - u| ≤ 1 / (2048 * Λ)) (hz : z ∈ room.domain) :
      |(B.logarithm r z).re - path.referenceLog r u| ≤ 1 / 512 := by
    have hang := geometry.angular_real sign p r z hr hz
    have herrz := herrorNear z.re (hwindow_strip z.re hx)
    have href := href_close r hr z.re hx
    have htri := abs_sub_le (B.logarithm r z).re (path.referenceLog r z.re)
      (path.referenceLog r u)
    linarith
  have hZ_bounds (r : Fin m) (hr : p ≤ r) {z : ℂ}
      (hx : |z.re - u| ≤ 1 / (2048 * Λ)) (hz : z ∈ room.domain) :
      Real.exp (path.referenceLog r u - 1 / 512) ≤ ‖B.scale r z‖ ∧
        ‖B.scale r z‖ ≤ Real.exp (path.referenceLog r u + 1 / 512) := by
    have hRe := abs_le.mp (hRe_close r hr hx hz)
    have hnorm : ‖B.scale r z‖ = Real.exp ((B.logarithm r z).re) := by
      simp [B, BandDetermination.scale, Complex.norm_exp]
    rw [hnorm]
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have hlead_room : (9306 / 2048 : ℝ) * Real.exp (1 / 512 - 1) + 1 / 64 ≤ 2 := by
    have hmain : (9306 / 2048 : ℝ) * Real.exp (1 / 512) ≤ (127 / 64) * Real.exp 1 := by
      calc (9306 / 2048 : ℝ) * Real.exp (1 / 512)
          ≤ (9306 / 2048) * (512 / 511) := by gcongr; exact exp_one_div_512_le
        _ ≤ (127 / 64) * (5 / 2) := leading_speed_factor_le
        _ ≤ (127 / 64) * Real.exp 1 := by gcongr; exact exp_one_ge_five_halves
    have hquot : (9306 / 2048 : ℝ) * Real.exp (1 / 512) / Real.exp 1 ≤ 127 / 64 := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      exact hmain
    have hid : (9306 / 2048 : ℝ) * Real.exp (1 / 512 - 1) =
        (9306 / 2048) * Real.exp (1 / 512) / Real.exp 1 := by
      rw [Real.exp_sub]
      ring
    have hsum : (127 : ℝ) / 64 + 1 / 64 = 2 := by norm_num
    linarith
  have hgapN (r : Fin m) (hr : p < r) :
      (512 : ℝ) * N ≤ f0 - path.referenceLog r u := by
    have h := hgap r hr
    have hcoe : (512 : ℝ) * N =
        (2 : ℝ) ^ 9 * (|Q.sideWeight| + 1) * ((m : ℝ) + 1) := by
      simp only [N]
      have h512 : (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
      rw [h512]
      ring
    rw [hcoe]
    exact h
  have hδN : (64 : ℝ) * N * δ ≤ Real.exp f0 * Λ := by
    have h := hdefectSmall
    have hcoe : (64 : ℝ) * N * δ =
        (2 : ℝ) ^ 6 * (|Q.sideWeight| + 1) * ((m : ℝ) + 1) * δ := by
      simp only [N]
      have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      rw [h64]
      ring
    rw [hcoe]
    exact h
  have hpure (z : ℂ) (hx : |z.re - u| ≤ 1 / (2048 * Λ))
      (hint : z ∈ coupledInterior geometry sign p p)
      (hclip : z ∈ coupledDomain (rootClippedGeometry geometry) sign p) :
      ‖fderiv ℝ (B.barrier p W K) z (1 : ℂ)‖ +
        ‖fderiv ℝ (B.barrier p W K) z Complex.I‖ ≤ 2 * S := by
    have hzdom : z ∈ room.domain := hint.1
    have hx64 := hwindow_strip z.re hx
    have hRep : (16 : ℝ) ≤ (B.logarithm p z).re := by
      have hRe := abs_le.mp (hRe_close p le_rfl hx hzdom)
      linarith [hlog]
    have hlog_at (r : Fin m) : DifferentiableAt ℝ (B.logarithm r) z :=
      band_logarithm_differentiableAt geometry hzdom r
    have hpd (r : Fin m) (hr : p ≤ r) : ‖pathDefect (B.scale r) z‖ ≤ δ :=
      hdefect r hr z hx64 hint hclip
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hpd p le_rfl)
    have hpd_mul (r : Fin m) (hr : p ≤ r) :
        ‖pathDefect (B.logarithm r) z‖ * ‖B.scale r z‖ ≤ δ := by
      have hchain := band_scale_defect geometry hzdom r
      rw [mul_comm, ← norm_mul, ← hchain]
      exact hpd r hr
    have hvert (r : Fin m) (hr : p ≤ r) :
        ‖fderiv ℝ (B.logarithm r) z Complex.I‖ ≤ path.rate r z.re * (513 / 512) := by
      have hre := geometry.vertical_real_speed sign p r z hr hzdom
      have him := geometry.angular_speed sign p r z hr hzdom
      have hpos := hrate_pos r (hwindow_room z.re hx)
      have herr := herrorNear z.re hx64
      have hsub := norm_fderiv_I_sub_mul_I (hlog_at r) hre him
      have htri : ‖fderiv ℝ (B.logarithm r) z Complex.I‖ ≤
          ‖fderiv ℝ (B.logarithm r) z Complex.I - Complex.I * (path.rate r z.re : ℂ)‖ +
            ‖Complex.I * (path.rate r z.re : ℂ)‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (fderiv ℝ (B.logarithm r) z Complex.I -
            Complex.I * (path.rate r z.re : ℂ)) (Complex.I * (path.rate r z.re : ℂ))
      have hbase : ‖Complex.I * (path.rate r z.re : ℂ)‖ = path.rate r z.re := by
        simp [norm_mul, Complex.norm_I, Complex.norm_real, abs_of_pos hpos]
      rw [hbase] at htri
      have herrsum : ‖fderiv ℝ (B.logarithm r) z Complex.I -
          Complex.I * (path.rate r z.re : ℂ)‖ ≤
          geometry.error.value z.re * path.rate r z.re +
            geometry.error.value z.re * path.rate r z.re := by
        linarith [hsub, hre, him]
      have hpair : geometry.error.value z.re * path.rate r z.re +
          geometry.error.value z.re * path.rate r z.re ≤
          (2 / 1024) * path.rate r z.re := by
        have h2 : geometry.error.value z.re + geometry.error.value z.re ≤ 2 / 1024 := by
          linarith
        calc geometry.error.value z.re * path.rate r z.re +
              geometry.error.value z.re * path.rate r z.re
            = (geometry.error.value z.re + geometry.error.value z.re) * path.rate r z.re := by
                ring
          _ ≤ (2 / 1024) * path.rate r z.re :=
              mul_le_mul_of_nonneg_right h2 hpos.le
      have hmain : ‖fderiv ℝ (B.logarithm r) z Complex.I‖ ≤
          path.rate r z.re + (2 / 1024) * path.rate r z.re := by
        linarith [htri, herrsum, hpair]
      have hcoe : path.rate r z.re + (2 / 1024) * path.rate r z.re =
          path.rate r z.re * (513 / 512) := by ring
      linarith [hmain, hcoe]
    have hown_pd : ‖pathDefect (B.logarithm p) z‖ ≤ Λ / 32 := by
      have hZ := (hZ_bounds p le_rfl hx hzdom).1
      have hmul := hpd_mul p le_rfl
      have hZpos : 0 < ‖B.scale p z‖ := by
        have := Real.exp_pos (path.referenceLog p u - 1 / 512)
        linarith
      have hdiv : ‖pathDefect (B.logarithm p) z‖ ≤ δ / ‖B.scale p z‖ :=
        (le_div_iff₀ hZpos).2 hmul
      have hδle : δ ≤ Real.exp f0 * Λ / (64 * N) := by
        rw [le_div_iff₀ (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hN1))]
        linarith [hδN]
      have hexp_le : δ / ‖B.scale p z‖ ≤ Λ / 32 := by
        have hstep1 : δ / ‖B.scale p z‖ ≤
            (Real.exp f0 * Λ / (64 * N)) / Real.exp (f0 - 1 / 512) := by
          gcongr
        have hstep2 : (Real.exp f0 * Λ / (64 * N)) / Real.exp (f0 - 1 / 512) =
            Λ * Real.exp (1 / 512) / (64 * N) := by
          rw [Real.exp_sub]
          field_simp [Real.exp_ne_zero f0, (Real.exp_pos (1 / 512)).ne', hΛpos.ne',
            (by linarith : (N : ℝ) ≠ 0)]
        have hstep3 : Λ * Real.exp (1 / 512) / (64 * N) ≤ Λ * (512 / 511) / 64 := by
          have hNinv : (1 : ℝ) / N ≤ 1 := by
            rw [one_div_le (by linarith) (by norm_num)]
            linarith
          have hleft : Λ * Real.exp (1 / 512) / (64 * N) =
              (Λ / 64) * Real.exp (1 / 512) * (1 / N) := by ring_nf
          have hright : (Λ / 64) * (512 / 511) * 1 = Λ * (512 / 511) / 64 := by ring_nf
          calc Λ * Real.exp (1 / 512) / (64 * N)
              = (Λ / 64) * Real.exp (1 / 512) * (1 / N) := hleft
            _ ≤ (Λ / 64) * (512 / 511) * (1 / N) := by
                gcongr
                exact exp_one_div_512_le
            _ ≤ (Λ / 64) * (512 / 511) * 1 := by
                gcongr
            _ = Λ * (512 / 511) / 64 := hright
        have hstep4 : Λ * (512 / 511) / 64 ≤ Λ / 32 := by
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
          nlinarith [hΛpos]
        linarith
      exact hdiv.trans hexp_le
    let L : ℂ := B.logarithm p z
    let g : ℂ := inverseLogPower K L
    let Φ : ℂ := 1 - g + (K : ℂ) * g / L
    let later := Finset.univ.filter (fun i : Fin m => p < i)
    have hg : ‖g‖ ≤ 1 / 16 :=
      norm_inverseLogPower_le (by linarith) hRep
    have hLnorm : (16 : ℝ) ≤ ‖L‖ := hRep.trans (Complex.re_le_norm L)
    have hKg : ‖(K : ℂ) * g / L‖ ≤ 1 / 64 := by
      have hKn : ‖(K : ℂ)‖ ≤ 4 := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ K)]
        linarith
      have hinv : ‖L‖⁻¹ ≤ 1 / 16 := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < ‖L‖)]
        linarith
      have heq : ‖(K : ℂ) * g / L‖ = ‖(K : ℂ)‖ * ‖g‖ * ‖L‖⁻¹ := by
        rw [norm_div, norm_mul, div_eq_mul_inv]
      rw [heq]
      calc ‖(K : ℂ)‖ * ‖g‖ * ‖L‖⁻¹
          ≤ 4 * (1 / 16) * (1 / 16) := by gcongr
        _ = 1 / 64 := by norm_num
    have hΦsub : ‖Φ - 1‖ ≤ 5 / 64 := by
      have hsub : Φ - 1 = -g + (K : ℂ) * g / L := by
        dsimp [Φ]
        ring
      rw [hsub]
      have hle : ‖-g + (K : ℂ) * g / L‖ ≤ ‖-g‖ + ‖(K : ℂ) * g / L‖ :=
        norm_add_le (-g) ((K : ℂ) * g / L)
      rw [norm_neg] at hle
      have hnum : (1 / 16 : ℝ) + 1 / 64 = 5 / 64 := by norm_num
      linarith [hle, hg, hKg, hnum]
    have hΦ : ‖Φ‖ ≤ 9 / 8 := by
      calc ‖Φ‖ = ‖(1 : ℂ) + (Φ - 1)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖Φ - 1‖ := norm_add_le _ _
        _ ≤ 1 + 5 / 64 := by simp [hΦsub]
        _ ≤ 9 / 8 := by norm_num
    have hformula (v : ℂ) :
        fderiv ℝ (B.barrier p W K) z v =
          (B.scale p z * fderiv ℝ (B.logarithm p) z v) * Φ -
            (W : ℂ) * ∑ i ∈ later,
              B.scale i z * fderiv ℝ (B.logarithm i) z v := by
      simpa [B, W, K, L, g, Φ, later] using
        fderiv_barrier_apply geometry hzdom (by linarith : 0 < L.re)
    have hsplit (v : ℂ) :
        ‖fderiv ℝ (B.barrier p W K) z v‖ ≤
          ‖B.scale p z‖ * ‖fderiv ℝ (B.logarithm p) z v‖ * ‖Φ‖ +
            |W| * ∑ i ∈ later, ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z v‖ := by
      rw [hformula v]
      have hsum : ‖∑ i ∈ later, B.scale i z * fderiv ℝ (B.logarithm i) z v‖ ≤
          ∑ i ∈ later, ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z v‖ := by
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        simp [norm_mul]
      calc ‖(B.scale p z * fderiv ℝ (B.logarithm p) z v) * Φ -
            (W : ℂ) * ∑ i ∈ later, B.scale i z * fderiv ℝ (B.logarithm i) z v‖
          ≤ ‖(B.scale p z * fderiv ℝ (B.logarithm p) z v) * Φ‖ +
              ‖(W : ℂ) * ∑ i ∈ later, B.scale i z * fderiv ℝ (B.logarithm i) z v‖ :=
            norm_sub_le _ _
        _ = ‖B.scale p z‖ * ‖fderiv ℝ (B.logarithm p) z v‖ * ‖Φ‖ +
              |W| * ‖∑ i ∈ later, B.scale i z * fderiv ℝ (B.logarithm i) z v‖ := by
            simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
        _ ≤ ‖B.scale p z‖ * ‖fderiv ℝ (B.logarithm p) z v‖ * ‖Φ‖ +
              |W| * ∑ i ∈ later, ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z v‖ := by
            gcongr
    have hownZ : ‖B.scale p z‖ ≤ Real.exp (f0 + 1 / 512) := (hZ_bounds p le_rfl hx hzdom).2
    have hvert_own : ‖fderiv ℝ (B.logarithm p) z Complex.I‖ ≤ 2 * Λ * (513 / 512) := by
      have hle := hvert p le_rfl
      have hrate := hrate_le p le_rfl z.re hx
      have hpos := hrate_pos p (hwindow_room z.re hx)
      nlinarith
    have hown_one : ‖fderiv ℝ (B.logarithm p) z (1 : ℂ)‖ ≤
        2 * Λ * (513 / 512) + Λ / 32 := by
      rw [fderiv_one_eq_defect (hlog_at p)]
      have htri := norm_add_le (-Complex.I * fderiv ℝ (B.logarithm p) z Complex.I)
        (Complex.I * pathDefect (B.logarithm p) z)
      have hrot : ‖-Complex.I * fderiv ℝ (B.logarithm p) z Complex.I‖ =
          ‖fderiv ℝ (B.logarithm p) z Complex.I‖ := by
        simp [norm_mul, Complex.norm_I, norm_neg]
      have hdef : ‖Complex.I * pathDefect (B.logarithm p) z‖ =
          ‖pathDefect (B.logarithm p) z‖ := by
        simp [norm_mul, Complex.norm_I]
      linarith [htri, hvert_own, hown_pd]
    let tail : ℝ :=
      Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (2 * Λ * (513 / 512))
    have htail_nonneg : 0 ≤ tail := by
      dsimp [tail]
      positivity
    have hterm_vert (i : Fin m) (hi : i ∈ later) :
        ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z Complex.I‖ ≤ tail := by
      have hlt : p < i := (Finset.mem_filter.mp hi).2
      have hspd := hvert i hlt.le
      have hrate := hrate_le i hlt.le z.re hx
      have hpos := hrate_pos i (hwindow_room z.re hx)
      have hZi := (hZ_bounds i hlt.le hx hzdom).2
      have hfi : path.referenceLog i u + 1 / 512 ≤ f0 - (512 : ℝ) * N + 1 / 512 := by
        have hgap_i := hgapN i hlt
        linarith
      have hZle : ‖B.scale i z‖ ≤ Real.exp (f0 - (512 : ℝ) * N + 1 / 512) :=
        hZi.trans (Real.exp_le_exp.mpr hfi)
      have hspd_le : ‖fderiv ℝ (B.logarithm i) z Complex.I‖ ≤ 2 * Λ * (513 / 512) := by
        nlinarith
      dsimp [tail]
      nlinarith [norm_nonneg (B.scale i z), hZle, hspd_le]
    have hterm_one (i : Fin m) (hi : i ∈ later) :
        ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z (1 : ℂ)‖ ≤ tail + δ := by
      have hlt : p < i := (Finset.mem_filter.mp hi).2
      have hsplit_one : ‖fderiv ℝ (B.logarithm i) z (1 : ℂ)‖ ≤
          ‖fderiv ℝ (B.logarithm i) z Complex.I‖ + ‖pathDefect (B.logarithm i) z‖ := by
        rw [fderiv_one_eq_defect (hlog_at i)]
        have htri := norm_add_le (-Complex.I * fderiv ℝ (B.logarithm i) z Complex.I)
          (Complex.I * pathDefect (B.logarithm i) z)
        have hrot : ‖-Complex.I * fderiv ℝ (B.logarithm i) z Complex.I‖ =
            ‖fderiv ℝ (B.logarithm i) z Complex.I‖ := by
          simp [norm_mul, Complex.norm_I, norm_neg]
        have hdef : ‖Complex.I * pathDefect (B.logarithm i) z‖ =
            ‖pathDefect (B.logarithm i) z‖ := by
          simp [norm_mul, Complex.norm_I]
        linarith [htri, hrot, hdef]
      have hprod : ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z (1 : ℂ)‖ ≤
          ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z Complex.I‖ +
            ‖B.scale i z‖ * ‖pathDefect (B.logarithm i) z‖ :=
        (mul_le_mul_of_nonneg_left hsplit_one (norm_nonneg _)).trans_eq (mul_add _ _ _)
      have hdef_le : ‖B.scale i z‖ * ‖pathDefect (B.logarithm i) z‖ ≤ δ := by
        rw [mul_comm]
        exact hpd_mul i hlt.le
      exact hprod.trans (add_le_add (hterm_vert i hi) hdef_le)
    have hsum_vert : ∑ i ∈ later,
        ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z Complex.I‖ ≤
          (later.card : ℝ) * tail := by
      calc ∑ i ∈ later, ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z Complex.I‖
          ≤ ∑ i ∈ later, tail := Finset.sum_le_sum hterm_vert
        _ = (later.card : ℝ) * tail := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_one : ∑ i ∈ later,
        ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z (1 : ℂ)‖ ≤
          (later.card : ℝ) * tail + (later.card : ℝ) * δ := by
      calc ∑ i ∈ later, ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z (1 : ℂ)‖
          ≤ ∑ i ∈ later, (tail + δ) := Finset.sum_le_sum hterm_one
        _ = (later.card : ℝ) * tail + (later.card : ℝ) * δ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_add]
    have hWcard : W * (later.card : ℝ) ≤ N := by
      have hcardm : later.card ≤ m := by
        simpa [Fintype.card_fin] using Finset.card_le_univ later
      have hcardR : (later.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcardm
      have hstep1 : W * (later.card : ℝ) ≤ |Q.sideWeight| * (m : ℝ) :=
        mul_le_mul hWabs hcardR (by exact_mod_cast Nat.zero_le later.card) (abs_nonneg _)
      calc W * (later.card : ℝ)
          ≤ |Q.sideWeight| * (m : ℝ) := hstep1
        _ ≤ (|Q.sideWeight| + 1) * ((m : ℝ) + 1) := by
            nlinarith [abs_nonneg Q.sideWeight]
        _ = N := rfl
    have htailS : N * tail =
        S * (N * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 512 - 1) * (513 / 256)) := by
      have hexp : Real.exp (f0 - (512 : ℝ) * N + 1 / 512) =
          Real.exp (f0 + 1) * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 512 - 1) := by
        have hsum : f0 - (512 : ℝ) * N + 1 / 512 =
            (f0 + 1) + (-(512 : ℝ) * N) + (1 / 512 - 1) := by ring
        rw [hsum, Real.exp_add, Real.exp_add]
      have hcoe : (2 : ℝ) * (513 / 512) = 513 / 256 := by norm_num
      dsimp [tail, S]
      rw [hexp]
      calc N * (Real.exp (f0 + 1) * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 512 - 1) *
              (2 * Λ * (513 / 512)))
          = Real.exp (f0 + 1) * Λ * (N * Real.exp (-(512 : ℝ) * N) *
              Real.exp (1 / 512 - 1) * (2 * (513 / 512))) := by ring
        _ = Real.exp (f0 + 1) * Λ * (N * Real.exp (-(512 : ℝ) * N) *
              Real.exp (1 / 512 - 1) * (513 / 256)) := by rw [hcoe]
    have hδS : N * δ ≤ S / 128 := by
      have hdiv : N * δ ≤ Real.exp f0 * Λ / 64 := by
        rw [le_div_iff₀ (by norm_num)]
        linarith [hδN]
      have hcmp : Real.exp f0 * Λ / 64 ≤ S / 128 := by
        have hexp1 : Real.exp (f0 + 1) = Real.exp f0 * Real.exp 1 := by
          rw [Real.exp_add]
        have htwo : (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
        have hclear : Real.exp f0 * Λ * 128 ≤ S * 64 := by
          simp only [S, hexp1]
          have hmul : (128 : ℝ) ≤ Real.exp 1 * 64 := by
            have h64 : (2 : ℝ) * 64 ≤ Real.exp 1 * 64 :=
              mul_le_mul_of_nonneg_right htwo (by norm_num)
            norm_num at h64
            exact h64
          have hpos : 0 ≤ Real.exp f0 * Λ := mul_nonneg (Real.exp_pos f0).le hΛpos.le
          calc Real.exp f0 * Λ * 128
              ≤ (Real.exp f0 * Λ) * (Real.exp 1 * 64) :=
                mul_le_mul_of_nonneg_left hmul hpos
            _ = Real.exp f0 * Real.exp 1 * Λ * 64 := by ring
        exact (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr hclear
      exact hdiv.trans hcmp
    have hlater_pair : N * tail + (N * tail + N * δ) ≤ S / 64 := by
      have hratio : N * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 512 - 1) * (513 / 128) ≤
          1 / 128 := later_both_small hN1
      have htwo : 2 * (N * tail) = S * (N * Real.exp (-(512 : ℝ) * N) *
          Real.exp (1 / 512 - 1) * (513 / 128)) := by
        have hcoe : (2 : ℝ) * (513 / 256) = 513 / 128 := by norm_num
        calc 2 * (N * tail)
            = 2 * (S * (N * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 512 - 1) * (513 / 256))) := by
              rw [htailS]
          _ = S * (N * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 512 - 1) *
              (2 * (513 / 256))) := by ring
          _ = S * (N * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 512 - 1) * (513 / 128)) := by
              rw [hcoe]
      have hspeed : 2 * (N * tail) ≤ S / 128 := by
        rw [htwo]
        have hnn : 0 ≤ S := hSpos.le
        have : N * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 512 - 1) * (513 / 128) ≤ 1 / 128 :=
          hratio
        nlinarith
      linarith [hspeed, hδS]
    have hleadV : ‖B.scale p z‖ * ‖fderiv ℝ (B.logarithm p) z Complex.I‖ * ‖Φ‖ ≤
        S * ((4617 / 2048) * Real.exp (1 / 512 - 1)) := by
      have hmul : ‖B.scale p z‖ * ‖fderiv ℝ (B.logarithm p) z Complex.I‖ * ‖Φ‖ ≤
          Real.exp (f0 + 1 / 512) * (2 * Λ * (513 / 512)) * (9 / 8) := by
        have hab := mul_le_mul hownZ hvert_own (norm_nonneg _) (Real.exp_pos _).le
        have hspeed_nonneg : 0 ≤ 2 * Λ * (513 / 512) := by positivity
        exact mul_le_mul hab hΦ (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le hspeed_nonneg)
      have hcoe : (2 : ℝ) * (513 / 512) * (9 / 8) = 4617 / 2048 := by norm_num
      have hid : Real.exp (f0 + 1 / 512) * (2 * Λ * (513 / 512)) * (9 / 8) =
          S * ((4617 / 2048) * Real.exp (1 / 512 - 1)) := by
        have hexp : Real.exp (f0 + 1 / 512) =
            Real.exp (f0 + 1) * Real.exp (1 / 512 - 1) := by
          have hsum : f0 + 1 / 512 = (f0 + 1) + (1 / 512 - 1) := by ring
          rw [hsum, Real.exp_add]
        calc Real.exp (f0 + 1 / 512) * (2 * Λ * (513 / 512)) * (9 / 8)
            = Real.exp (f0 + 1 / 512) * Λ * ((2 : ℝ) * (513 / 512) * (9 / 8)) := by ring
          _ = Real.exp (f0 + 1 / 512) * Λ * (4617 / 2048) := by rw [hcoe]
          _ = S * ((4617 / 2048) * Real.exp (1 / 512 - 1)) := by
              rw [hexp]
              simp only [S]
              ring
      exact hmul.trans (le_of_eq hid)
    have hleadH : ‖B.scale p z‖ * ‖fderiv ℝ (B.logarithm p) z (1 : ℂ)‖ * ‖Φ‖ ≤
        S * ((4689 / 2048) * Real.exp (1 / 512 - 1)) := by
      have hmul : ‖B.scale p z‖ * ‖fderiv ℝ (B.logarithm p) z (1 : ℂ)‖ * ‖Φ‖ ≤
          Real.exp (f0 + 1 / 512) * (2 * Λ * (513 / 512) + Λ / 32) * (9 / 8) := by
        have hown_nonneg : 0 ≤ 2 * Λ * (513 / 512) + Λ / 32 := by positivity
        have hab := mul_le_mul hownZ hown_one (norm_nonneg _) (Real.exp_pos _).le
        exact mul_le_mul hab hΦ (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le hown_nonneg)
      have hcoe : (2 : ℝ) * (513 / 512) * (9 / 8) + (1 / 32) * (9 / 8) = 4689 / 2048 := by
        norm_num
      have hid : Real.exp (f0 + 1 / 512) * (2 * Λ * (513 / 512) + Λ / 32) * (9 / 8) =
          S * ((4689 / 2048) * Real.exp (1 / 512 - 1)) := by
        have hexp : Real.exp (f0 + 1 / 512) =
            Real.exp (f0 + 1) * Real.exp (1 / 512 - 1) := by
          have hsum : f0 + 1 / 512 = (f0 + 1) + (1 / 512 - 1) := by ring
          rw [hsum, Real.exp_add]
        calc Real.exp (f0 + 1 / 512) * (2 * Λ * (513 / 512) + Λ / 32) * (9 / 8)
            = Real.exp (f0 + 1 / 512) * Λ *
                ((2 : ℝ) * (513 / 512) * (9 / 8) + (1 / 32) * (9 / 8)) := by ring
          _ = Real.exp (f0 + 1 / 512) * Λ * (4689 / 2048) := by rw [hcoe]
          _ = S * ((4689 / 2048) * Real.exp (1 / 512 - 1)) := by
              rw [hexp]
              simp only [S]
              ring
      exact hmul.trans (le_of_eq hid)
    have hsum_lead : (4617 / 2048 : ℝ) + 4689 / 2048 = 9306 / 2048 := by norm_num
    have hvert_bar := hsplit Complex.I
    have hhoriz_bar := hsplit (1 : ℂ)
    have hlaterV : |W| * ∑ i ∈ later,
        ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z Complex.I‖ ≤ N * tail := by
      have hsum := hsum_vert
      have hnn : 0 ≤ tail := htail_nonneg
      calc |W| * ∑ i ∈ later, ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z Complex.I‖
          ≤ |W| * ((later.card : ℝ) * tail) := by gcongr
        _ = (W * (later.card : ℝ)) * tail := by
            rw [abs_of_nonneg hW0]
            ring
        _ ≤ N * tail := by
            exact mul_le_mul_of_nonneg_right hWcard htail_nonneg
    have hlaterH : |W| * ∑ i ∈ later,
        ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z (1 : ℂ)‖ ≤ N * tail + N * δ := by
      calc |W| * ∑ i ∈ later, ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z (1 : ℂ)‖
          ≤ |W| * ((later.card : ℝ) * tail + (later.card : ℝ) * δ) := by gcongr
        _ = (W * (later.card : ℝ)) * tail + (W * (later.card : ℝ)) * δ := by
            rw [abs_of_nonneg hW0]
            ring
        _ ≤ N * tail + N * δ := by
            have hδnn : 0 ≤ δ := hδ0
            exact add_le_add (mul_le_mul_of_nonneg_right hWcard htail_nonneg)
              (mul_le_mul_of_nonneg_right hWcard hδnn)
    have htotal : ‖fderiv ℝ (B.barrier p W K) z (1 : ℂ)‖ +
        ‖fderiv ℝ (B.barrier p W K) z Complex.I‖ ≤
        S * ((9306 / 2048) * Real.exp (1 / 512 - 1) + 1 / 64) := by
      have hV : ‖fderiv ℝ (B.barrier p W K) z Complex.I‖ ≤
          S * ((4617 / 2048) * Real.exp (1 / 512 - 1)) + N * tail := by
        linarith [hvert_bar, hleadV, hlaterV]
      have hH : ‖fderiv ℝ (B.barrier p W K) z (1 : ℂ)‖ ≤
          S * ((4689 / 2048) * Real.exp (1 / 512 - 1)) + N * tail + N * δ := by
        linarith [hhoriz_bar, hleadH, hlaterH]
      have hpair : N * tail + N * tail + N * δ ≤ S / 64 := by
        linarith [hlater_pair]
      calc ‖fderiv ℝ (B.barrier p W K) z (1 : ℂ)‖ +
            ‖fderiv ℝ (B.barrier p W K) z Complex.I‖
          ≤ (S * ((4689 / 2048) * Real.exp (1 / 512 - 1)) + N * tail + N * δ) +
              (S * ((4617 / 2048) * Real.exp (1 / 512 - 1)) + N * tail) := by
            gcongr
        _ = S * (((4689 / 2048) + 4617 / 2048) * Real.exp (1 / 512 - 1)) +
              (N * tail + N * tail + N * δ) := by ring
        _ ≤ S * ((9306 / 2048) * Real.exp (1 / 512 - 1)) + S / 64 := by
            have hcoe : (4689 / 2048 : ℝ) + 4617 / 2048 = 9306 / 2048 := by
              rw [add_comm]
              exact hsum_lead
            rw [hcoe]
            linarith [hpair]
        _ = S * ((9306 / 2048) * Real.exp (1 / 512 - 1) + 1 / 64) := by ring
    have hfactor : (9306 / 2048 : ℝ) * Real.exp (1 / 512 - 1) + 1 / 64 ≤ 2 := hlead_room
    have hSnn : 0 ≤ S := hSpos.le
    nlinarith
  have h2Sρ : 2 * S * ρ = β / 2 := by
    simp only [ρ]
    field_simp [hSpos.ne']
    ring
  have hside_abs (x : ℝ) (hx : room.start < x) :
      |(B.barrier p W K (atHeight sign x (room.side x))).re| ≤ geometry.error.value x := by
    have hmem : atHeight sign x (room.side x) ∈ room.domain := by
      rw [atHeight_mem_band_iff]
      have horder := room.ordered x hx
      have hsw := room.side_positive x hx
      have hc := room.collar_positive x hx
      exact ⟨hx, by linarith, by linarith⟩
    have happ := geometry.side_approximation sign p (atHeight sign x (room.side x)) hmem
    have heq := geometry.side_equation sign p x hx
    have hre : |(B.barrier p W K (atHeight sign x (room.side x))).re| ≤
        ‖B.barrier p W K (atHeight sign x (room.side x)) -
          geometry.sideDefining sign p (atHeight sign x (room.side x))‖ := by
      calc |(B.barrier p W K (atHeight sign x (room.side x))).re|
          = |(B.barrier p W K (atHeight sign x (room.side x))).re -
              (geometry.sideDefining sign p (atHeight sign x (room.side x))).re| := by
            rw [heq, sub_zero]
        _ = |((B.barrier p W K (atHeight sign x (room.side x))) -
              geometry.sideDefining sign p (atHeight sign x (room.side x))).re| := by
            simp [Complex.sub_re]
        _ ≤ ‖(B.barrier p W K (atHeight sign x (room.side x))) -
              geometry.sideDefining sign p (atHeight sign x (room.side x))‖ :=
            Complex.abs_re_le_norm _
    exact hre.trans (by simpa [B, W, K, atHeight_re, norm_sub_rev] using happ)
  have hslice (y : ℝ) (hy : y ∈ Ioo (room.good u) (room.side u)) :
      atHeight sign u y ∈ room.domain ∧
        atHeight sign u y ∈ coupledInterior geometry sign p p ∧
        atHeight sign u y ∈ coupledDomain (rootClippedGeometry geometry) sign p := by
    have hstart : geometry.commonStart < u := by linarith [hstart_margin]
    have hcol : 0 < room.collarWidth u := room.collar_positive u hu_room
    have hlow : room.good u - room.collarWidth u < y := by linarith [hy.1]
    have hsidey : y < room.side u := hy.2
    have hmem := mem_pure_outer_of_collar_side (z := atHeight sign u y) geometry sign p
      (by simpa [atHeight_re] using hstart)
      (by simpa [atHeight_re, signedHeight_atHeight] using hlow)
      (by simpa [atHeight_re, signedHeight_atHeight] using hsidey)
    have hclip := mem_rootClipped_coupledDomain_of_nonneg_below_outer_side
      (z := atHeight sign u y) geometry sign p
      (by simpa [atHeight_re] using hstart) hmem.2.2.le
      (by simpa [atHeight_re, signedHeight_atHeight] using hsidey)
    exact ⟨hmem.1, hmem.2.1, hclip⟩
  have hD_has (y : ℝ) (hy : y ∈ Ioo (room.good u) (room.side u)) :
      HasDerivAt (fun t => (B.barrier p W K (atHeight sign u t)).re)
        (lateralSign sign *
          (fderiv ℝ (B.barrier p W K) (atHeight sign u y) Complex.I).re) y := by
    let z := atHeight sign u y
    obtain ⟨hzdom, -, -⟩ := hslice y hy
    have hRe : 0 < (B.logarithm p z).re := by
      have hclose := abs_le.mp (hRe_close p le_rfl
        (by simpa [z, atHeight_re] using (hΛinv_nonneg)) hzdom)
      linarith [hlog]
    have hatt : HasDerivAt (fun t => atHeight sign u t)
        ((lateralSign sign : ℂ) * Complex.I) y := by
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x := y))
      simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
        (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (u : ℂ)
    have hbar := (differentiableAt_barrier geometry hzdom hRe).hasFDerivAt
    have hcomp := hbar.comp_hasDerivAt y hatt
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcomp
    have hsmul : fderiv ℝ (B.barrier p W K) z ((lateralSign sign : ℂ) * Complex.I) =
        lateralSign sign • fderiv ℝ (B.barrier p W K) z Complex.I := by
      have hmul : (lateralSign sign : ℂ) * Complex.I = lateralSign sign • Complex.I := by
        simp [Algebra.smul_def, smul_eq_mul]
      rw [hmul]
      exact (fderiv ℝ (B.barrier p W K) z).map_smul (lateralSign sign) Complex.I
    have hre_eq : (fderiv ℝ (B.barrier p W K) z ((lateralSign sign : ℂ) * Complex.I)).re =
        lateralSign sign * (fderiv ℝ (B.barrier p W K) z Complex.I).re := by
      rw [hsmul]
      simp [Complex.re_ofReal_mul]
    have hfun : (fun t => (B.barrier p W K (atHeight sign u t)).re) =
        (⇑Complex.reCLM ∘ fun w => B.barrier p W K w) ∘ atHeight sign u := by
      funext t
      rfl
    rw [hfun]
    simpa [B, W, K, z, hre_eq, ContinuousLinearMap.comp_apply] using! hre
  have hvert_neg (y : ℝ) (hy : y ∈ Ioo (room.good u) (room.side u)) :
      lateralSign sign *
        (fderiv ℝ (B.barrier p W K) (atHeight sign u y) Complex.I).re ≤
          -Λ * ‖B.scale p (atHeight sign u y)‖ / 4 := by
    let z := atHeight sign u y
    obtain ⟨hzdom, hint, hclip⟩ := hslice y hy
    let L : ℂ := B.logarithm p z
    let Z : ℂ := B.scale p z
    let g0 : ℂ := inverseLogPower K L
    let Φ : ℂ := 1 - g0 + (K : ℂ) * g0 / L
    let later := Finset.univ.filter (fun i : Fin m => p < i)
    let E : ℂ := fderiv ℝ (B.logarithm p) z Complex.I - Complex.I * (Λ : ℂ)
    have hRe : (16 : ℝ) ≤ L.re := by
      have hclose := abs_le.mp (hRe_close p le_rfl
        (by simpa [z, atHeight_re] using (hΛinv_nonneg)) hzdom)
      linarith [hlog]
    have hE : ‖E‖ ≤ Λ / 512 := by
      have hre := geometry.vertical_real_speed sign p p z le_rfl hzdom
      have him := geometry.angular_speed sign p p z le_rfl hzdom
      have hsub := norm_fderiv_I_sub_mul_I
        (band_logarithm_differentiableAt geometry hzdom p) hre him
      have herru := herrorNear u (by norm_num)
      simp only [z, atHeight_re, Λ] at hre him hsub
      nlinarith
    have hg : ‖g0‖ ≤ 1 / 16 := norm_inverseLogPower_le (by linarith) hRe
    have hLnorm : (16 : ℝ) ≤ ‖L‖ := hRe.trans (Complex.re_le_norm L)
    have hKg : ‖(K : ℂ) * g0 / L‖ ≤ 1 / 64 := by
      have hKn : ‖(K : ℂ)‖ ≤ 4 := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ K)]
        linarith
      have hinv : ‖L‖⁻¹ ≤ 1 / 16 := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < ‖L‖)]
        linarith
      have heq : ‖(K : ℂ) * g0 / L‖ = ‖(K : ℂ)‖ * ‖g0‖ * ‖L‖⁻¹ := by
        rw [norm_div, norm_mul, div_eq_mul_inv]
      rw [heq]
      calc ‖(K : ℂ)‖ * ‖g0‖ * ‖L‖⁻¹
          ≤ 4 * (1 / 16) * (1 / 16) := by gcongr
        _ = 1 / 64 := by norm_num
    have hΦsub : ‖Φ - 1‖ ≤ 5 / 64 := by
      have hsub : Φ - 1 = -g0 + (K : ℂ) * g0 / L := by
        dsimp [Φ]
        ring
      rw [hsub]
      have hle : ‖-g0 + (K : ℂ) * g0 / L‖ ≤ ‖-g0‖ + ‖(K : ℂ) * g0 / L‖ :=
        norm_add_le (-g0) ((K : ℂ) * g0 / L)
      rw [norm_neg] at hle
      have hnum : (1 / 16 : ℝ) + 1 / 64 = 5 / 64 := by norm_num
      linarith [hle, hg, hKg, hnum]
    have hΦ : ‖Φ‖ ≤ 9 / 8 := by
      calc ‖Φ‖ = ‖(1 : ℂ) + (Φ - 1)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖Φ - 1‖ := norm_add_le _ _
        _ ≤ 1 + 5 / 64 := by simp [hΦsub]
        _ ≤ 9 / 8 := by norm_num
    have hupper : y < room.upper u := by
      have horder := room.ordered u hu_room
      have hsw := room.side_positive u hu_room
      linarith [hy.2]
    have herr1 : geometry.error.value u < 1 := by
      have herru := herrorNear u (by norm_num)
      linarith
    have himhalf := signed_scale_im_ge_half_norm_of_ge_good geometry hu_room
      (⟨hy.1.le, hupper⟩ : y ∈ Ico (room.good u) (room.upper u)) herr1 hrate
    have hZpos : 0 < ‖Z‖ := by
      have hlowZ := (hZ_bounds p le_rfl
        (by simpa [z, atHeight_re] using (hΛinv_nonneg)) hzdom).1
      have hexp := Real.exp_pos (f0 - 1 / 512)
      linarith
    have hlead_re : (((Λ : ℂ) * Complex.I * Z).re) = -Λ * Z.im := by
      have hI : (Complex.I * Z).re = -Z.im := Complex.I_mul_re Z
      have hmul := Complex.re_ofReal_mul Λ (Complex.I * Z)
      simpa [mul_assoc, hI] using hmul
    have hform : fderiv ℝ (B.barrier p W K) z Complex.I =
        (Z * fderiv ℝ (B.logarithm p) z Complex.I) * Φ -
          (W : ℂ) * ∑ i ∈ later, B.scale i z * fderiv ℝ (B.logarithm i) z Complex.I := by
      simpa [z, B, W, K, L, Z, g0, Φ, later] using
        fderiv_barrier_apply geometry hzdom (by linarith : 0 < L.re)
    have hEL : fderiv ℝ (B.logarithm p) z Complex.I = Complex.I * (Λ : ℂ) + E := by
      simp [E, add_sub_cancel]
    have hdecomp : fderiv ℝ (B.barrier p W K) z Complex.I =
        ((Λ : ℂ) * Complex.I * Z) + ((Λ : ℂ) * Complex.I * Z) * (Φ - 1) +
          (Z * E) * Φ -
          (W : ℂ) * ∑ i ∈ later, B.scale i z * fderiv ℝ (B.logarithm i) z Complex.I := by
      rw [hform, hEL]
      ring
    have hlater : ‖(W : ℂ) * ∑ i ∈ later,
        B.scale i z * fderiv ℝ (B.logarithm i) z Complex.I‖ ≤ Λ * ‖Z‖ / 32 := by
      have hterm (i : Fin m) (hi : i ∈ later) :
          ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z Complex.I‖ ≤
            Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512)) := by
        have hlt : p < i := (Finset.mem_filter.mp hi).2
        have hre_b := geometry.vertical_real_speed sign p i z hlt.le hzdom
        have him_b := geometry.angular_speed sign p i z hlt.le hzdom
        have hsub := norm_fderiv_I_sub_mul_I
          (band_logarithm_differentiableAt geometry hzdom i) hre_b him_b
        have hpos := hrate_pos i hu_room
        have herru := herrorNear u (by norm_num)
        have htri : ‖fderiv ℝ (B.logarithm i) z Complex.I‖ ≤
            ‖fderiv ℝ (B.logarithm i) z Complex.I - Complex.I * (path.rate i u : ℂ)‖ +
              ‖Complex.I * (path.rate i u : ℂ)‖ := by
          simpa [sub_add_cancel] using norm_add_le
            (fderiv ℝ (B.logarithm i) z Complex.I - Complex.I * (path.rate i u : ℂ))
            (Complex.I * (path.rate i u : ℂ))
        have hbase : ‖Complex.I * (path.rate i u : ℂ)‖ = path.rate i u := by
          simp [norm_mul, Complex.norm_I, Complex.norm_real, abs_of_pos hpos, z, atHeight_re]
        have hspd : ‖fderiv ℝ (B.logarithm i) z Complex.I‖ ≤
            path.rate i u * (513 / 512) := by
          simp only [z, atHeight_re] at hre_b him_b hsub htri
          rw [hbase] at htri
          have herrsum : ‖fderiv ℝ (B.logarithm i) z Complex.I -
              Complex.I * (path.rate i u : ℂ)‖ ≤
              geometry.error.value u * path.rate i u +
                geometry.error.value u * path.rate i u := by
            linarith [hsub, hre_b, him_b]
          have hpair : geometry.error.value u * path.rate i u +
              geometry.error.value u * path.rate i u ≤
              (2 / 1024) * path.rate i u := by
            have h2 : geometry.error.value u + geometry.error.value u ≤ 2 / 1024 := by
              linarith [herru]
            calc geometry.error.value u * path.rate i u +
                  geometry.error.value u * path.rate i u
                = (geometry.error.value u + geometry.error.value u) * path.rate i u := by ring
              _ ≤ (2 / 1024) * path.rate i u :=
                  mul_le_mul_of_nonneg_right h2 hpos.le
          have hmain : ‖fderiv ℝ (B.logarithm i) z Complex.I‖ ≤
              path.rate i u + (2 / 1024) * path.rate i u := by
            linarith [htri, herrsum, hpair]
          have hcoe : path.rate i u + (2 / 1024) * path.rate i u =
              path.rate i u * (513 / 512) := by ring
          linarith [hmain, hcoe]
        have hrate_i : path.rate i u ≤ Λ := hrate_at_u i hlt.le
        have hZi := (hZ_bounds i hlt.le
          (by simpa [z, atHeight_re] using (hΛinv_nonneg)) hzdom).2
        have hfi : path.referenceLog i u + 1 / 512 ≤ f0 - (512 : ℝ) * N + 1 / 512 := by
          linarith [hgapN i hlt]
        have hZle : ‖B.scale i z‖ ≤ Real.exp (f0 - (512 : ℝ) * N + 1 / 512) :=
          hZi.trans (Real.exp_le_exp.mpr hfi)
        have hspdΛ : ‖fderiv ℝ (B.logarithm i) z Complex.I‖ ≤ Λ * (513 / 512) := by
          nlinarith
        nlinarith [norm_nonneg (B.scale i z)]
      have hsum : ‖∑ i ∈ later, B.scale i z * fderiv ℝ (B.logarithm i) z Complex.I‖ ≤
          ∑ i ∈ later, ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z Complex.I‖ := by
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        simp [norm_mul]
      have hcard : W * (later.card : ℝ) ≤ N := by
        have hcardm : later.card ≤ m := by
          simpa [Fintype.card_fin] using Finset.card_le_univ later
        have hcardR : (later.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcardm
        have hstep1 : W * (later.card : ℝ) ≤ |Q.sideWeight| * (m : ℝ) :=
          mul_le_mul hWabs hcardR (by exact_mod_cast Nat.zero_le later.card) (abs_nonneg _)
        calc W * (later.card : ℝ)
            ≤ |Q.sideWeight| * (m : ℝ) := hstep1
          _ ≤ (|Q.sideWeight| + 1) * ((m : ℝ) + 1) := by
              nlinarith [abs_nonneg Q.sideWeight]
          _ = N := rfl
      have hsum_le : ∑ i ∈ later, ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z Complex.I‖ ≤
          (later.card : ℝ) * (Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512))) := by
        calc ∑ i ∈ later, ‖B.scale i z‖ * ‖fderiv ℝ (B.logarithm i) z Complex.I‖
            ≤ ∑ i ∈ later, Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512)) :=
              Finset.sum_le_sum hterm
          _ = (later.card : ℝ) *
              (Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hWsum : ‖(W : ℂ) * ∑ i ∈ later,
          B.scale i z * fderiv ℝ (B.logarithm i) z Complex.I‖ ≤
          N * Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512)) := by
        calc ‖(W : ℂ) * ∑ i ∈ later, B.scale i z * fderiv ℝ (B.logarithm i) z Complex.I‖
            = |W| * ‖∑ i ∈ later, B.scale i z * fderiv ℝ (B.logarithm i) z Complex.I‖ := by
              simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
          _ ≤ W * ((later.card : ℝ) *
              (Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512)))) := by
              rw [abs_of_nonneg hW0]
              exact mul_le_mul_of_nonneg_left (hsum.trans hsum_le) hW0
          _ = (W * (later.card : ℝ)) *
              (Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512))) := by ring
          _ ≤ N * (Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512))) := by
              exact mul_le_mul_of_nonneg_right hcard
                (mul_nonneg (Real.exp_pos _).le (mul_nonneg hΛpos.le (by norm_num)))
          _ = N * Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512)) := by ring
      have hZlow := (hZ_bounds p le_rfl
        (by simpa [z, atHeight_re] using (hΛinv_nonneg)) hzdom).1
      have hexp_le : Real.exp (f0 - (512 : ℝ) * N + 1 / 512) ≤
          ‖Z‖ * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 256) := by
        have hexp : Real.exp (f0 - (512 : ℝ) * N + 1 / 512) =
            Real.exp (f0 - 1 / 512) * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 256) := by
          have hsum : f0 - (512 : ℝ) * N + 1 / 512 =
              (f0 - 1 / 512) + (-(512 : ℝ) * N) + (1 / 256) := by ring
          rw [hsum, Real.exp_add, Real.exp_add]
        rw [hexp]
        gcongr
      have hratio := later_vertical_ratio_small hN1
      have hbound : N * Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512)) ≤
          Λ * ‖Z‖ / 32 := by
        calc N * Real.exp (f0 - (512 : ℝ) * N + 1 / 512) * (Λ * (513 / 512))
            ≤ N * (‖Z‖ * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 256)) *
                (Λ * (513 / 512)) := by gcongr
          _ = Λ * ‖Z‖ * (N * Real.exp (-(512 : ℝ) * N) * Real.exp (1 / 256) *
                (513 / 512)) := by ring
          _ ≤ Λ * ‖Z‖ * (1 / 32) := by gcongr
          _ = Λ * ‖Z‖ / 32 := by ring
      exact hWsum.trans hbound
    have hsabs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
    have hcross : ‖((Λ : ℂ) * Complex.I * Z) * (Φ - 1)‖ ≤ Λ * ‖Z‖ * (5 / 64) := by
      calc ‖((Λ : ℂ) * Complex.I * Z) * (Φ - 1)‖
          = |Λ| * ‖Z‖ * ‖Φ - 1‖ := by
            simp [norm_mul, Complex.norm_I, Complex.norm_real, abs_of_pos hΛpos]
        _ ≤ Λ * ‖Z‖ * (5 / 64) := by
            gcongr
            · exact le_of_eq (abs_of_pos hΛpos)
    have herr : ‖(Z * E) * Φ‖ ≤ Λ * ‖Z‖ * (9 / 4096) := by
      calc ‖(Z * E) * Φ‖ = ‖Z‖ * ‖E‖ * ‖Φ‖ := by simp [norm_mul]
        _ ≤ ‖Z‖ * (Λ / 512) * (9 / 8) := by gcongr
        _ = Λ * ‖Z‖ * (9 / 4096) := by ring
    let laterVec : ℂ := (W : ℂ) * ∑ i ∈ later,
      B.scale i z * fderiv ℝ (B.logarithm i) z Complex.I
    have hX : fderiv ℝ (B.barrier p W K) z Complex.I =
        (Λ : ℂ) * Complex.I * Z + ((Λ : ℂ) * Complex.I * Z) * (Φ - 1) +
          (Z * E) * Φ - laterVec := by
      simpa [laterVec] using hdecomp
    have hre_split : lateralSign sign * (fderiv ℝ (B.barrier p W K) z Complex.I).re =
        lateralSign sign * ((Λ : ℂ) * Complex.I * Z).re +
          lateralSign sign * (((Λ : ℂ) * Complex.I * Z) * (Φ - 1)).re +
          lateralSign sign * ((Z * E) * Φ).re -
          lateralSign sign * laterVec.re := by
      rw [hX]
      simp [Complex.add_re, Complex.sub_re]
      ring
    have hlead_signed : lateralSign sign * ((Λ : ℂ) * Complex.I * Z).re =
        -Λ * (lateralSign sign * Z.im) := by
      rw [hlead_re]
      ring
    have himge : ‖Z‖ / 2 ≤ lateralSign sign * Z.im := by
      simpa [Z, z] using himhalf
    have hcross_re : |lateralSign sign * (((Λ : ℂ) * Complex.I * Z) * (Φ - 1)).re| ≤
        Λ * ‖Z‖ * (5 / 64) := by
      rw [abs_mul, hsabs, one_mul]
      exact (Complex.abs_re_le_norm _).trans hcross
    have herr_re : |lateralSign sign * ((Z * E) * Φ).re| ≤ Λ * ‖Z‖ * (9 / 4096) := by
      rw [abs_mul, hsabs, one_mul]
      exact (Complex.abs_re_le_norm _).trans herr
    have hlater_re : |lateralSign sign * laterVec.re| ≤ Λ * ‖Z‖ / 32 := by
      rw [abs_mul, hsabs, one_mul]
      exact (Complex.abs_re_le_norm _).trans (by simpa [laterVec] using hlater)
    have hmargin := sign_drop_margin
    have hneg : lateralSign sign * (fderiv ℝ (B.barrier p W K) z Complex.I).re ≤
        -Λ * ‖Z‖ * (1 / 2 - 5 / 64 - 1 / 32 - 9 / 4096) := by
      have hdrop : -Λ * (lateralSign sign * Z.im) ≤ -Λ * ‖Z‖ / 2 := by
        nlinarith
      calc lateralSign sign * (fderiv ℝ (B.barrier p W K) z Complex.I).re
          = -Λ * (lateralSign sign * Z.im) +
              lateralSign sign * (((Λ : ℂ) * Complex.I * Z) * (Φ - 1)).re +
              lateralSign sign * ((Z * E) * Φ).re -
              lateralSign sign * laterVec.re := by rw [hre_split, hlead_signed]
        _ ≤ -Λ * ‖Z‖ / 2 + Λ * ‖Z‖ * (5 / 64) + Λ * ‖Z‖ * (9 / 4096) +
              Λ * ‖Z‖ / 32 := by
            linarith [hdrop, abs_le.mp hcross_re, abs_le.mp herr_re, abs_le.mp hlater_re]
        _ = -Λ * ‖Z‖ * (1 / 2 - 5 / 64 - 1 / 32 - 9 / 4096) := by ring
    have hquarter : -Λ * ‖Z‖ * (1 / 2 - 5 / 64 - 1 / 32 - 9 / 4096) ≤
        -Λ * ‖Z‖ / 4 := by
      nlinarith
    exact hneg.trans hquarter
  have hD_neg (y : ℝ) (hy : y ∈ Ioo (room.good u) (room.side u)) :
      deriv (fun t => (B.barrier p W K (atHeight sign u t)).re) y < 0 := by
    rw [(hD_has y hy).deriv]
    have hle := hvert_neg y hy
    have hZpos : 0 < ‖B.scale p (atHeight sign u y)‖ := by
      obtain ⟨hzdom, -, -⟩ := hslice y hy
      have hlowZ := (hZ_bounds p le_rfl
        (by simpa [atHeight_re] using (hΛinv_nonneg)) hzdom).1
      linarith [Real.exp_pos (f0 - 1 / 512)]
    nlinarith [hΛpos]
  have hD_abs (y : ℝ) (hy : y ∈ Ioo (room.good u) (room.side u)) :
      |deriv (fun t => (B.barrier p W K (atHeight sign u t)).re) y| ≤ 2 * S := by
    rw [(hD_has y hy).deriv]
    obtain ⟨-, hint, hclip⟩ := hslice y hy
    have hx0 : |(atHeight sign u y).re - u| ≤ 1 / (2048 * Λ) := by
      simpa [atHeight_re] using (hΛinv_nonneg)
    have hop := hpure (atHeight sign u y) hx0 hint hclip
    have hsabs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
    have habs : |lateralSign sign *
        (fderiv ℝ (B.barrier p W K) (atHeight sign u y) Complex.I).re| ≤
        ‖fderiv ℝ (B.barrier p W K) (atHeight sign u y) Complex.I‖ := by
      rw [abs_mul, hsabs, one_mul]
      exact Complex.abs_re_le_norm _
    exact habs.trans ((le_add_of_nonneg_left
      (norm_nonneg (fderiv ℝ (B.barrier p W K) (atHeight sign u y) (1 : ℂ)))).trans hop)
  let Dfun : ℝ → ℝ := fun y => (B.barrier p W K (atHeight sign u y)).re
  have hD_cont : ContinuousOn Dfun (Icc v (room.side u)) := by
    intro y hy
    have hyopen : y ∈ Ioo (room.good u) (room.upper u) := by
      have horder := room.ordered u hu_room
      have hsw := room.side_positive u hu_room
      exact ⟨by linarith [hv.1, hy.1], by linarith [hy.2]⟩
    have hmem : atHeight sign u y ∈ room.domain := by
      rw [atHeight_mem_band_iff]
      have horder := room.ordered u hu_room
      exact ⟨hu_room, by
        have hc := room.collar_positive u hu_room
        linarith only [horder.1, hyopen.1, hc], hyopen.2⟩
    have hRe : 0 < (B.logarithm p (atHeight sign u y)).re := by
      have hclose := abs_le.mp (hRe_close p le_rfl
        (by simpa [atHeight_re] using (hΛinv_nonneg)) hmem)
      linarith [hlog]
    have hatt : HasDerivAt (fun t => atHeight sign u t)
        ((lateralSign sign : ℂ) * Complex.I) y := by
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x := y))
      simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
        (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (u : ℂ)
    have hcontC := ((differentiableAt_barrier geometry hmem hRe).hasFDerivAt.comp_hasDerivAt y
      hatt).continuousAt
    exact (Complex.continuous_re.continuousAt.comp hcontC).continuousWithinAt
  have hD_diff : DifferentiableOn ℝ Dfun (Ioo v (room.side u)) := by
    intro y hy
    have hy' : y ∈ Ioo (room.good u) (room.side u) := ⟨by linarith [hv.1, hy.1], hy.2⟩
    exact (hD_has y hy').differentiableAt.differentiableWithinAt
  have hanti : StrictAntiOn Dfun (Icc v (room.side u)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hD_cont
      (fun y hy => by
        rw [interior_Icc] at hy
        exact hD_neg y ⟨by linarith [hv.1, hy.1], hy.2⟩)
  have hβpos : 0 < β := by
    by_contra hnot
    have hβeq : β = 0 := le_antisymm (le_of_not_gt hnot) hβ0
    have hDv : Dfun v = 0 := by simpa [Dfun, zV, β] using hβeq
    have hDside : Dfun (room.side u) = 0 := by
      have habs := hside_abs u hu_room
      have herru := herr u (by norm_num)
      have hzero : geometry.error.value u = 0 := by
        linarith only [geometry.error.nonnegative u, herru, hβeq]
      have : |Dfun (room.side u)| ≤ 0 := by simpa [Dfun, hzero] using habs
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    have hlt := hanti ⟨le_rfl, hv.2.le⟩ ⟨hv.2.le, le_rfl⟩ hv.2
    linarith
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hside_gap : (15 / 8) * ρ ≤ room.side u - v := by
    have hvlt : v < room.side u := hv.2
    have hcont_cc : ContinuousOn Dfun (Icc v (room.side u)) := hD_cont
    have hdiff_oo : DifferentiableOn ℝ Dfun (Ioo v (room.side u)) := hD_diff
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Dfun hvlt hcont_cc hdiff_oo
    have hc' : c ∈ Ioo (room.good u) (room.side u) := ⟨by linarith [hv.1, hc.1], hc.2⟩
    have hder_neg := hD_neg c hc'
    have hder_abs := hD_abs c hc'
    have hDside_le : Dfun (room.side u) ≤ β / 16 := by
      have habs := hside_abs u hu_room
      have herru := herr u (by norm_num)
      have herrle : geometry.error.value u ≤ β / 16 := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      have hle_abs : Dfun (room.side u) ≤ |Dfun (room.side u)| := le_abs_self _
      linarith
    have hdrop : 15 * β / 16 ≤ β - Dfun (room.side u) := by
      linarith
    have hslope_eq : Dfun (room.side u) - Dfun v = deriv Dfun c * (room.side u - v) := by
      rw [hslope]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hvlt.ne.symm)).symm
    have hDv : Dfun v = β := by simp [Dfun, zV, β]
    have hrise : β - Dfun (room.side u) = -deriv Dfun c * (room.side u - v) := by
      linarith only [hslope_eq, hDv]
    have hspeed : -deriv Dfun c ≤ 2 * S := by
      have habs : |deriv Dfun c| ≤ 2 * S := by simpa [Dfun] using hder_abs
      have hneg : deriv Dfun c < 0 := by simpa [Dfun] using hder_neg
      rw [abs_of_neg hneg] at habs
      exact habs
    have hprod : β - Dfun (room.side u) ≤ (2 * S) * (room.side u - v) := by
      rw [hrise]
      nlinarith
    have hquot : 15 * β / (32 * S) ≤ room.side u - v := by
      have h16 : 15 * β / 16 ≤ (2 * S) * (room.side u - v) := by linarith
      have hposS : 0 < 32 * S := by positivity
      rw [div_le_iff₀ hposS]
      nlinarith
    have hid : (15 / 8) * ρ = 15 * β / (32 * S) := by
      simp only [ρ]
      field_simp [hSpos.ne']
      ring
    linarith
  have hexp512 : (512 : ℝ) ≤ Real.exp f0 := by
    have h18 : Real.exp 18 ≤ Real.exp f0 := Real.exp_le_exp.mpr hlog
    have hpow : (2 : ℝ) ^ 18 ≤ Real.exp 18 := exp_eighteen_ge_two_pow
    have h512 : (512 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
    linarith
  have hρ_exp : ρ ≤ 1 / (4 * Real.exp f0 * Λ) := by
    have hβ2 : β ≤ 2 := hβle
    have hhalf : ρ ≤ 1 / (2 * S) := by
      have hle : β / (4 * S) ≤ 2 / (4 * S) := by gcongr
      have hid : 2 / (4 * S) = 1 / (2 * S) := by ring
      simpa [ρ, hid] using hle
    have hSexp : 2 * Real.exp f0 * Λ ≤ S := by
      have hexp1 : Real.exp (f0 + 1) = Real.exp f0 * Real.exp 1 := by rw [Real.exp_add]
      have htwo : (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
      simp only [S, hexp1]
      have hpos : 0 ≤ Real.exp f0 * Λ := mul_nonneg (Real.exp_pos f0).le hΛpos.le
      calc 2 * Real.exp f0 * Λ
          = (Real.exp f0 * Λ) * 2 := by ring
        _ ≤ (Real.exp f0 * Λ) * Real.exp 1 := mul_le_mul_of_nonneg_left htwo hpos
        _ = Real.exp f0 * Real.exp 1 * Λ := by ring
    have hden : 1 / (2 * S) ≤ 1 / (4 * Real.exp f0 * Λ) := by
      rw [one_div_le_one_div (mul_pos (by norm_num) hSpos)
        (mul_pos (mul_pos (by norm_num) (Real.exp_pos f0)) hΛpos)]
      nlinarith
    exact hhalf.trans hden
  have hρ_win : ρ ≤ 1 / (2048 * Λ) := by
    have hden : 1 / (4 * Real.exp f0 * Λ) ≤ 1 / (2048 * Λ) := by
      rw [one_div_le_one_div (mul_pos (mul_pos (by norm_num) (Real.exp_pos f0)) hΛpos)
        (mul_pos (by norm_num) hΛpos)]
      nlinarith [hexp512, hΛpos]
    exact hρ_exp.trans hden
  have hρ_half : ρ < 1 / 2 := lt_of_le_of_lt hρ_win hwindow_half
  exact (⟨hΛpos, hSpos, hβpos, hρpos, hρ_win, hρ_half, hub_margin, hu_room,
      hwindow_strip, hwindow_start, hwindow_room, hrate_pos, hrate_le, hRe_close,
      hpure, h2Sρ, hside_abs, hN1, hrate_diff, hinv_deriv, hrate_ge_own,
      hZ_bounds, hδN, hρ_exp⟩ : slicePrepProp Q i sign ub u v δ)

set_option maxHeartbeats 4000000 in
private lemma nonfinal_slice_good_deriv_le    {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) {i : ι} {sign : Bool} {ub u v t : ℝ}
    (hmargin : max (A.test i).geometry.commonStart ub + 1 / 2 ≤ u)
    (herrorNear : ∀ x : ℝ, |x - u| ≤ 1 / 64 → (A.test i).geometry.error.value x ≤ 1 / 1024)
    (hrate : 2 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (hspeed : 64 ≤ (A.test i).path.rate p u)
    (hlog : 18 ≤ (A.test i).path.referenceLog p u)
    (hgap : ∀ r : Fin m, p < r → 2 ^ 9 * (|Q.sideWeight| + 1) * (m + 1) ≤
      (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u)
    (hscaleLarge : 2 ^ 12 * (A.test i).geometry.constant * (A.test i).path.rate p u ≤
      (A.test i).geometry.epsilon p * Real.exp ((A.test i).path.referenceLog p u))
    {δ : ℝ}
    (hdefect : ∀ r : Fin m, p ≤ r → ∀ w : ℂ, |w.re - u| ≤ 1 / 64 →
      w ∈ coupledInterior (A.test i).geometry sign p p →
      w ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
      ‖pathDefect (((A.test i).geometry.determination sign p).scale r) w‖ ≤ δ)
    (hdefectSmall : 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) * δ ≤
      Real.exp ((A.test i).path.referenceLog p u) * (A.test i).path.rate p u)
    (hv : v ∈ Ioo (((A.test i).geometry.room sign p).good u)
      (((A.test i).geometry.room sign p).side u))
    (ht : t ∈ Icc (((A.test i).geometry.room sign p).good u) v)
    (hβle : (((A.test i).geometry.determination sign p).barrier p
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (atHeight sign u v)).re ≤ 2)
    (herr : ∀ x : ℝ, |x - u| ≤ 1 / 64 → 16 * (A.test i).geometry.error.value x ≤
      (((A.test i).geometry.determination sign p).barrier p
        (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (atHeight sign u v)).re)

    (hprep : slicePrepProp Q i sign ub u v δ)
    (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * (A.test i).path.rate p u)) :
    |deriv ((A.test i).geometry.room sign p).good x| ≤ 1 := by
  classical
  let geometry := (A.test i).geometry
  let path := (A.test i).path
  let room := geometry.room sign p
  let B := geometry.determination sign p
  let W := geometry.sideWeight
  let K := geometry.sidePower
  let Λ := path.rate p u
  let f0 := path.referenceLog p u
  let zV := atHeight sign u v
  let β := (B.barrier p W K zV).re
  let S := Real.exp (f0 + 1) * Λ
  let ρ := β / (4 * S)
  let N : ℝ := (|Q.sideWeight| + 1) * ((m : ℝ) + 1)
  obtain ⟨hΛpos, hSpos, hβpos, hρpos, hρ_win, hρ_half, hub_margin, hu_room,
      hwindow_strip, hwindow_start, hwindow_room, hrate_pos, hrate_le, hRe_close,
      hpure, h2Sρ, hside_abs, hN1, hrate_diff, hinv_deriv, hrate_ge_own,
      hZ_bounds, hδN, hρ_exp⟩ := hprep
  have hxroom : room.start < x := hwindow_room x hx
  have hxstart : geometry.commonStart < x := hwindow_start x hx
  have hdiff : DifferentiableAt ℝ room.good x :=
    ((room.smooth_good.differentiableOn (by simp)) x (Set.mem_Ioi.mpr hxroom)).differentiableAt
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hxroom))
  set γ' : ℝ := deriv room.good x
  have hγ : HasDerivAt room.good γ' x := hdiff.hasDerivAt
  let s : ℝ := lateralSign sign
  have hs2 : s * s = 1 := by cases sign <;> simp [s, lateralSign]
  let phase : ℝ → ℝ := fun t => s * ((B.logarithm p (atHeight sign t (room.good t))).im)
  let z0 : ℂ := atHeight sign x (room.good x)
  have hz0 : z0 ∈ room.domain := good_height_mem_band room hxroom
  have hlog0 : DifferentiableAt ℝ (B.logarithm p) z0 :=
    band_logarithm_differentiableAt geometry hz0 p
  have hcast : HasDerivAt (fun t => (room.good t : ℂ)) (γ' : ℂ) x := by
    have houter : HasDerivAt (fun z : ℝ => (z : ℂ)) (1 : ℂ) (room.good x) := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := room.good x))
    simpa [Algebra.smul_def, mul_one] using! (houter.scomp x hγ)
  have hheight : HasDerivAt (fun t => Complex.I * ((s : ℂ) * (room.good t : ℂ)))
      (Complex.I * ((s : ℂ) * (γ' : ℂ))) x :=
    (hcast.const_mul (s : ℂ)).const_mul Complex.I
  have hre : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
  have hatt : HasDerivAt (fun t => atHeight sign t (room.good t))
      (1 + Complex.I * ((s : ℂ) * (γ' : ℂ))) x := by
    have hfun : (fun t => atHeight sign t (room.good t)) =
        (fun t : ℝ => (t : ℂ)) + fun t : ℝ => Complex.I * ((s : ℂ) * (room.good t : ℂ)) := by
      funext t
      simp [atHeight, s]
    rw [hfun]
    simpa using! (hre.add hheight)
  have him : HasDerivAt (fun t => (B.logarithm p (atHeight sign t (room.good t))).im)
      (fderiv ℝ (fun w => (B.logarithm p w).im) z0
        (1 + Complex.I * ((s : ℂ) * (γ' : ℂ)))) x := by
    have houter : HasFDerivAt (fun w => (B.logarithm p w).im)
        (Complex.imCLM.comp (fderiv ℝ (B.logarithm p) z0)) z0 :=
      Complex.imCLM.hasFDerivAt.comp z0 hlog0.hasFDerivAt
    have hcomp := houter.comp_hasDerivAt x hatt
    have hfun : (fun t => (B.logarithm p (atHeight sign t (room.good t))).im) =
        (fun w => (B.logarithm p w).im) ∘ fun t => atHeight sign t (room.good t) := by
      funext t
      rfl
    rw [hfun, im_fderiv_apply hlog0]
    simpa [ContinuousLinearMap.comp_apply] using! hcomp
  have hphase : HasDerivAt phase
      (s * (fderiv ℝ (fun w => (B.logarithm p w).im) z0
        (1 + Complex.I * ((s : ℂ) * (γ' : ℂ))))) x :=
    him.const_mul s
  have hdir : 1 + Complex.I * ((s : ℂ) * (γ' : ℂ)) =
      (1 : ℂ) + (s * γ' : ℂ) * Complex.I := by ring
  have hsplit_im : (fderiv ℝ (B.logarithm p) z0 (1 + Complex.I * ((s : ℂ) * (γ' : ℂ)))).im =
      (fderiv ℝ (B.logarithm p) z0 (1 : ℂ)).im +
        (s * γ') * (fderiv ℝ (B.logarithm p) z0 Complex.I).im := by
    rw [hdir]
    have hsmul_eq : (s * γ' : ℂ) * Complex.I = (s * γ') • Complex.I := by
      simp [Algebra.smul_def]
    have happ :
        fderiv ℝ (B.logarithm p) z0 ((1 : ℂ) + (s * γ' : ℂ) * Complex.I) =
          fderiv ℝ (B.logarithm p) z0 (1 : ℂ) +
            (s * γ' : ℂ) * fderiv ℝ (B.logarithm p) z0 Complex.I := by
      rw [hsmul_eq, map_add, (fderiv ℝ (B.logarithm p) z0).map_smul (s * γ') Complex.I]
      simp [Algebra.smul_def]
    rw [happ, Complex.add_im, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
  have hθ_expand : s * (fderiv ℝ (fun w => (B.logarithm p w).im) z0
        (1 + Complex.I * ((s : ℂ) * (γ' : ℂ)))) =
      s * (fderiv ℝ (B.logarithm p) z0 (1 : ℂ)).im +
        γ' * (fderiv ℝ (B.logarithm p) z0 Complex.I).im := by
    rw [im_fderiv_apply hlog0, hsplit_im]
    have hsγ : s * (s * γ') = γ' := by
      calc s * (s * γ') = (s * s) * γ' := by ring
        _ = γ' := by rw [hs2, one_mul]
    calc s * ((fderiv ℝ (B.logarithm p) z0 (1 : ℂ)).im +
          (s * γ') * (fderiv ℝ (B.logarithm p) z0 Complex.I).im)
        = s * (fderiv ℝ (B.logarithm p) z0 (1 : ℂ)).im +
            (s * (s * γ')) * (fderiv ℝ (B.logarithm p) z0 Complex.I).im := by ring
      _ = s * (fderiv ℝ (B.logarithm p) z0 (1 : ℂ)).im +
            γ' * (fderiv ℝ (B.logarithm p) z0 Complex.I).im := by rw [hsγ]
  let H : ℝ := s * (fderiv ℝ (B.logarithm p) z0 (1 : ℂ)).im
  let V : ℝ := (fderiv ℝ (B.logarithm p) z0 Complex.I).im
  have hθ_HV : s * (fderiv ℝ (fun w => (B.logarithm p w).im) z0
        (1 + Complex.I * ((s : ℂ) * (γ' : ℂ)))) = H + γ' * V := by
    simpa [H, V] using hθ_expand
  have horder := room.ordered x hxroom
  have hcolpos := room.collar_positive x hxroom
  have hsidepos := room.side_positive x hxroom
  have hlow : room.good z0.re - room.collarWidth z0.re < signedHeight sign z0 := by
    have hlt : room.good x - room.collarWidth x < room.good x := by
      linarith only [hcolpos]
    simpa [z0, atHeight_re, signedHeight_atHeight] using hlt
  have hsidez : signedHeight sign z0 < room.side z0.re := by
    have hlt : room.good x < room.side x := by
      linarith only [horder.2.1, hcolpos, hsidepos]
    simpa [z0, atHeight_re, signedHeight_atHeight] using hlt
  have hstart0 : geometry.commonStart < z0.re := by simpa [z0, atHeight_re] using hxstart
  have hmem0 := mem_pure_outer_of_collar_side geometry sign p hstart0 hlow hsidez
  have hclip0 := mem_rootClipped_coupledDomain_of_nonneg_below_outer_side geometry sign p
    hstart0 hmem0.2.2.le hsidez
  have hpd0 : ‖pathDefect (B.logarithm p) z0‖ ≤ Λ / 32 := by
    have hx0 : |z0.re - u| ≤ 1 / (2048 * Λ) := by simpa [z0, atHeight_re] using hx
    have hZ := (hZ_bounds p le_rfl hx0 hz0).1
    have hchain := band_scale_defect geometry hz0 p
    have hpd_scale : ‖pathDefect (B.scale p) z0‖ ≤ δ :=
      hdefect p le_rfl z0 (hwindow_strip z0.re hx0) hmem0.2.1 hclip0
    have hmul : ‖pathDefect (B.logarithm p) z0‖ * ‖B.scale p z0‖ ≤ δ := by
      have hnorm : ‖B.scale p z0 * pathDefect (B.logarithm p) z0‖ ≤ δ := by
        rw [← hchain]
        exact hpd_scale
      rw [norm_mul, mul_comm] at hnorm
      exact hnorm
    have hZpos : 0 < ‖B.scale p z0‖ := by
      linarith [Real.exp_pos (path.referenceLog p u - 1 / 512)]
    have hdiv : ‖pathDefect (B.logarithm p) z0‖ ≤ δ / ‖B.scale p z0‖ :=
      (le_div_iff₀ hZpos).2 hmul
    have hδle : δ ≤ Real.exp f0 * Λ / (64 * N) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hN1))]
      linarith [hδN]
    have hexp_le : δ / ‖B.scale p z0‖ ≤ Λ / 32 := by
      have hstep1 : δ / ‖B.scale p z0‖ ≤
          (Real.exp f0 * Λ / (64 * N)) / Real.exp (f0 - 1 / 512) := by
        gcongr
      have hstep2 : (Real.exp f0 * Λ / (64 * N)) / Real.exp (f0 - 1 / 512) =
          Λ * Real.exp (1 / 512) / (64 * N) := by
        rw [Real.exp_sub]
        field_simp [Real.exp_ne_zero f0, (Real.exp_pos (1 / 512)).ne', hΛpos.ne',
          (by linarith : (N : ℝ) ≠ 0)]
      have hstep3 : Λ * Real.exp (1 / 512) / (64 * N) ≤ Λ * (512 / 511) / 64 := by
        have hNinv : (1 : ℝ) / N ≤ 1 := by
          rw [one_div_le (by linarith) (by norm_num)]
          linarith
        have hleft : Λ * Real.exp (1 / 512) / (64 * N) =
            (Λ / 64) * Real.exp (1 / 512) * (1 / N) := by ring_nf
        have hright : (Λ / 64) * (512 / 511) * 1 = Λ * (512 / 511) / 64 := by ring_nf
        calc Λ * Real.exp (1 / 512) / (64 * N)
            = (Λ / 64) * Real.exp (1 / 512) * (1 / N) := hleft
          _ ≤ (Λ / 64) * (512 / 511) * (1 / N) := by
              gcongr
              exact exp_one_div_512_le
          _ ≤ (Λ / 64) * (512 / 511) * 1 := by
              gcongr
          _ = Λ * (512 / 511) / 64 := hright
      have hstep4 : Λ * (512 / 511) / 64 ≤ Λ / 32 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith [hΛpos]
      linarith
    exact hdiv.trans hexp_le
  have hH_bound : |H| ≤ 17 * Λ / 512 := by
    have hre_b := geometry.vertical_real_speed sign p p z0 le_rfl hz0
    have him_one := im_fderiv_one hlog0
    have herrx := herrorNear x (hwindow_strip x hx)
    have hratex := hrate_le p le_rfl x hx
    have hre_le : |(fderiv ℝ (B.logarithm p) z0 Complex.I).re| ≤ Λ / 512 := by
      have hre_eq :
          fderiv ℝ (fun w => (B.logarithm p w).re) z0 Complex.I =
            (fderiv ℝ (B.logarithm p) z0 Complex.I).re :=
        re_fderiv_apply hlog0
      rw [← hre_eq]
      have hzre : z0.re = x := by simp [z0, atHeight_re]
      have hre_b' :
          |fderiv ℝ (fun w => (B.logarithm p w).re) z0 Complex.I| ≤
            geometry.error.value x * path.rate p x := by
        simpa [B, hzre] using hre_b
      have hbound : geometry.error.value x * path.rate p x ≤ Λ / 512 := by
        have hmul := mul_le_mul herrx hratex (hrate_pos p hxroom).le
          (by norm_num : (0 : ℝ) ≤ 1 / 1024)
        have heq : (1 / 1024) * (2 * Λ) = Λ / 512 := by ring
        exact hmul.trans_eq heq
      exact hre_b'.trans hbound
    have hpd_re : |(pathDefect (B.logarithm p) z0).re| ≤ Λ / 32 :=
      (Complex.abs_re_le_norm _).trans hpd0
    have hHdef : H = s * (-(fderiv ℝ (B.logarithm p) z0 Complex.I).re +
        (pathDefect (B.logarithm p) z0).re) := by
      simp only [H, him_one]
    have hsabs : |s| = 1 := by cases sign <;> simp [s, lateralSign]
    calc |H| = |-(fderiv ℝ (B.logarithm p) z0 Complex.I).re +
          (pathDefect (B.logarithm p) z0).re| := by
          rw [hHdef, abs_mul, hsabs, one_mul]
      _ ≤ |(fderiv ℝ (B.logarithm p) z0 Complex.I).re| +
            |(pathDefect (B.logarithm p) z0).re| := by
          simpa using abs_add_le (-(fderiv ℝ (B.logarithm p) z0 Complex.I).re)
            ((pathDefect (B.logarithm p) z0).re)
      _ ≤ Λ / 512 + Λ / 32 := by gcongr
      _ = 17 * Λ / 512 := by ring
  have hratex := hrate_ge_own x hx
  have herrx := herrorNear x (hwindow_strip x hx)
  have hVx : (5 / 6) * Λ * (1023 / 1024) ≤ V := by
    have him_b := geometry.angular_speed sign p p z0 le_rfl hz0
    have hzre : z0.re = x := by simp [z0, atHeight_re]
    have him_eq :
        (fderiv ℝ (B.logarithm p) z0 Complex.I).im =
          fderiv ℝ (fun w => (B.logarithm p w).im) z0 Complex.I :=
      (im_fderiv_apply hlog0).symm
    have him_b' :
        |(fderiv ℝ (B.logarithm p) z0 Complex.I).im - path.rate p x| ≤
          geometry.error.value x * path.rate p x := by
      have hrewritten :
          |fderiv ℝ (fun w => (B.logarithm p w).im) z0 Complex.I - path.rate p x| ≤
            geometry.error.value x * path.rate p x := by
        simpa [B, hzre] using him_b
      rwa [← him_eq] at hrewritten
    have him_ge : path.rate p x * (1 - geometry.error.value x) ≤
        (fderiv ℝ (B.logarithm p) z0 Complex.I).im := by
      have hsub := (abs_le.mp him_b').1
      have hrearr : path.rate p x - geometry.error.value x * path.rate p x ≤
          (fderiv ℝ (B.logarithm p) z0 Complex.I).im := by
        linarith only [hsub]
      have hfactor_eq : path.rate p x * (1 - geometry.error.value x) =
          path.rate p x - geometry.error.value x * path.rate p x := by ring
      rw [hfactor_eq]
      exact hrearr
    have hfactor : path.rate p x * (1023 / 1024) ≤
        path.rate p x * (1 - geometry.error.value x) := by
      have hdiff : (1023 : ℝ) / 1024 ≤ 1 - geometry.error.value x := by
        linarith only [herrx]
      exact mul_le_mul_of_nonneg_left hdiff (hrate_pos p hxroom).le
    have hfive : (5 / 6) * Λ * (1023 / 1024) ≤ path.rate p x * (1023 / 1024) :=
      mul_le_mul_of_nonneg_right hratex (by norm_num)
    exact (hfive.trans hfactor).trans him_ge
  have hphase_pos : 0 < phase x ∧ phase x < Real.pi / 2 := by
    have hph := geometry.good_phase sign p x hxroom
    simpa [phase, s, z0] using hph
  have hcos_eq : Real.cos (phase x) = geometry.epsilon p / path.rate p x := by
    have h := geometry.good_equation sign p x hxroom
    cases sign <;> simpa [phase, s, lateralSign, Real.cos_neg] using h
  have hcos_fun (t : ℝ) (ht : room.start < t) :
      Real.cos (phase t) = geometry.epsilon p / path.rate p t := by
    have h := geometry.good_equation sign p t ht
    cases sign <;> simpa [phase, s, lateralSign, Real.cos_neg] using h
  have hevent : (fun t => geometry.epsilon p / path.rate p t) =ᶠ[𝓝 x]
      (fun t => Real.cos (phase t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hxroom)] with t ht
    exact (hcos_fun t ht).symm
  have hεderiv : HasDerivAt (fun t => geometry.epsilon p / path.rate p t)
      (geometry.epsilon p * deriv (fun t => (path.rate p t)⁻¹) x) x := by
    have hratedef : path.rate p = deriv (path.referenceLog p) := by
      funext t
      simp [FreePath.rate]
    have hfun : (fun t => geometry.epsilon p / path.rate p t) =
        fun t => geometry.epsilon p * (deriv (path.referenceLog p) t)⁻¹ := by
      funext t
      rw [hratedef, div_eq_mul_inv]
    have hderiv_eq : deriv (fun t => (path.rate p t)⁻¹) x =
        deriv (fun t => (deriv (path.referenceLog p) t)⁻¹) x := by
      have hfun_inv : (fun t => (path.rate p t)⁻¹) =
          fun t => (deriv (path.referenceLog p) t)⁻¹ := by
        funext t
        rw [hratedef]
      rw [hfun_inv]
    rw [hfun, hderiv_eq]
    have hinv := ((hrate_diff p x).inv (hrate_pos p hxroom).ne').hasDerivAt
    simpa using! (hinv.const_mul (geometry.epsilon p))
  have hcos := (Real.hasDerivAt_cos (phase x)).comp x hphase
  have hsame := hcos.congr_of_eventuallyEq hevent
  have hmatch : geometry.epsilon p * deriv (fun t => (path.rate p t)⁻¹) x =
      -Real.sin (phase x) * (s * (fderiv ℝ (fun w => (B.logarithm p w).im) z0
        (1 + Complex.I * ((s : ℂ) * (γ' : ℂ))))) := by
    exact hεderiv.deriv.symm.trans hsame.deriv
  have hεle : geometry.epsilon p ≤ Λ / 2 := by linarith [hrate]
  have hinv_le : |deriv (fun t => (path.rate p t)⁻¹) x| ≤ 1 / 1024 :=
    (hinv_deriv p hxroom).trans herrx
  have hsin_pos : 0 < Real.sin (phase x) :=
    Real.sin_pos_of_pos_of_lt_pi hphase_pos.1 (by linarith [hphase_pos.2, Real.pi_pos])
  have hcos_nonneg : 0 ≤ Real.cos (phase x) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hphase_pos.1, Real.pi_pos], by linarith [hphase_pos.2]⟩
  have hcos_le : Real.cos (phase x) ≤ 3 / 5 := by
    rw [hcos_eq]
    have hposr := hrate_pos p hxroom
    rw [div_le_iff₀ hposr]
    nlinarith
  have hsin : (4 / 5 : ℝ) ≤ Real.sin (phase x) := by
    have hcos2 : (Real.cos (phase x)) ^ 2 ≤ (3 / 5 : ℝ) ^ 2 :=
      (sq_le_sq).mpr (by
        rw [abs_of_nonneg hcos_nonneg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
        exact hcos_le)
    have hsin2 : (4 / 5 : ℝ) ^ 2 ≤ (Real.sin (phase x)) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (phase x)]
    have habs := (sq_le_sq).mp hsin2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5), abs_of_pos hsin_pos] at habs
    exact habs
  have hθ_abs : |H + γ' * V| ≤ 5 * Λ / 8192 := by
    have hprod : |geometry.epsilon p * deriv (fun t => (path.rate p t)⁻¹) x| ≤
        geometry.epsilon p / 1024 := by
      rw [abs_mul]
      have hεnn : 0 ≤ geometry.epsilon p := (geometry.epsilon_positive p).le
      rw [abs_of_nonneg hεnn]
      exact (mul_le_mul_of_nonneg_left hinv_le hεnn).trans_eq
        (mul_one_div (geometry.epsilon p) (1024 : ℝ))
    have hsin_mul : |Real.sin (phase x) * (H + γ' * V)| ≤ geometry.epsilon p / 1024 := by
      rw [hmatch, hθ_HV] at hprod
      simpa [neg_mul, abs_neg] using hprod
    have hdiv : |H + γ' * V| ≤ (geometry.epsilon p / 1024) / Real.sin (phase x) := by
      have hpos_sin : 0 < Real.sin (phase x) := hsin_pos
      rw [abs_mul, abs_of_pos hpos_sin] at hsin_mul
      rw [le_div_iff₀ hpos_sin, mul_comm]
      exact hsin_mul
    have hfive : (geometry.epsilon p / 1024) / (4 / 5) = 5 * geometry.epsilon p / 4096 := by
      ring
    have hstep : |H + γ' * V| ≤ 5 * geometry.epsilon p / 4096 := by
      have hden : (geometry.epsilon p / 1024) / Real.sin (phase x) ≤
          (geometry.epsilon p / 1024) / (4 / 5) := by
        have hnum : 0 ≤ geometry.epsilon p / 1024 :=
          div_nonneg (geometry.epsilon_positive p).le (by norm_num)
        rw [div_le_div_iff₀ hsin_pos (by norm_num : (0 : ℝ) < 4 / 5)]
        exact mul_le_mul_of_nonneg_left hsin hnum
      exact (hdiv.trans hden).trans_eq hfive
    have hεΛ : 5 * geometry.epsilon p / 4096 ≤ 5 * Λ / 8192 := by
      have hhalf : 5 * geometry.epsilon p ≤ 5 * (Λ / 2) :=
        mul_le_mul_of_nonneg_left hεle (by norm_num)
      have hdivε : 5 * geometry.epsilon p / 4096 ≤ 5 * (Λ / 2) / 4096 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        exact mul_le_mul_of_nonneg_right hhalf (by norm_num)
      have heq : 5 * (Λ / 2) / 4096 = 5 * Λ / 8192 := by ring
      exact hdivε.trans_eq heq
    exact hstep.trans hεΛ
  have hVpos : 0 < V :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 6) hΛpos)
      (by norm_num : (0 : ℝ) < 1023 / 1024)) hVx
  have hγ_le : |γ'| ≤ (5 * Λ / 8192 + 17 * Λ / 512) / V := by
    have heq : γ' * V = (H + γ' * V) - H := by ring
    have habs : |γ' * V| ≤ |H + γ' * V| + |H| := by
      have hL : |γ' * V| = |(H + γ' * V) - H| := congrArg abs heq
      have htri := abs_sub_le (H + γ' * V) (0 : ℝ) H
      have hR : |(H + γ' * V) - 0| + |0 - H| = |H + γ' * V| + |H| := by
        rw [sub_zero, zero_sub, abs_neg]
      rw [hL]
      exact htri.trans_eq hR
    rw [abs_mul, abs_of_pos hVpos] at habs
    rw [le_div_iff₀ hVpos]
    have hsum : |H + γ' * V| + |H| ≤ 5 * Λ / 8192 + 17 * Λ / 512 := by
      linarith only [hθ_abs, hH_bound]
    exact habs.trans hsum
  have hnum : (5 : ℝ) / 8192 + 17 / 512 = 277 / 8192 := by norm_num
  have hdiv : ((277 : ℝ) / 8192) / (((5 : ℝ) / 6) * ((1023 : ℝ) / 1024)) =
      (1662 : ℝ) / 40920 := by norm_num
  have hratio : |γ'| ≤ 1662 / 40920 := by
    have hnumer : 5 * Λ / 8192 + 17 * Λ / 512 = Λ * (277 / 8192) := by
      rw [← hnum]
      ring
    have hden : (5 / 6) * Λ * (1023 / 1024) ≤ V := hVx
    have hquot : (5 * Λ / 8192 + 17 * Λ / 512) / V ≤
        (Λ * (277 / 8192)) / ((5 / 6) * Λ * (1023 / 1024)) := by
      rw [hnumer]
      have hnum_nn : 0 ≤ Λ * (277 / 8192) := by positivity
      have hden_pos : 0 < (5 / 6) * Λ * (1023 / 1024) := by positivity
      rw [div_le_div_iff₀ hVpos hden_pos]
      exact mul_le_mul_of_nonneg_left hden hnum_nn
    have hcancel : (Λ * (277 / 8192)) / ((5 / 6) * Λ * (1023 / 1024)) =
        (277 / 8192) / ((5 / 6) * (1023 / 1024)) := by
      have hrearr : (5 / 6) * Λ * (1023 / 1024) = Λ * ((5 / 6) * (1023 / 1024)) := by ring
      rw [hrearr]
      exact mul_div_mul_left _ _ hΛpos.ne'
    calc |γ'|
        ≤ (5 * Λ / 8192 + 17 * Λ / 512) / V := hγ_le
      _ ≤ (Λ * (277 / 8192)) / ((5 / 6) * Λ * (1023 / 1024)) := hquot
      _ = (277 / 8192) / ((5 / 6) * (1023 / 1024)) := hcancel
      _ = 1662 / 40920 := hdiv
  exact hratio.trans good_slope_factor

set_option maxHeartbeats 4000000 in
/-- A disk below the side around the slice points below a positive determination value. -/
theorem nonfinal_slice_closedBall_subset {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) {i : ι} {sign : Bool} {ub u v t : ℝ}
    (hmargin : max (A.test i).geometry.commonStart ub + 1 / 2 ≤ u)
    (herrorNear : ∀ x : ℝ, |x - u| ≤ 1 / 64 → (A.test i).geometry.error.value x ≤ 1 / 1024)
    (hrate : 2 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (hspeed : 64 ≤ (A.test i).path.rate p u)
    (hlog : 18 ≤ (A.test i).path.referenceLog p u)
    (hgap : ∀ r, p < r → 2 ^ 9 * (|Q.sideWeight| + 1) * (m + 1) ≤
      (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u)
    (hscaleLarge : 2 ^ 12 * (A.test i).geometry.constant * (A.test i).path.rate p u ≤
      (A.test i).geometry.epsilon p * Real.exp ((A.test i).path.referenceLog p u))
    {δ : ℝ}
    (hdefect : ∀ r : Fin m, p ≤ r → ∀ w : ℂ, |w.re - u| ≤ 1 / 64 →
      w ∈ coupledInterior (A.test i).geometry sign p p →
      w ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
      ‖pathDefect (((A.test i).geometry.determination sign p).scale r) w‖ ≤ δ)
    (hdefectSmall : 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) * δ ≤
      Real.exp ((A.test i).path.referenceLog p u) * (A.test i).path.rate p u)
    (hv : v ∈ Ioo (((A.test i).geometry.room sign p).good u)
      (((A.test i).geometry.room sign p).side u))
    (ht : t ∈ Icc (((A.test i).geometry.room sign p).good u) v)
    (hβle : (((A.test i).geometry.determination sign p).barrier p
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (atHeight sign u v)).re ≤ 2)
    (herr : ∀ x : ℝ, |x - u| ≤ 1 / 64 → 16 * (A.test i).geometry.error.value x ≤
      (((A.test i).geometry.determination sign p).barrier p
        (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (atHeight sign u v)).re) :
    0 < (((A.test i).geometry.determination sign p).barrier p
        (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (atHeight sign u v)).re ∧
      closedBall (atHeight sign u t)
        ((((A.test i).geometry.determination sign p).barrier p
          (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (atHeight sign u v)).re /
          (4 * (Real.exp ((A.test i).path.referenceLog p u + 1) *
            (A.test i).path.rate p u))) ⊆
        coupledDomain (rootClippedGeometry (A.test i).geometry) sign p ∩
          coupledInterior (A.test i).geometry sign p p ∩ {z : ℂ | ub < z.re} := by
  classical
  let geometry := (A.test i).geometry
  let path := (A.test i).path
  let room := geometry.room sign p
  let B := geometry.determination sign p
  let W := geometry.sideWeight
  let K := geometry.sidePower
  let Λ := path.rate p u
  let f0 := path.referenceLog p u
  let zV := atHeight sign u v
  let β := (B.barrier p W K zV).re
  let S := Real.exp (f0 + 1) * Λ
  let ρ := β / (4 * S)
  change 0 < β ∧ closedBall (atHeight sign u t) ρ ⊆
    coupledDomain (rootClippedGeometry geometry) sign p ∩
      coupledInterior geometry sign p p ∩ {z : ℂ | ub < z.re}
  have hprep := nonfinal_slice_prep Q hmargin herrorNear hrate hspeed hlog hgap hscaleLarge
    hdefect hdefectSmall hv ht hβle herr
  have hprepKeep := hprep
  obtain ⟨hΛpos, hSpos, hβpos, hρpos, hρ_win, hρ_half, hub_margin, hu_room,
      hwindow_strip, hwindow_start, hwindow_room, hrate_pos, hrate_le, hRe_close,
      hpure, h2Sρ, hside_abs, hN1, hrate_diff, hinv_deriv, hrate_ge_own,
      hZ_bounds, hδN, hρ_exp⟩ := hprepKeep
  have hgood_deriv_le (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) :
      |deriv room.good x| ≤ 1 :=
    nonfinal_slice_good_deriv_le Q hmargin herrorNear hrate hspeed hlog hgap hscaleLarge
      hdefect hdefectSmall hv ht hβle herr hprep x hx
  have hgood_close (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) :
      |room.good x - room.good u| ≤ |x - u| := by
    by_cases hxu : x = u
    · simp [hxu]
    · rcases lt_or_gt_of_ne hxu with hlt | hgt
      · have hcont : ContinuousOn room.good (Icc x u) :=
          room.continuous_good.continuousOn
        have hdiff : DifferentiableOn ℝ room.good (Ioo x u) := by
          intro c hc
          have hcwin : |c - u| ≤ 1 / (2048 * Λ) := by
            have habsx : |x - u| = u - x := by
              rw [abs_of_neg (by linarith : x - u < 0)]
              ring
            have hcle : |c - u| ≤ |x - u| := by
              rw [habsx, abs_le]
              constructor
              · linarith [hc.1]
              · linarith [hc.2, hlt]
            exact hcle.trans hx
          exact DifferentiableWithinAt.mono
            ((room.smooth_good.differentiableOn (by simp)) c
              (Set.mem_Ioi.mpr (hwindow_room c hcwin)))
            (fun y hy => (hwindow_room x hx).trans hy.1)
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope room.good hlt hcont hdiff
        have hcwin : |c - u| ≤ 1 / (2048 * Λ) := by
          have habsx : |x - u| = u - x := by
            rw [abs_of_neg (by linarith : x - u < 0)]
            ring
          have hcle : |c - u| ≤ |x - u| := by
            rw [habsx, abs_le]
            constructor
            · linarith [hc.1]
            · linarith [hc.2, hlt]
          exact hcle.trans hx
        have hder := hgood_deriv_le c hcwin
        have hmul : deriv room.good c * (u - x) = room.good u - room.good x := by
          rw [hslope]
          field_simp [sub_ne_zero.mpr hlt.ne]
        have habs : |room.good x - room.good u| = |deriv room.good c| * |x - u| := by
          rw [← abs_neg, neg_sub, ← hmul, abs_mul, abs_sub_comm]
        rw [habs]
        calc |deriv room.good c| * |x - u|
            ≤ 1 * |x - u| := mul_le_mul_of_nonneg_right hder (abs_nonneg _)
          _ = |x - u| := by ring
      · have hcont : ContinuousOn room.good (Icc u x) :=
          room.continuous_good.continuousOn
        have hdiff : DifferentiableOn ℝ room.good (Ioo u x) := by
          intro c hc
          have hcwin : |c - u| ≤ 1 / (2048 * Λ) := by
            have habsx : |x - u| = x - u := by
              rw [abs_of_pos (by linarith : 0 < x - u)]
            have hcle : |c - u| ≤ |x - u| := by
              rw [habsx, abs_le]
              constructor
              · linarith [hc.1, hgt]
              · linarith [hc.2]
            exact hcle.trans hx
          exact DifferentiableWithinAt.mono
            ((room.smooth_good.differentiableOn (by simp)) c
              (Set.mem_Ioi.mpr (hwindow_room c hcwin)))
            (fun y hy => hu_room.trans hy.1)
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope room.good hgt hcont hdiff
        have hcwin : |c - u| ≤ 1 / (2048 * Λ) := by
          have habsx : |x - u| = x - u := by
            rw [abs_of_pos (by linarith : 0 < x - u)]
          have hcle : |c - u| ≤ |x - u| := by
            rw [habsx, abs_le]
            constructor
            · linarith [hc.1, hgt]
            · linarith [hc.2]
          exact hcle.trans hx
        have hder := hgood_deriv_le c hcwin
        have hmul : deriv room.good c * (x - u) = room.good x - room.good u := by
          rw [hslope]
          field_simp [sub_ne_zero.mpr hgt.ne]
        have habs : |room.good x - room.good u| = |deriv room.good c| * |x - u| := by
          rw [← hmul, abs_mul]
        rw [habs]
        calc |deriv room.good c| * |x - u|
            ≤ 1 * |x - u| := mul_le_mul_of_nonneg_right hder (abs_nonneg _)
          _ = |x - u| := by ring
  have hscaleN : (4096 : ℝ) * geometry.constant * Λ ≤
      geometry.epsilon p * Real.exp f0 := by
    have h := hscaleLarge
    have hcoe : (4096 : ℝ) * geometry.constant * Λ =
        (2 : ℝ) ^ 12 * geometry.constant * Λ := by
      have h4096 : (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
      rw [h4096]
    rw [hcoe]
    exact h
  have hcollar_ge (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) :
      1024 / (Real.exp f0 * Λ) ≤ room.collarWidth x := by
    have hxroom := hwindow_room x hx
    have hlow := geometry.collar_width_lower sign p x hxroom
    have hratex := hrate_le p le_rfl x hx
    have hposx := hrate_pos p hxroom
    have hC := geometry.constant_positive
    have hε := geometry.epsilon_positive p
    have hsq : (path.rate p x) ^ 2 ≤ 4 * Λ ^ 2 := by nlinarith
    have hden : geometry.epsilon p / (geometry.constant * (path.rate p x) ^ 2) ≥
        geometry.epsilon p / (geometry.constant * (4 * Λ ^ 2)) := by
      refine div_le_div_of_nonneg_left hε.le ?_ ?_
      · positivity
      · gcongr
    have hnum : 1024 / (Real.exp f0 * Λ) ≤
        geometry.epsilon p / (geometry.constant * (4 * Λ ^ 2)) := by
      have hden1 : 0 < Real.exp f0 * Λ := mul_pos (Real.exp_pos f0) hΛpos
      have hden2 : 0 < geometry.constant * (4 * Λ ^ 2) :=
        mul_pos hC (mul_pos (by norm_num) (pow_pos hΛpos 2))
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith [hscaleN, hΛpos, hC, Real.exp_pos f0, hε]
    linarith
  have hcollar_ρ (x : ℝ) (hx : |x - u| ≤ 1 / (2048 * Λ)) :
      4096 * ρ ≤ room.collarWidth x := by
    have hge := hcollar_ge x hx
    have hcmp : 4096 * ρ ≤ 1024 / (Real.exp f0 * Λ) := by
      have hfour : 4096 * (1 / (4 * Real.exp f0 * Λ)) = 1024 / (Real.exp f0 * Λ) := by ring
      have hmul : 4096 * ρ ≤ 4096 * (1 / (4 * Real.exp f0 * Λ)) :=
        mul_le_mul_of_nonneg_left hρ_exp (by norm_num)
      linarith only [hmul, hfour]
    exact hcmp.trans hge
  refine ⟨hβpos, ?_⟩
  intro w hw
  have hwρ : ‖w - atHeight sign u t‖ ≤ ρ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hre_w : |w.re - u| ≤ ρ := by
    have habs : |(w - atHeight sign u t).re| ≤ ρ :=
      (Complex.abs_re_le_norm (w - atHeight sign u t)).trans hwρ
    simpa [Complex.sub_re, atHeight_re] using habs
  have hht_w : |signedHeight sign w - t| ≤ ρ := by
    have him : |w.im - (atHeight sign u t).im| ≤ ‖w - atHeight sign u t‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - atHeight sign u t)
    cases sign
    · have himρ := him.trans hwρ
      have hsign : lateralSign false = -1 := by simp [lateralSign]
      have him_at : (atHeight false u t).im = (-1) * t := by
        simpa [hsign] using atHeight_im false u t
      have hsh : signedHeight false w = (-1) * w.im := by
        simp [signedHeight, hsign]
      rw [him_at] at himρ
      rw [hsh]
      have hneg : (-1) * w.im - t = -(w.im - (-1) * t) := by ring
      rw [hneg, abs_neg]
      exact himρ
    · simpa [signedHeight, atHeight, lateralSign] using him.trans hwρ
  let wUp : ℂ := atHeight sign w.re (signedHeight sign w + (v - t))
  have hshift : wUp - zV = w - atHeight sign u t := by
    cases sign <;> apply Complex.ext <;>
      simp [wUp, zV, atHeight, signedHeight, lateralSign] <;> ring
  have hwUp : ‖wUp - zV‖ ≤ ρ := by simpa [hshift] using hwρ
  have hhUp_low : v - ρ ≤ signedHeight sign wUp := by
    have hlow : t - ρ ≤ signedHeight sign w := by linarith [abs_le.mp hht_w]
    have ht_le : t ≤ v := ht.2
    simp only [wUp, signedHeight_atHeight]
    linarith
  have hhUp_high : signedHeight sign wUp ≤ v + ρ := by
    have hhigh : signedHeight sign w ≤ t + ρ := by linarith [abs_le.mp hht_w]
    have ht_le : t ≤ v := ht.2
    simp only [wUp, signedHeight_atHeight]
    linarith
  let seg : ℝ → ℂ := fun ξ => zV + (ξ : ℂ) * (wUp - zV)
  have hseg_cont : Continuous seg := by continuity
  have hheight_aff (ξ : ℝ) : signedHeight sign (seg ξ) =
      (1 - ξ) * v + ξ * signedHeight sign wUp := by
    have haff : signedHeight sign (seg ξ) = v + ξ * (signedHeight sign wUp - v) := by
      cases sign <;> simp [seg, wUp, zV, signedHeight, atHeight, lateralSign] <;> ring
    rw [haff]
    ring
  have hre_aff (ξ : ℝ) : (seg ξ).re = (1 - ξ) * u + ξ * w.re := by
    cases sign <;> simp [seg, wUp, zV, atHeight, signedHeight, lateralSign] <;> ring
  let exit : Set ℝ := Icc (0 : ℝ) 1 ∩
    {ξ | room.side (seg ξ).re ≤ signedHeight sign (seg ξ)}
  have hexit_empty : exit = ∅ := by
    by_contra hne_set
    have hne : exit.Nonempty := Set.nonempty_iff_ne_empty.mpr hne_set
    have hclosed : IsClosed exit := by
      have hside_c : Continuous (fun ξ => room.side (seg ξ).re) :=
        room.continuous_side.comp (Complex.continuous_re.comp hseg_cont)
      have hht_c : Continuous (fun ξ => signedHeight sign (seg ξ)) := by
        cases sign <;> exact continuous_const.mul (Complex.continuous_im.comp hseg_cont)
      exact isClosed_Icc.inter (isClosed_le hside_c hht_c)
    have hbdd : BddBelow exit := ⟨0, fun ξ hξ => hξ.1.1⟩
    have hleast := hclosed.isLeast_csInf hne hbdd
    let ξ0 : ℝ := sInf exit
    have hξ0 : ξ0 ∈ exit := hleast.1
    have hleast_le : ∀ ξ ∈ exit, ξ0 ≤ ξ := hleast.2
    have hξ0_ge : 0 ≤ ξ0 := hξ0.1.1
    have hξ0_le : ξ0 ≤ 1 := hξ0.1.2
    have hnot0 : (0 : ℝ) ∉ exit := by
      intro h0
      have hheight0 : signedHeight sign (seg 0) = v := by
        simp [hheight_aff]
      have hside0 : room.side (seg 0).re = room.side u := by
        simp [hre_aff]
      have hside_le_v : room.side u ≤ v := by simpa [hheight0, hside0] using h0.2
      linarith only [hv.2, hside_le_v]
    have hξpos : 0 < ξ0 := lt_of_le_of_ne hξ0_ge (by
      intro h
      exact hnot0 (by simpa [h] using hξ0))
    let gξ : ℝ → ℝ := fun ξ => room.side (seg ξ).re - signedHeight sign (seg ξ)
    have hg_cont : Continuous gξ := by
      have hside_c : Continuous (fun ξ => room.side (seg ξ).re) :=
        room.continuous_side.comp (Complex.continuous_re.comp hseg_cont)
      have hht_c : Continuous (fun ξ => signedHeight sign (seg ξ)) := by
        cases sign <;> exact continuous_const.mul (Complex.continuous_im.comp hseg_cont)
      exact hside_c.sub hht_c
    have hg_le : gξ ξ0 ≤ 0 := by
      have hle : room.side (seg ξ0).re ≤ signedHeight sign (seg ξ0) :=
        Set.mem_setOf.mp hξ0.2
      simpa [gξ] using sub_nonpos.mpr hle
    have hg_eq : gξ ξ0 = 0 := by
      apply le_antisymm hg_le
      by_contra hgt
      have hlt : gξ ξ0 < 0 := lt_of_not_ge hgt
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
        (-gξ ξ0 / 2) (by linarith only [hlt])
      let ξ : ℝ := ξ0 - min (ξ0 / 2) (δ / 2)
      have hmin_pos : 0 < min (ξ0 / 2) (δ / 2) :=
        lt_min (by linarith only [hξpos]) (by linarith only [hδpos])
      have hξ_lt : ξ < ξ0 := by linarith only [hmin_pos]
      have hξ_pos : 0 < ξ := by
        have hmin_lt : min (ξ0 / 2) (δ / 2) ≤ ξ0 / 2 := min_le_left _ _
        linarith only [hmin_lt, hξpos]
      have hξ_le1 : ξ ≤ 1 := hξ_lt.le.trans hξ0_le
      have hdist : dist ξ ξ0 < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_lt)]
        have hgap : ξ0 - ξ = min (ξ0 / 2) (δ / 2) := by simp [ξ]
        linarith only [min_le_right (ξ0 / 2) (δ / 2), hgap, hδpos]
      have hgξ : |gξ ξ - gξ ξ0| < -gξ ξ0 / 2 := hδ hdist
      have hgneg : gξ ξ < 0 := by linarith only [abs_lt.mp hgξ, hlt]
      have hmem : ξ ∈ exit := ⟨⟨hξ_pos.le, hξ_le1⟩, by simpa [gξ] using (sub_nonpos.mpr (le_of_lt hgneg))⟩
      exact (not_le.mpr hξ_lt) (hleast_le ξ hmem)
    have hhit_height : signedHeight sign (seg ξ0) = room.side (seg ξ0).re := by
      linarith only [hg_eq]
    have hhit_re : |(seg ξ0).re - u| ≤ ρ := by
      have hre : (seg ξ0).re - u = ξ0 * (w.re - u) := by
        have := hre_aff ξ0
        linarith only [this]
      have habs : |(seg ξ0).re - u| = |ξ0| * |w.re - u| := by
        rw [hre, abs_mul]
      have hξabs : |ξ0| ≤ 1 := by
        rw [abs_of_nonneg hξ0_ge]
        exact hξ0_le
      calc |(seg ξ0).re - u| = |ξ0| * |w.re - u| := habs
        _ ≤ 1 * |w.re - u| := mul_le_mul_of_nonneg_right hξabs (abs_nonneg _)
        _ = |w.re - u| := by ring
        _ ≤ ρ := hre_w
    have hhit_win : |(seg ξ0).re - u| ≤ 1 / (2048 * Λ) := hhit_re.trans hρ_win
    have hDhit : |(B.barrier p W K (seg ξ0)).re| ≤ β / 16 := by
      have hside_pt : seg ξ0 = atHeight sign (seg ξ0).re (room.side (seg ξ0).re) := by
        rw [← hhit_height]
        exact (atHeight_signedHeight sign (seg ξ0)).symm
      have hxroom : room.start < (seg ξ0).re := hwindow_room _ hhit_win
      have habs := hside_abs (seg ξ0).re hxroom
      have herrle : geometry.error.value (seg ξ0).re ≤ β / 16 := by
        rw [le_div_iff₀ (by norm_num)]
        linarith only [herr (seg ξ0).re (hwindow_strip _ hhit_win)]
      rw [hside_pt]
      exact habs.trans herrle
    have hpure_seg (ξ : ℝ) (hξ : ξ ∈ Ioo 0 ξ0) :
        |deriv (fun t => (B.barrier p W K (seg t)).re) ξ| ≤ β / 2 := by
      have hξ01 : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ.1.le, hξ.2.le.trans hξ0_le⟩
      have hnot : ξ ∉ exit := by
        intro hmem
        exact (not_le.mpr hξ.2) (hleast_le ξ hmem)
      have hbelow : signedHeight sign (seg ξ) < room.side (seg ξ).re := by
        have hnot_le : ¬ room.side (seg ξ).re ≤ signedHeight sign (seg ξ) := by
          intro hle
          exact hnot ⟨hξ01, hle⟩
        exact lt_of_not_ge hnot_le
      have hht_low : v - ρ ≤ signedHeight sign (seg ξ) := by
        have haff := hheight_aff ξ
        have hξnn : 0 ≤ ξ := hξ01.1
        have hξle : ξ ≤ 1 := hξ01.2
        have hbase : (1 - ξ) * v + ξ * (v - ρ) ≤ signedHeight sign (seg ξ) := by
          rw [haff]
          have hmul : ξ * (v - ρ) ≤ ξ * signedHeight sign wUp :=
            mul_le_mul_of_nonneg_left hhUp_low hξnn
          linarith only [hmul]
        have hid : (1 - ξ) * v + ξ * (v - ρ) = v - ξ * ρ := by ring
        have hdrop : v - ρ ≤ v - ξ * ρ := by
          have hmul : ξ * ρ ≤ ρ := by
            simpa using mul_le_mul_of_nonneg_right hξle hρpos.le
          linarith only [hmul]
        linarith only [hbase, hid, hdrop]
      have hreξ : |(seg ξ).re - u| ≤ ρ := by
        have hre : (seg ξ).re - u = ξ * (w.re - u) := by
          have := hre_aff ξ
          linarith only [this]
        rw [hre, abs_mul]
        have hξabs : |ξ| ≤ 1 := by
          rw [abs_of_nonneg hξ01.1]
          exact hξ01.2
        calc |ξ| * |w.re - u|
            ≤ 1 * |w.re - u| := mul_le_mul_of_nonneg_right hξabs (abs_nonneg _)
          _ = |w.re - u| := by ring
          _ ≤ ρ := hre_w
      have hre_win : |(seg ξ).re - u| ≤ 1 / (2048 * Λ) := hreξ.trans hρ_win
      have hgood_le : |room.good (seg ξ).re - room.good u| ≤ |(seg ξ).re - u| :=
        hgood_close _ hre_win
      have hht_collar : room.good (seg ξ).re - room.collarWidth (seg ξ).re <
          signedHeight sign (seg ξ) := by
        have hcol := hcollar_ρ (seg ξ).re hre_win
        have hgt : room.good u - ρ < signedHeight sign (seg ξ) := by
          linarith only [hv.1, hht_low]
        have hgood_hi : room.good (seg ξ).re ≤ room.good u + |(seg ξ).re - u| := by
          have hsub := (abs_le.mp hgood_le).2
          linarith only [hsub]
        have hest : room.good (seg ξ).re - room.collarWidth (seg ξ).re ≤ room.good u - ρ := by
          linarith only [hgood_hi, hreξ, hcol, hρpos]
        linarith only [hest, hgt]
      have hstartξ : geometry.commonStart < (seg ξ).re := hwindow_start _ hre_win
      have hmem := mem_pure_outer_of_collar_side geometry sign p hstartξ hht_collar hbelow
      have hclip := mem_rootClipped_coupledDomain_of_nonneg_below_outer_side geometry sign p
        hstartξ hmem.2.2.le hbelow
      have hRe : 0 < (B.logarithm p (seg ξ)).re := by
        have hclose := abs_le.mp (hRe_close p le_rfl hre_win hmem.1)
        linarith [hlog]
      have hop := hpure (seg ξ) hre_win hmem.2.1 hclip
      have hbar := (differentiableAt_barrier geometry hmem.1 hRe).hasFDerivAt
      have hseg_deriv : HasDerivAt seg (wUp - zV) ξ := by
        simpa [seg] using
          ((Complex.ofRealCLM.hasDerivAt (x := ξ)).mul_const (wUp - zV)).const_add zV
      have hcomp := hbar.comp_hasDerivAt ξ hseg_deriv
      have hreD := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hcomp
      have hderiv : deriv (fun t => (B.barrier p W K (seg t)).re) ξ =
          (fderiv ℝ (B.barrier p W K) (seg ξ) (wUp - zV)).re := by
        have hfun : (fun t => (B.barrier p W K (seg t)).re) =
            (⇑Complex.reCLM ∘ fun w => B.barrier p W K w) ∘ seg := by
          funext t
          rfl
        rw [hfun]
        have hsub : (fderiv ℝ (B.barrier p W K) (seg ξ) (wUp - zV)).re =
            (fderiv ℝ (B.barrier p W K) (seg ξ) wUp).re -
              (fderiv ℝ (B.barrier p W K) (seg ξ) zV).re := by
          rw [map_sub, Complex.sub_re]
        simpa [B, W, K, hsub] using! hreD.deriv
      have habs : |(fderiv ℝ (B.barrier p W K) (seg ξ) (wUp - zV)).re| ≤
          ‖fderiv ℝ (B.barrier p W K) (seg ξ) (wUp - zV)‖ := Complex.abs_re_le_norm _
      have hbasis : ‖fderiv ℝ (B.barrier p W K) (seg ξ) (wUp - zV)‖ ≤
          (‖fderiv ℝ (B.barrier p W K) (seg ξ) (1 : ℂ)‖ +
            ‖fderiv ℝ (B.barrier p W K) (seg ξ) Complex.I‖) * ‖wUp - zV‖ :=
        norm_fderiv_le_basis (differentiableAt_barrier geometry hmem.1 hRe)
      have hnorm : ‖fderiv ℝ (B.barrier p W K) (seg ξ) (wUp - zV)‖ ≤
          2 * S * ‖wUp - zV‖ := by
        exact hbasis.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
      have hstep : |(fderiv ℝ (B.barrier p W K) (seg ξ) (wUp - zV)).re| ≤ β / 2 := by
        calc |(fderiv ℝ (B.barrier p W K) (seg ξ) (wUp - zV)).re|
            ≤ ‖fderiv ℝ (B.barrier p W K) (seg ξ) (wUp - zV)‖ := habs
          _ ≤ 2 * S * ‖wUp - zV‖ := hnorm
          _ ≤ 2 * S * ρ :=
              mul_le_mul_of_nonneg_left hwUp (mul_nonneg (by norm_num) hSpos.le)
          _ = β / 2 := h2Sρ
      rw [hderiv]
      exact hstep
    have hcont_seg : ContinuousOn (fun t => (B.barrier p W K (seg t)).re) (Icc 0 ξ0) := by
      intro ξ hξ
      have hre_ρ : |(seg ξ).re - u| ≤ ρ := by
        have hre : (seg ξ).re - u = ξ * (w.re - u) := by
          have := hre_aff ξ
          linarith only [this]
        have hξabs : |ξ| ≤ 1 := by
          rw [abs_of_nonneg hξ.1]
          exact hξ.2.trans hξ0_le
        rw [hre, abs_mul]
        calc |ξ| * |w.re - u|
            ≤ 1 * |w.re - u| := mul_le_mul_of_nonneg_right hξabs (abs_nonneg _)
          _ = |w.re - u| := by ring
          _ ≤ ρ := hre_w
      have hreξ : |(seg ξ).re - u| ≤ 1 / (2048 * Λ) := hre_ρ.trans hρ_win
      have hbelow_upper : signedHeight sign (seg ξ) < room.upper (seg ξ).re := by
        have hxroom := hwindow_room _ hreξ
        have horder := room.ordered (seg ξ).re hxroom
        have hsw := room.side_positive (seg ξ).re hxroom
        have hside_le : signedHeight sign (seg ξ) ≤ room.side (seg ξ).re := by
          by_cases hξ0eq : ξ = ξ0
          · rw [hξ0eq, hhit_height]
          · have hξlt : ξ < ξ0 := lt_of_le_of_ne hξ.2 hξ0eq
            have hle : signedHeight sign (seg ξ) ≤ room.side (seg ξ).re := by
              by_cases h0 : ξ = 0
              · have hheight0 : signedHeight sign (seg 0) = v := by simp [hheight_aff]
                have hside0 : room.side (seg 0).re = room.side u := by simp [hre_aff]
                rw [h0]
                linarith only [hv.2, hheight0, hside0]
              · have hopen : ξ ∈ Ioo 0 ξ0 := ⟨lt_of_le_of_ne hξ.1 (Ne.symm h0), hξlt⟩
                have hnot : ξ ∉ exit := by
                  intro hmem
                  exact (not_le.mpr hξlt) (hleast_le ξ hmem)
                have hlt_side : signedHeight sign (seg ξ) < room.side (seg ξ).re := by
                  have hnot_le : ¬ room.side (seg ξ).re ≤ signedHeight sign (seg ξ) := by
                    intro hle_side
                    exact hnot ⟨⟨hopen.1.le, hξ.2.trans hξ0_le⟩, hle_side⟩
                  exact lt_of_not_ge hnot_le
                exact hlt_side.le
            exact hle
        linarith only [horder.2.2, hsw, hside_le]
      have habove_lower : room.lower (seg ξ).re < signedHeight sign (seg ξ) := by
        have hxroom := hwindow_room _ hreξ
        have horder := room.ordered (seg ξ).re hxroom
        have hgood_le : |room.good (seg ξ).re - room.good u| ≤ |(seg ξ).re - u| :=
          hgood_close _ hreξ
        have hht_low : v - ρ ≤ signedHeight sign (seg ξ) := by
          have haff := hheight_aff ξ
          have hξnn : 0 ≤ ξ := hξ.1
          have hξle : ξ ≤ 1 := hξ.2.trans hξ0_le
          have hbase : (1 - ξ) * v + ξ * (v - ρ) ≤ signedHeight sign (seg ξ) := by
            rw [haff]
            have hmul : ξ * (v - ρ) ≤ ξ * signedHeight sign wUp :=
              mul_le_mul_of_nonneg_left hhUp_low hξnn
            linarith only [hmul]
          have hid : (1 - ξ) * v + ξ * (v - ρ) = v - ξ * ρ := by ring
          have hdrop : v - ρ ≤ v - ξ * ρ := by
            have hmul : ξ * ρ ≤ ρ := by
              simpa using mul_le_mul_of_nonneg_right hξle hρpos.le
            linarith only [hmul]
          linarith only [hbase, hid, hdrop]
        have hcol := hcollar_ρ (seg ξ).re hreξ
        have hgood_hi : room.good (seg ξ).re ≤ room.good u + |(seg ξ).re - u| := by
          have hsub := (abs_le.mp hgood_le).2
          linarith only [hsub]
        have hgt : room.good u - ρ < signedHeight sign (seg ξ) := by
          linarith only [hv.1, hht_low]
        have hest : room.good (seg ξ).re - room.collarWidth (seg ξ).re ≤ room.good u - ρ := by
          linarith only [hgood_hi, hre_ρ, hcol, hρpos]
        have hlow : room.lower (seg ξ).re < room.good (seg ξ).re - room.collarWidth (seg ξ).re :=
          horder.1
        linarith only [hlow, hest, hgt]
      have hmem : seg ξ ∈ room.domain :=
        ⟨hwindow_room _ hreξ, habove_lower, hbelow_upper⟩
      have hRe : 0 < (B.logarithm p (seg ξ)).re := by
        have hclose := abs_le.mp (hRe_close p le_rfl hreξ hmem)
        linarith [hlog]
      have hfun : (fun t => (B.barrier p W K (seg t)).re) =
          Complex.re ∘ (fun w => B.barrier p W K w) ∘ seg := by
        funext t
        rfl
      rw [hfun]
      exact (Complex.continuous_re.continuousAt.comp
        (((differentiableAt_barrier geometry hmem hRe).continuousAt).comp
          hseg_cont.continuousAt)).continuousWithinAt
    have hdiff_seg : DifferentiableOn ℝ (fun t => (B.barrier p W K (seg t)).re) (Ioo 0 ξ0) := by
      intro ξ hξ
      have hξ01 : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ.1.le, hξ.2.le.trans hξ0_le⟩
      have hnot : ξ ∉ exit := by
        intro hmem
        exact (not_le.mpr hξ.2) (hleast_le ξ hmem)
      have hbelow : signedHeight sign (seg ξ) < room.side (seg ξ).re := by
        have hnot_le : ¬ room.side (seg ξ).re ≤ signedHeight sign (seg ξ) := by
          intro hle
          exact hnot ⟨hξ01, hle⟩
        exact lt_of_not_ge hnot_le
      have hre_ρ : |(seg ξ).re - u| ≤ ρ := by
        have hre : (seg ξ).re - u = ξ * (w.re - u) := by
          have := hre_aff ξ
          linarith only [this]
        have hξabs : |ξ| ≤ 1 := by
          rw [abs_of_nonneg hξ01.1]
          exact hξ01.2
        rw [hre, abs_mul]
        calc |ξ| * |w.re - u|
            ≤ 1 * |w.re - u| := mul_le_mul_of_nonneg_right hξabs (abs_nonneg _)
          _ = |w.re - u| := by ring
          _ ≤ ρ := hre_w
      have hreξ : |(seg ξ).re - u| ≤ 1 / (2048 * Λ) := hre_ρ.trans hρ_win
      have hgood_le : |room.good (seg ξ).re - room.good u| ≤ |(seg ξ).re - u| :=
        hgood_close _ hreξ
      have hht_low : v - ρ ≤ signedHeight sign (seg ξ) := by
        have haff := hheight_aff ξ
        have hξnn : 0 ≤ ξ := hξ01.1
        have hξle : ξ ≤ 1 := hξ01.2
        have hbase : (1 - ξ) * v + ξ * (v - ρ) ≤ signedHeight sign (seg ξ) := by
          rw [haff]
          have hmul : ξ * (v - ρ) ≤ ξ * signedHeight sign wUp :=
            mul_le_mul_of_nonneg_left hhUp_low hξnn
          linarith only [hmul]
        have hid : (1 - ξ) * v + ξ * (v - ρ) = v - ξ * ρ := by ring
        have hdrop : v - ρ ≤ v - ξ * ρ := by
          have hmul : ξ * ρ ≤ ρ := by
            simpa using mul_le_mul_of_nonneg_right hξle hρpos.le
          linarith only [hmul]
        linarith only [hbase, hid, hdrop]
      have hcol := hcollar_ρ (seg ξ).re hreξ
      have hht_collar : room.good (seg ξ).re - room.collarWidth (seg ξ).re <
          signedHeight sign (seg ξ) := by
        have hgt : room.good u - ρ < signedHeight sign (seg ξ) := by
          linarith only [hv.1, hht_low]
        have hgood_hi : room.good (seg ξ).re ≤ room.good u + |(seg ξ).re - u| := by
          have hsub := (abs_le.mp hgood_le).2
          linarith only [hsub]
        have hest : room.good (seg ξ).re - room.collarWidth (seg ξ).re ≤ room.good u - ρ := by
          linarith only [hgood_hi, hre_ρ, hcol, hρpos]
        linarith only [hest, hgt]
      have hstartξ : geometry.commonStart < (seg ξ).re := hwindow_start _ hreξ
      have hmem := mem_pure_outer_of_collar_side geometry sign p hstartξ hht_collar hbelow
      have hRe : 0 < (B.logarithm p (seg ξ)).re := by
        have hclose := abs_le.mp (hRe_close p le_rfl hreξ hmem.1)
        linarith [hlog]
      have hbar := (differentiableAt_barrier geometry hmem.1 hRe).hasFDerivAt
      have hseg_deriv : HasDerivAt seg (wUp - zV) ξ := by
        simpa [seg] using
          ((Complex.ofRealCLM.hasDerivAt (x := ξ)).mul_const (wUp - zV)).const_add zV
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ
        (hbar.comp_hasDerivAt ξ hseg_deriv)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope
      (fun t => (B.barrier p W K (seg t)).re) hξpos hcont_seg hdiff_seg
    have hcabs := hpure_seg c hc
    have hslope_eq : (B.barrier p W K (seg ξ0)).re - (B.barrier p W K (seg 0)).re =
        deriv (fun t => (B.barrier p W K (seg t)).re) c * (ξ0 - 0) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hξpos.ne')]
    have hstartD : (B.barrier p W K (seg 0)).re = β := by
      simp [seg, zV, β, zero_mul, add_zero]
    have hdiff_le : |(B.barrier p W K (seg ξ0)).re - β| ≤ (β / 2) * ξ0 := by
      have hsub := hslope_eq
      rw [hstartD] at hsub
      rw [hsub, abs_mul, sub_zero, abs_of_pos hξpos]
      exact mul_le_mul_of_nonneg_right hcabs hξpos.le
    have hge : β / 2 ≤ (B.barrier p W K (seg ξ0)).re := by
      have habs := abs_le.mp hdiff_le
      have hξmul : (β / 2) * ξ0 ≤ β / 2 := by
        simpa using mul_le_mul_of_nonneg_left hξ0_le (div_nonneg hβpos.le (by norm_num))
      linarith only [habs.1, hξmul]
    have hle : (B.barrier p W K (seg ξ0)).re ≤ β / 16 := (abs_le.mp hDhit).2
    linarith only [hge, hle, hβpos]
  have hhUp_below : signedHeight sign wUp < room.side w.re := by
    have hnot : (1 : ℝ) ∉ exit := by
      rw [hexit_empty]
      exact Set.notMem_empty _
    have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hnot_le : ¬ room.side (seg 1).re ≤ signedHeight sign (seg 1) := by
      intro hle
      exact hnot ⟨h1mem, hle⟩
    have hseg1 : seg 1 = wUp := by simp [seg]
    have hre1 : (seg 1).re = w.re := by simp [hre_aff]
    have hlt := lt_of_not_ge hnot_le
    rw [hre1, hseg1] at hlt
    exact hlt
  have hw_below : signedHeight sign w < room.side w.re := by
    have hle : signedHeight sign w ≤ signedHeight sign wUp := by
      simp only [wUp, signedHeight_atHeight]
      linarith only [ht.2]
    linarith only [hle, hhUp_below]
  have hw_win : |w.re - u| ≤ 1 / (2048 * Λ) := hre_w.trans hρ_win
  have hw_start : geometry.commonStart < w.re := hwindow_start _ hw_win
  have hw_good : |room.good w.re - room.good u| ≤ |w.re - u| := hgood_close _ hw_win
  have hw_low : room.good w.re - room.collarWidth w.re < signedHeight sign w := by
    have hht : t - ρ ≤ signedHeight sign w := by
      have hsub := (abs_le.mp hht_w).1
      linarith only [hsub]
    have hlow_t : room.good u - ρ ≤ signedHeight sign w := by
      linarith only [ht.1, hht]
    have hcol := hcollar_ρ w.re hw_win
    have hgood_hi : room.good w.re ≤ room.good u + |w.re - u| := by
      have hsub := (abs_le.mp hw_good).2
      linarith only [hsub]
    have hest : room.good w.re - room.collarWidth w.re ≤ room.good u - (2 : ℝ) * ρ := by
      linarith only [hgood_hi, hre_w, hcol, hρpos]
    linarith only [hest, hlow_t, hρpos]
  have hmem := mem_pure_outer_of_collar_side geometry sign p hw_start hw_low hw_below
  have hclip := mem_rootClipped_coupledDomain_of_nonneg_below_outer_side geometry sign p
    hw_start hmem.2.2.le hw_below
  have hubw : ub < w.re := by
    have hlow : u - |w.re - u| ≤ w.re := by linarith only [neg_abs_le (w.re - u)]
    linarith only [hub_margin, hre_w, hρ_half, hlow]
  exact ⟨⟨hclip, hmem.2.1⟩, hubw⟩

end Hilbert16.Separation
