import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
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

/-- Logarithm of the max of 1 and a norm. On `ℂ` this is `logPlusNorm`. -/
def logPlusOfNorm {E : Type*} [Norm E] (v : E) : ℝ :=
  Real.log (max 1 ‖v‖)

theorem logPlusOfNorm_complex (z : ℂ) : logPlusOfNorm z = logPlusNorm z := rfl

theorem logPlusOfNorm_zero {E : Type*} [NormedAddCommGroup E] :
    logPlusOfNorm (0 : E) = 0 := by
  simp only [logPlusOfNorm, norm_zero, max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]

theorem logPlusNorm_component_le {n : ℕ} (v : ComplexSpace n) (j : Fin n) :
    logPlusNorm (v j) ≤ logPlusOfNorm v := by
  have hle : ‖v j‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg v)).1 le_rfl j
  have hpos : (0 : ℝ) < max 1 ‖v j‖ :=
    lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (le_max_left 1 ‖v j‖)
  exact Real.log_le_log hpos (max_le_max le_rfl hle)

theorem deriv_const_zero {n : ℕ} (c : ComplexSpace n) (z : ℂ) :
    deriv (fun _ : ℂ => c) z = 0 := by
  rw [deriv_const]

private theorem exceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem enteringExceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative P _
  · exact le_rfl

/-- On a room, the band's own complex scale has positive real part.
`reference_positive` keeps the reference logarithm above 1 past the room start,
and `retained_buffer` lowers the complex scale by that real scale over a
power of the logarithm. -/
private theorem room_scale_re_positive {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale j z).re := by
  rcases hz with ⟨hstart, hrest⟩
  have href : 1 < P.referenceLog j z.re := G.reference_positive sign j j z.re hstart
  have hden : 0 < 1 + P.referenceLog j z.re := by linarith
  have hpos : 0 < P.scale j z.re / (1 + P.referenceLog j z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos hden _)
  exact hpos.trans_le (G.retained_buffer sign j j z le_rfl ⟨hstart, hrest⟩)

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

/-- Component bounds of size `exp((c₁ - c₀) * lead)` and independent defects of
size `K * exp(-(c₁ * lead))` multiply to `exp(-(c₀ * lead))`. The finite sum
contributes the dimension. -/
theorem path_defect_norm_le {d : ℕ} {F : ComplexSpace d → ℂ} {u : ℂ → ComplexSpace d}
    {z : ℂ} {K c₀ c₁ lead : ℝ}
    (hF : DifferentiableAt ℝ F (u z)) (hu : DifferentiableAt ℂ u z) (hK : 0 ≤ K)
    (hdef : ∀ j : Fin d, ‖inputDefect j F (u z)‖ ≤ K * Real.exp (-(c₁ * lead)))
    (hderiv : ∀ j : Fin d, ‖deriv u z j‖ ≤ Real.exp ((c₁ - c₀) * lead)) :
    ‖fderiv ℝ (F ∘ u) z Complex.I - Complex.I * fderiv ℝ (F ∘ u) z 1‖ ≤
      (d : ℝ) * K * Real.exp (-(c₀ * lead)) := by
  rw [path_defect_eq_sum_conj hF hu]
  have hexp : K * Real.exp (-(c₁ * lead)) * Real.exp ((c₁ - c₀) * lead) =
      K * Real.exp (-(c₀ * lead)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    rw [sub_mul, ← add_sub_assoc, neg_add_cancel, zero_sub]
  have hterm (j : Fin d) :
      ‖inputDefect j F (u z) * star (deriv u z j)‖ ≤ K * Real.exp (-(c₀ * lead)) := by
    have hstar : ‖star (deriv u z j)‖ = ‖deriv u z j‖ := by
      rw [RCLike.star_def, RCLike.norm_conj]
    calc
      ‖inputDefect j F (u z) * star (deriv u z j)‖
          = ‖inputDefect j F (u z)‖ * ‖star (deriv u z j)‖ := norm_mul _ _
      _ ≤ (K * Real.exp (-(c₁ * lead))) * ‖star (deriv u z j)‖ :=
            mul_le_mul_of_nonneg_right (hdef j) (norm_nonneg _)
      _ ≤ (K * Real.exp (-(c₁ * lead))) * Real.exp ((c₁ - c₀) * lead) := by
            rw [hstar]
            exact mul_le_mul_of_nonneg_left (hderiv j)
              (mul_nonneg hK (Real.exp_pos _).le)
      _ = K * Real.exp (-(c₀ * lead)) := hexp
  calc
    ‖∑ j, inputDefect j F (u z) * star (deriv u z j)‖
        ≤ ∑ j, ‖inputDefect j F (u z) * star (deriv u z j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, K * Real.exp (-(c₀ * lead)) :=
          Finset.sum_le_sum fun j _ => hterm j
    _ = (d : ℝ) * K * Real.exp (-(c₀ * lead)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [nsmul_eq_mul]
          ring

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

private theorem append_hasDerivAt {n k : ℕ} {f : ℂ → ComplexSpace n}
    {g : ℂ → Fin k → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : ∀ l : Fin k, DifferentiableAt ℂ (fun w => g w l) z) :
    HasDerivAt (fun w => Fin.append (f w) (g w))
      (Fin.append (deriv f z) (fun l => deriv (fun w => g w l) z)) z := by
  rw [hasDerivAt_pi]
  intro j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · have hfun : (fun w => Fin.append (f w) (g w) (Fin.castAdd k i)) = fun w => f w i := by
      ext w
      simp [Fin.append_left]
    have hval :
        Fin.append (deriv f z) (fun l => deriv (fun w => g w l) z) (Fin.castAdd k i) =
          deriv f z i := by
      simp [Fin.append_left]
    rw [hfun, hval]
    exact (hasDerivAt_pi.mp hf.hasDerivAt) i
  · have hfun : (fun w => Fin.append (f w) (g w) (Fin.natAdd n l)) = fun w => g w l := by
      ext w
      simp [Fin.append_right]
    have hval :
        Fin.append (deriv f z) (fun t => deriv (fun w => g w t) z) (Fin.natAdd n l) =
          deriv (fun w => g w l) z := by
      simp [Fin.append_right]
    rw [hfun, hval]
    exact (hg l).hasDerivAt

/-- On a room point of the forward range, the growth field and a gap against `lead` bound the
ordinary slots of `deriv input`. Free slots stay hypotheses. The resulting path defect
is at most `(n + k) * K * exp(-(c₀ * lead))`. -/
theorem path_defect_le_of_room_growth {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {K₀ : ℝ} (hGrowth : OrdinaryRoomGrowthWith A K₀) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hf : (A.test i).workingAnchor - R.backstep ≤ z.re)
    (hready : A.threshold.Ready (A.test i).path z.re)
    (G : ComplexSpace (n + k) → ℂ)
    (hG : DifferentiableAt ℝ G ((A.test i).input z))
    (lead c₀ c₁ K : ℝ) (hK : 0 ≤ K)
    (hgap : K₀ *
        ((((A.test i).geometry.determination sign j).scale j z).re +
          (A.test i).path.enteringExceptional j) ≤ (c₁ - c₀) * lead)
    (hfree : ∀ l : Fin k,
      DifferentiableAt ℂ (fun w => Complex.exp ((A.test i).path.freeLog w l)) z)
    (hfreeB : ∀ l : Fin k,
      ‖deriv (fun w => Complex.exp ((A.test i).path.freeLog w l)) z‖ ≤
        Real.exp ((c₁ - c₀) * lead))
    (hdef : ∀ t : Fin (n + k),
      ‖inputDefect t G ((A.test i).input z)‖ ≤ K * Real.exp (-(c₁ * lead))) :
    ‖fderiv ℝ (G ∘ (A.test i).input) z Complex.I -
        Complex.I * fderiv ℝ (G ∘ (A.test i).input) z 1‖ ≤
      (n + k : ℝ) * K * Real.exp (-(c₀ * lead)) := by
  have hzdom : z ∈ (A.test i).ordinary.domain :=
    ((A.test i).full_ordinary_range sign j z hz hf).1
  have hord : DifferentiableAt ℂ (A.test i).ordinary.value z :=
    (A.test i).ordinary.holomorphic.differentiableOn.differentiableAt
      ((A.test i).ordinary.domain_open.mem_nhds hzdom)
  have happ := append_hasDerivAt hord hfree
  have hinput : DifferentiableAt ℂ (A.test i).input z := happ.differentiableAt
  have hder : deriv (A.test i).input z =
      Fin.append (deriv (A.test i).ordinary.value z)
        (fun l => deriv (fun w => Complex.exp ((A.test i).path.freeLog w l)) z) :=
    happ.deriv
  have hcomp : ∀ t : Fin (n + k),
      ‖deriv (A.test i).input z t‖ ≤ Real.exp ((c₁ - c₀) * lead) := by
    intro t
    refine Fin.addCases (fun a => ?_) (fun l => ?_) t
    · rw [hder, Fin.append_left]
      exact (ordinary_deriv_component_le hGrowth i sign j z hz hf hready a).trans
        (Real.exp_le_exp.mpr hgap)
    · rw [hder, Fin.append_right]
      exact hfreeB l
  simpa [Nat.cast_add] using path_defect_norm_le hG hinput hK hdef hcomp

/-- A jet that agrees near `z` with `G` composed with the test input has the
same path operator, and the room-growth bound applies to that operator. -/
theorem liftedDefect_path_le_of_room_growth {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {K₀ : ℝ} (hGrowth : OrdinaryRoomGrowthWith A K₀) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hf : (A.test i).workingAnchor - R.backstep ≤ z.re)
    (hready : A.threshold.Ready (A.test i).path z.re)
    (G : ComplexSpace (n + k) → ℂ)
    (hG : DifferentiableAt ℝ G ((A.test i).input z))
    (lead c₀ c₁ K : ℝ) (hK : 0 ≤ K)
    (hgap : K₀ *
        ((((A.test i).geometry.determination sign j).scale j z).re +
          (A.test i).path.enteringExceptional j) ≤ (c₁ - c₀) * lead)
    (hfree : ∀ l : Fin k,
      DifferentiableAt ℂ (fun w => Complex.exp ((A.test i).path.freeLog w l)) z)
    (hfreeB : ∀ l : Fin k,
      ‖deriv (fun w => Complex.exp ((A.test i).path.freeLog w l)) z‖ ≤
        Real.exp ((c₁ - c₀) * lead))
    (hdef : ∀ t : Fin (n + k),
      ‖inputDefect t G ((A.test i).input z)‖ ≤ K * Real.exp (-(c₁ * lead)))
    {Tag : Type} {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    (V : LiftedEvaluation g D (A.test i).input)
    (word : List (ComplexDerivativeSlot (n + k)))
    (heq : V.jet word =ᶠ[𝓝 z] G ∘ (A.test i).input) :
    ‖liftedDefect V word .path z‖ ≤
      (n + k : ℝ) * K * Real.exp (-(c₀ * lead)) := by
  have hpath : liftedDefect V word .path z =
      fderiv ℝ (V.jet word) z Complex.I - Complex.I * fderiv ℝ (V.jet word) z 1 := rfl
  rw [hpath, path_operator_congr heq]
  exact path_defect_le_of_room_growth hGrowth i sign j z hz hf hready G hG lead c₀ c₁ K
    hK hgap hfree hfreeB hdef

end Hilbert16.Blueprint
