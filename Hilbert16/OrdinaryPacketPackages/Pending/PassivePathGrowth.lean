import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Path
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePathDeriv
/-! # Room growth of tests extended by rational passive paths -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Apply `OrdinaryRoomGrowth.of_deriv_le h test' threshold id p _ A B` with the
buffer powers of `test'` bounded by `hp` (the geometries agree by `hpath`, `hgeom`),
`A := 1 + n * L₀`, `B := c * D₀`.
Rooms and readiness transfer by `hpath` and `hgeom` (`subst`/`cases` on the path equality, then the
geometries are equal; rooms, determinations and scale terms coincide, so `hscale` is `le_rfl`).
For `hderiv` at a room point `z` of `test' i`: `z` is a room point of `test i`, so
`z ∈ (test i).ordinary.domain` (`full_ordinary_range`) and `(test i).ordinary.value` is
differentiable at `z` (`holomorphic`, `AnalyticAt.differentiableAt`); `(room).start < z.re`
(`BandRoom.domain`) and `(room).start = commonStart` (`AngularGeometry.common_start`), so
`(d i).pole + 1 ≤ z.re` by `hpole`, and `hratio` with `commonStart < z.re` gives
`(d i).anchor - (d i).pole ≤ c * (z.re - (d i).pole)`. Rewrite the value by `hvalue` (`funext`) and
apply `passivePath_append_deriv_le`; bound `‖(d i).linear‖ ≤ L₀`, `‖(d i).offset‖ ≤ D₀`.
source: 04-calculus.tex:46–62,1089–1144.
constants: K' of `of_deriv_le` with A = 1 + n * L₀, B = c * D₀. -/
/-- Heterogeneous equality of angular geometries over equal free paths gives equal rooms. -/
private theorem room_eq_of_heq_path {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
    {G : AngularGeometry P} {G' : AngularGeometry Q} (hp : Q = P) (hg : HEq G' G)
    (sign : Bool) (j : Fin m) : G'.room sign j = G.room sign j := by
  subst hp
  cases hg
  rfl

/-- Heterogeneous equality of angular geometries over equal free paths gives equal scale values. -/
private theorem scale_eq_of_heq_path {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
    {G : AngularGeometry P} {G' : AngularGeometry Q} (hp : Q = P) (hg : HEq G' G)
    (sign : Bool) (j : Fin m) (z : ℂ) :
    (G'.determination sign j).scale j z = (G.determination sign j).scale j z := by
  subst hp
  cases hg
  rfl

/-- Heterogeneous equality of angular geometries over equal free paths gives equal buffer
exponents. -/
private theorem bufferPower_eq_of_heq_path {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
    {G : AngularGeometry P} {G' : AngularGeometry Q} (hp : Q = P) (hg : HEq G' G) :
    G'.bufferPower = G.bufferPower := by
  subst hp
  cases hg
  rfl

/-- The sum of two complex-valued functions with derivatives has the sum of the derivatives. -/
private theorem hasDerivAt_add_aux {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := by
  rw [hasDerivAt_iff_isLittleO] at hf hg ⊢
  refine (hf.add hg).congr' (Filter.Eventually.of_forall fun y => ?_)
    Filter.EventuallyEq.rfl
  simp only [smul_eq_mul]
  ring

/-- A constant multiple of a complex-valued function with a derivative. -/
private theorem hasDerivAt_const_mul_aux (c : ℂ) {f : ℂ → ℂ} {f' x : ℂ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun y => c * f y) (c * f') x := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  refine (hf.const_mul_left c).congr' (Filter.Eventually.of_forall fun y => ?_)
    Filter.EventuallyEq.rfl
  simp only [smul_eq_mul]
  ring

/-- Subtracting a constant from a complex-valued function keeps its derivative. -/
private theorem hasDerivAt_sub_const_aux (c : ℂ) {f : ℂ → ℂ} {f' x : ℂ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun y => f y - c) f' x := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  refine hf.congr' (Filter.Eventually.of_forall fun y => ?_) Filter.EventuallyEq.rfl
  simp only [smul_eq_mul]
  ring

/-- A finite sum of complex-valued functions with derivatives has the summed derivative. -/
private theorem hasDerivAt_sum_aux {ι : Type} [DecidableEq ι] (s : Finset ι) {f : ι → ℂ → ℂ} {f' : ι → ℂ}
    {x : ℂ} : (∀ i ∈ s, HasDerivAt (f i) (f' i) x) →
      HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact hasDerivAt_const x (0 : ℂ)
  · intro a s ha ih h
    simp only [Finset.sum_insert ha]
    exact hasDerivAt_add_aux (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The rational term `A / (w - p)` has derivative `-A / (z - p) ^ 2` at a point `z ≠ p`. -/
private theorem hasDerivAt_div_shift_aux (A p z : ℂ) (hz : z - p ≠ 0) :
    HasDerivAt (fun w => A / (w - p)) (-A / (z - p) ^ 2) z := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 ?_
  intro c hc
  have hZ : 0 < ‖z - p‖ := norm_pos_iff.2 hz
  have ha : 0 ≤ ‖A‖ := norm_nonneg A
  have hδ : 0 < min (‖z - p‖ / 2) (c * ‖z - p‖ ^ 3 / (2 * (‖A‖ + 1))) := by
    apply lt_min (half_pos hZ)
    apply div_pos (mul_pos hc (pow_pos hZ 3))
    linarith
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds z hδ) (fun y hy => ?_)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hd1 : ‖y - z‖ ≤ ‖z - p‖ / 2 := le_of_lt (lt_of_lt_of_le hy (min_le_left _ _))
  have hd2 : ‖y - z‖ ≤ c * ‖z - p‖ ^ 3 / (2 * (‖A‖ + 1)) :=
    le_of_lt (lt_of_lt_of_le hy (min_le_right _ _))
  have hd3 : ‖y - z‖ * (2 * (‖A‖ + 1)) ≤ c * ‖z - p‖ ^ 3 := by
    rwa [le_div_iff₀ (by linarith)] at hd2
  have hP : ‖z - p‖ / 2 ≤ ‖y - p‖ := by
    have h := norm_add_le (y - p) (z - y)
    have e : (y - p) + (z - y) = z - p := by ring
    rw [e, norm_sub_rev z y] at h
    linarith
  have hYpos : 0 < ‖y - p‖ := lt_of_lt_of_le (half_pos hZ) hP
  have hyp : y - p ≠ 0 := norm_pos_iff.1 hYpos
  have hid : A / (y - p) - A / (z - p) - (y - z) • (-A / (z - p) ^ 2) =
      A * (y - z) ^ 2 / ((y - p) * (z - p) ^ 2) := by
    rw [smul_eq_mul]
    field_simp
    ring
  show ‖A / (y - p) - A / (z - p) - (y - z) • (-A / (z - p) ^ 2)‖ ≤ c * ‖y - z‖
  rw [hid, norm_div, norm_mul, norm_pow, norm_mul, norm_pow,
    div_le_iff₀ (mul_pos hYpos (pow_pos hZ 2))]
  have hk1 : ‖A‖ * ‖y - z‖ ≤ c * ‖z - p‖ ^ 3 / 2 := by
    nlinarith [norm_nonneg (y - z)]
  have hk2 : c * ‖z - p‖ ^ 3 / 2 ≤ c * (‖y - p‖ * ‖z - p‖ ^ 2) := by
    calc c * ‖z - p‖ ^ 3 / 2 = (c * (‖z - p‖ / 2)) * ‖z - p‖ ^ 2 := by ring
      _ ≤ (c * ‖y - p‖) * ‖z - p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hc.le) (sq_nonneg _)
      _ = c * (‖y - p‖ * ‖z - p‖ ^ 2) := by ring
  have hk3 : ‖A‖ * ‖y - z‖ ≤ c * (‖y - p‖ * ‖z - p‖ ^ 2) := hk1.trans hk2
  calc ‖A‖ * ‖y - z‖ ^ 2 = (‖A‖ * ‖y - z‖) * ‖y - z‖ := by ring
    _ ≤ (c * (‖y - p‖ * ‖z - p‖ ^ 2)) * ‖y - z‖ :=
      mul_le_mul_of_nonneg_right hk3 (norm_nonneg _)
    _ = c * ‖y - z‖ * (‖y - p‖ * ‖z - p‖ ^ 2) := by ring

/-- Right of its pole, the extension of an ordinary value by a rational passive path has a
derivative bounded by an affine function of the derivative of the original value. -/
private theorem passive_path_deriv_bound {n q : ℕ} (b : Space n) (r : Space q)
    (d : PassiveDatum n q) (v : ℂ → ComplexSpace n) (z : ℂ) (hv : DifferentiableAt ℂ v z)
    (c : ℝ) (hc : 0 ≤ c) (hz : d.pole + 1 ≤ z.re)
    (hratio : d.anchor - d.pole ≤ c * (z.re - d.pole)) :
    ‖deriv (fun w => Fin.append (v w) (passivePath b r d v w)) z‖ ≤
      (1 + n * ‖d.linear‖) * ‖deriv v z‖ + c * ‖d.offset‖ := by
  have hApos : 0 ≤ d.anchor - d.pole := by linarith [d.pole_lt]
  have hne : z - (d.pole : ℂ) ≠ 0 := by
    intro h
    have h2 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h2
    linarith
  have hN : z.re - d.pole ≤ ‖z - (d.pole : ℂ)‖ := by
    have h2 := Complex.re_le_norm (z - (d.pole : ℂ))
    simpa only [Complex.sub_re, Complex.ofReal_re] using h2
  have hN1 : 1 ≤ ‖z - (d.pole : ℂ)‖ := by linarith
  have hpos : 0 < ‖z - (d.pole : ℂ)‖ := by linarith
  have hsq : z.re - d.pole ≤ ‖z - (d.pole : ℂ)‖ ^ 2 := by nlinarith [hN, hN1]
  have hratio2 : ‖-((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)) ^ 2‖ ≤ c := by
    rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hApos,
      div_le_iff₀ (pow_pos hpos 2)]
    have h4 := mul_le_mul_of_nonneg_left hsq hc
    linarith
  have hcoord : ∀ i : Fin n, HasDerivAt (fun w => v w i) (deriv v z i) z :=
    fun i => (hasDerivAt_pi.mp hv.hasDerivAt) i
  have hpass : ∀ j : Fin q, HasDerivAt (fun w => passivePath b r d v w j)
      (∑ i, (d.linear j i : ℂ) * deriv v z i +
        (d.offset j : ℂ) * (-((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)) ^ 2)) z := by
    intro j
    have hsum := hasDerivAt_sum_aux (Finset.univ : Finset (Fin n))
      (f := fun i w => (d.linear j i : ℂ) * (v w i - (b i : ℂ)))
      (f' := fun i => (d.linear j i : ℂ) * deriv v z i)
      (fun i _ => hasDerivAt_const_mul_aux (d.linear j i : ℂ)
        (hasDerivAt_sub_const_aux (b i : ℂ) (hcoord i)))
    have hdiv := hasDerivAt_const_mul_aux (d.offset j : ℂ)
      (hasDerivAt_div_shift_aux ((d.anchor - d.pole : ℝ) : ℂ) (d.pole : ℂ) z hne)
    have htot := hasDerivAt_add_aux (hasDerivAt_add_aux (hasDerivAt_const z (r j : ℂ)) hsum) hdiv
    exact htot.congr_deriv (by ring)
  have hf : HasDerivAt (fun w => Fin.append (v w) (passivePath b r d v w))
      (Fin.append (deriv v z) (fun j => ∑ i, (d.linear j i : ℂ) * deriv v z i +
        (d.offset j : ℂ) * (-((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)) ^ 2))) z := by
    rw [hasDerivAt_pi]
    intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact hcoord i
    | right j =>
      simp only [Fin.append_right]
      exact hpass j
  rw [hf.deriv]
  have hM : 0 ≤ (1 + (n : ℝ) * ‖d.linear‖) * ‖deriv v z‖ + c * ‖d.offset‖ :=
    add_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (mul_nonneg hc (norm_nonneg _))
  rw [pi_norm_le_iff_of_nonneg hM]
  intro k
  induction k using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    have h1 : ‖deriv v z i‖ ≤ ‖deriv v z‖ := norm_le_pi_norm (deriv v z) i
    have h2 : ‖deriv v z‖ ≤ (1 + (n : ℝ) * ‖d.linear‖) * ‖deriv v z‖ := by
      apply le_mul_of_one_le_left (norm_nonneg _)
      have : (0 : ℝ) ≤ (n : ℝ) * ‖d.linear‖ := by positivity
      linarith
    have h3 : 0 ≤ c * ‖d.offset‖ := mul_nonneg hc (norm_nonneg _)
    linarith
  | right j =>
    simp only [Fin.append_right]
    have hs1 : ‖∑ i, (d.linear j i : ℂ) * deriv v z i‖ ≤
        (n : ℝ) * (‖d.linear‖ * ‖deriv v z‖) := by
      have hLi : ∀ i, ‖(d.linear j i : ℂ) * deriv v z i‖ ≤ ‖d.linear‖ * ‖deriv v z‖ := by
        intro i
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul ((norm_le_pi_norm (d.linear j) i).trans (norm_le_pi_norm d.linear j))
          (norm_le_pi_norm (deriv v z) i) (norm_nonneg _) (norm_nonneg _)
      calc ‖∑ i, (d.linear j i : ℂ) * deriv v z i‖
          ≤ ∑ i, ‖(d.linear j i : ℂ) * deriv v z i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, ‖d.linear‖ * ‖deriv v z‖ := Finset.sum_le_sum fun i _ => hLi i
        _ = (n : ℝ) * (‖d.linear‖ * ‖deriv v z‖) := by simp
    have hs2 : ‖(d.offset j : ℂ) * (-((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)) ^ 2)‖ ≤
        ‖d.offset‖ * c := by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (norm_le_pi_norm d.offset j) hratio2 (norm_nonneg _) (norm_nonneg _)
    have htri := norm_add_le (∑ i, (d.linear j i : ℂ) * deriv v z i)
      ((d.offset j : ℂ) * (-((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ)) ^ 2))
    have hexp : (1 + (n : ℝ) * ‖d.linear‖) * ‖deriv v z‖ + c * ‖d.offset‖ =
        ‖deriv v z‖ + (n : ℝ) * (‖d.linear‖ * ‖deriv v z‖) + c * ‖d.offset‖ := by ring
    have hcomm : ‖d.offset‖ * c = c * ‖d.offset‖ := mul_comm _ _
    have hdv := norm_nonneg (deriv v z)
    linarith

/-- Room growth passes from a family to its extension by rational passive paths with uniformly
bounded linear parts and offsets, poles one unit left of the common starts and anchor numerators
at most `c` times the start denominators.
Source: 04-calculus.tex:46–62,1089–1144. -/
theorem OrdinaryRoomGrowth.of_passivePath {q : ℕ} {r : Space q} {W : PacketRequest m n k b}
    {W' : PacketRequest m (n + q) k (Fin.append b r)} {ι : Type}
    {test : ι → PacketTest F n b W} {threshold : RateThreshold m}
    (h : OrdinaryRoomGrowth test threshold) (p : ℕ) (hp : ∀ i, (test i).geometry.bufferPower ≤ p)
    (test' : ι → PacketTest F (n + q) (Fin.append b r) W') (d : ι → PassiveDatum n q)
    (hpath : ∀ i, (test' i).path = (test i).path)
    (hgeom : ∀ i, HEq (test' i).geometry (test i).geometry)
    (hvalue : ∀ i z, (test' i).ordinary.value z =
      Fin.append ((test i).ordinary.value z) (passivePath b r (d i) (test i).ordinary.value z))
    (hpole : ∀ i, (d i).pole + 1 ≤ (test i).geometry.commonStart)
    (c L₀ D₀ : ℝ) (hc : 0 ≤ c)
    (hratio : ∀ i, (d i).anchor - (d i).pole ≤ c * ((test i).geometry.commonStart - (d i).pole))
    (hlin : ∀ i, ‖(d i).linear‖ ≤ L₀) (hoff : ∀ i, ‖(d i).offset‖ ≤ D₀)
    (hcut : ∀ i, (test i).workingAnchor - W.backstep ≤ (test' i).workingAnchor - W'.backstep) :
    OrdinaryRoomGrowth test' threshold := by
  have hdom : ∀ (i : ι) (sign : Bool) (j : Fin m),
      ((test' i).geometry.room sign j).domain = ((test i).geometry.room sign j).domain := by
    intro i sign j
    rw [room_eq_of_heq_path (hpath i) (hgeom i) sign j]
  have hderiv : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test' i).geometry.room sign j).domain →
      (test' i).workingAnchor - W'.backstep ≤ z.re → threshold.Ready (test' i).path z.re →
        ‖deriv (test' i).ordinary.value z‖ ≤
          (1 + (n : ℝ) * |L₀|) * ‖deriv (test i).ordinary.value z‖ + c * |D₀| := by
    intro i sign j z hz hf _
    have hzT : z ∈ ((test i).geometry.room sign j).domain := by
      rw [← hdom i sign j]
      exact hz
    have hfun : (test' i).ordinary.value =
        fun w => Fin.append ((test i).ordinary.value w)
          (passivePath b r (d i) (test i).ordinary.value w) :=
      funext (hvalue i)
    have hstart : (test i).geometry.commonStart < z.re := by
      have h1 := hzT.1
      rw [(test i).geometry.common_start sign j] at h1
      exact h1
    have hzp : (d i).pole + 1 ≤ z.re := (hpole i).trans hstart.le
    have hratio' : (d i).anchor - (d i).pole ≤ c * (z.re - (d i).pole) :=
      (hratio i).trans (mul_le_mul_of_nonneg_left (by linarith) hc)
    have hv : DifferentiableAt ℂ (test i).ordinary.value z :=
      ((test i).ordinary.holomorphic z ((test i).full_ordinary_range sign j z hzT
        ((hcut i).trans hf)).1).differentiableAt
    rw [hfun]
    refine (passive_path_deriv_bound b r (d i) (test i).ordinary.value z hv c hc hzp
      hratio').trans ?_
    have hL : ‖(d i).linear‖ ≤ |L₀| := (hlin i).trans (le_abs_self _)
    have hO : ‖(d i).offset‖ ≤ |D₀| := (hoff i).trans (le_abs_self _)
    have h1 : (n : ℝ) * ‖(d i).linear‖ ≤ (n : ℝ) * |L₀| :=
      mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg n)
    have h2 : c * ‖(d i).offset‖ ≤ c * |D₀| := mul_le_mul_of_nonneg_left hO hc
    have h3 : (n : ℝ) * ‖(d i).linear‖ * ‖deriv (test i).ordinary.value z‖ ≤
        (n : ℝ) * |L₀| * ‖deriv (test i).ordinary.value z‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hexp : (1 + (n : ℝ) * ‖(d i).linear‖) * ‖deriv (test i).ordinary.value z‖ =
        ‖deriv (test i).ordinary.value z‖ + (n : ℝ) * ‖(d i).linear‖ *
          ‖deriv (test i).ordinary.value z‖ := by ring
    have hexp2 : (1 + (n : ℝ) * |L₀|) * ‖deriv (test i).ordinary.value z‖ =
        ‖deriv (test i).ordinary.value z‖ + (n : ℝ) * |L₀| *
          ‖deriv (test i).ordinary.value z‖ := by ring
    linarith
  have hready : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test' i).geometry.room sign j).domain → threshold.Ready (test' i).path z.re →
        threshold.Ready (test i).path z.re := by
    intro i sign j z _ hr
    rw [hpath i] at hr
    exact hr
  have hroom : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test' i).geometry.room sign j).domain → threshold.Ready (test' i).path z.re →
        z ∈ ((test i).geometry.room sign j).domain := by
    intro i sign j z hz _
    rw [← hdom i sign j]
    exact hz
  have hscale : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test' i).geometry.room sign j).domain → threshold.Ready (test' i).path z.re →
        (((test i).geometry.determination sign j).scale j z).re +
            (test i).path.enteringExceptional j ≤
          (((test' i).geometry.determination sign j).scale j z).re +
            (test' i).path.enteringExceptional j := by
    intro i sign j z _ _
    have hs := scale_eq_of_heq_path (hpath i) (hgeom i) sign j z
    have he : (test' i).path.enteringExceptional j = (test i).path.enteringExceptional j := by
      rw [hpath i]
    rw [hs, he]
  have hp' : ∀ i, (test' i).geometry.bufferPower ≤ p := fun i =>
    (bufferPower_eq_of_heq_path (hpath i) (hgeom i)).trans_le (hp i)
  exact OrdinaryRoomGrowth.of_deriv_le h test' threshold id p hp' (1 + (n : ℝ) * |L₀|)
    (c * |D₀|) (by positivity) (mul_nonneg hc (abs_nonneg _)) hroom hready hderiv hscale hcut

end Hilbert16.OrdinaryPacketPackages
