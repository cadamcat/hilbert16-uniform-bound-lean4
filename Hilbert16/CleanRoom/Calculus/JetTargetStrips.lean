import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.TargetStrips
import Hilbert16.CleanRoom.Calculus.VerticalJetCorrection
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Strip tests through targets with a prescribed vertical jet

A strip test through a complex target follows, along the vertical line through the target, the Taylor polynomial of
its real reference. A vertical first and second derivative close to those of the Taylor polynomial is reached by
adding the jet correction at the height of the target: it is small, it keeps the target, the low real jets and the
slowness of the tests, and it moves the values by little.
Source: `04-calculus.tex:46–57,695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology ContDiff

variable {r : ℕ}

/-- The power of a linear function is dominated by the exponential with a factorial. -/
theorem pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ n ≤ n.factorial * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp (x := x) hx n
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ f0] at h
  linarith

/-- The correction on the strip of width two, with Gaussian decay of half the rate. -/
theorem norm_jetCorrection_le_wide (L : ℕ) (u : ℝ) {v : ℝ} (v0 : 0 < |v|) (v1 : |v| ≤ 1) (c : JetCorrector)
    {z : ℂ} (strip : |z.im| ≤ 2) :
    ‖jetCorrection L u v c z‖ ≤
      (L + 7).factorial * Real.exp 8 * (c.size / |v| ^ 5) * Real.exp (-(z.re - u) ^ 2 / 2) := by
  set w : ℂ := z - u with hw
  have wre : w.re = z.re - u := by simp [hw]
  have wim : w.im = z.im := by simp [hw]
  set x := z.re - u
  have ax := abs_nonneg x
  have nw2 : ‖w‖ ≤ 2 + |x| := by
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ 2 + |x| := by rw [wre, wim]; linarith
  have nw : ‖w‖ ≤ 3 + |x| := by linarith
  have gauss : ‖Complex.exp (-w ^ 2)‖ ≤ Real.exp (4 - x ^ 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (-w ^ 2).re = w.im ^ 2 - w.re ^ 2 := by simp [pow_two] <;> ring
    rw [this, wre, wim]
    have : z.im ^ 2 ≤ 4 := by nlinarith [abs_nonneg z.im, sq_abs z.im]
    linarith
  have scaled : 1 + ‖w / v‖ ≤ (3 + |x|) / |v| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ v0, add_mul, div_mul_cancel₀ _ v0.ne']
    nlinarith
  have poly := c.norm_poly_le (w / v)
  have s0 := c.size_nonneg
  have main : ‖jetCorrection L u v c z‖ ≤ c.size / |v| ^ 5 * ((3 + |x|) ^ (L + 7) * Real.exp (4 - x ^ 2)) := by
    calc ‖jetCorrection L u v c z‖ = ‖Complex.exp (-w ^ 2)‖ * ‖w‖ ^ (L + 2) * ‖c.poly (w / v)‖ := by
          unfold jetCorrection
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ Real.exp (4 - x ^ 2) * (3 + |x|) ^ (L + 2) * (c.size * ((3 + |x|) / |v|) ^ 5) := by
          gcongr
          exact poly.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scaled 5) s0)
      _ = c.size / |v| ^ 5 * ((3 + |x|) ^ (L + 7) * Real.exp (4 - x ^ 2)) := by
          rw [div_pow]
          field_simp
          ring
  have tail : (3 + |x|) ^ (L + 7) * Real.exp (4 - x ^ 2) ≤
      (L + 7).factorial * Real.exp 8 * Real.exp (-x ^ 2 / 2) := by
    have p := pow_le_factorial_mul_exp (show 0 ≤ 3 + |x| by positivity) (L + 7)
    have e : Real.exp (3 + |x|) * Real.exp (4 - x ^ 2) ≤ Real.exp 8 * Real.exp (-x ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    calc (3 + |x|) ^ (L + 7) * Real.exp (4 - x ^ 2) ≤
          ((L + 7).factorial * Real.exp (3 + |x|)) * Real.exp (4 - x ^ 2) := by gcongr
      _ = (L + 7).factorial * (Real.exp (3 + |x|) * Real.exp (4 - x ^ 2)) := by ring
      _ ≤ (L + 7).factorial * (Real.exp 8 * Real.exp (-x ^ 2 / 2)) := by gcongr
      _ = _ := by ring
  have q0 : 0 ≤ c.size / |v| ^ 5 := by positivity
  calc ‖jetCorrection L u v c z‖ ≤ c.size / |v| ^ 5 * ((3 + |x|) ^ (L + 7) * Real.exp (4 - x ^ 2)) := main
    _ ≤ c.size / |v| ^ 5 * ((L + 7).factorial * Real.exp 8 * Real.exp (-x ^ 2 / 2)) := by gcongr
    _ = _ := by ring

/-- The Taylor polynomial of order `J` with the real jets `w` at the height `y`. -/
def jetLine (J : ℕ) (w : ℕ → Space r) (j : Fin r) (y : ℝ) : ℂ :=
  ∑ l ∈ Finset.range (J + 1), (Complex.I * (y : ℂ)) ^ l / (l.factorial : ℂ) * (w l j : ℂ)

/-- A reference with the real jets `w` up to the order `J` has the Taylor polynomial `jetLine J w`. -/
theorem realTaylor_eq_jetLine {J : ℕ} {w : ℕ → Space r} {j : Fin r} {f : ℝ → ℂ} {u : ℝ}
    (jets : ∀ e, e ≤ J → realJet e f u = (w e j : ℂ)) : realTaylor J f u = jetLine J w j := by
  funext y
  unfold realTaylor jetLine
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [jets l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]

/-- The real jets of a sum of functions which are smooth at the point. -/
theorem realJet_add_of_contDiffAt {f g : ℝ → ℂ} {t : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f t)
    (hg : ContDiffAt ℝ k g t) : realJet k (fun s => f s + g s) t = realJet k f t + realJet k g t := by
  unfold realJet
  rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_fun_add hf hg

/-- The vertical line through a real point. -/
theorem contDiff_verticalLine (u : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (fun w : ℝ => (u : ℂ) + Complex.I * w) :=
  contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- A holomorphic function along a vertical line is smooth. -/
theorem contDiffAt_vertical_of_analyticAt {g : ℂ → ℂ} (u : ℝ) {t : ℝ}
    (hg : AnalyticAt ℂ g ((u : ℂ) + Complex.I * t)) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun w : ℝ => g ((u : ℂ) + Complex.I * w)) t :=
  (hg.contDiffAt.restrict_scalars ℝ).comp t (contDiff_verticalLine u).contDiffAt

/-- The jet corrections of a family at the heights of its points, with prescribed vertical first and second
derivatives which are of high order in the height. Source: `04-calculus.tex:729–786`. -/
def verticalCorrections {κ : Type} (L : ℕ) (point : κ → ℂ) (δ₁ δ₂ : κ → ComplexSpace r) (G : ℝ) (G0 : 0 ≤ G)
    (nonreal : ∀ a, (point a).im ≠ 0) (low : ∀ a, |(point a).im| ≤ 1)
    (small : ∀ a j, ‖δ₁ a j‖ + ‖δ₂ a j‖ ≤ G * |(point a).im| ^ (L + 8)) : StripCorrections r κ where
  value a z j := jetCorrection L (point a).re (point a).im (jetCorrectorFor L (point a).im 0 (δ₁ a j) (δ₂ a j)) z
  entire a j := differentiable_jetCorrection _ _ _ _
  real a z j := jetCorrection_star _ _ _ _ z
  centre a := (point a).re
  size a := (L + 7).factorial * Real.exp 8 * (jetConstant L * G) * |(point a).im|
  size_nonneg a := by
    have : 0 ≤ jetConstant L := by unfold jetConstant; positivity
    positivity
  bound := (L + 7).factorial * Real.exp 8 * (jetConstant L * G)
  size_le a := by
    have : 0 ≤ jetConstant L := by unfold jetConstant; positivity
    have := low a
    have : 0 ≤ (L + 7).factorial * Real.exp 8 * (jetConstant L * G) := by positivity
    nlinarith
  decay a j z hz := by
    set v := (point a).im
    have v0 : 0 < |v| := abs_pos.mpr (nonreal a)
    have v1 : |v| ≤ 1 := low a
    have K0 : 0 ≤ jetConstant L := by unfold jetConstant; positivity
    have h := norm_jetCorrection_le_wide L (point a).re v0 v1
      (jetCorrectorFor L v 0 (δ₁ a j) (δ₂ a j)) hz
    have sz := size_jetCorrectorFor_le L v0 v1 0 (δ₁ a j) (δ₂ a j)
    rw [norm_zero, zero_add] at sz
    have ratio : (jetCorrectorFor L v 0 (δ₁ a j) (δ₂ a j)).size / |v| ^ 5 ≤ jetConstant L * G * |v| := by
      rw [div_le_iff₀ (by positivity)]
      refine sz.trans ?_
      rw [div_eq_mul_inv]
      calc jetConstant L * ((‖δ₁ a j‖ + ‖δ₂ a j‖) * (|v| ^ (L + 2))⁻¹) ≤
            jetConstant L * ((G * |v| ^ (L + 8)) * (|v| ^ (L + 2))⁻¹) := by
            gcongr
            exact small a j
        _ = jetConstant L * G * |v| * |v| ^ 5 := by
            field_simp
            ring
    have E0 := Real.exp_pos (-(z.re - (point a).re) ^ 2 / 2)
    calc ‖jetCorrection L (point a).re v (jetCorrectorFor L v 0 (δ₁ a j) (δ₂ a j)) z‖ ≤
          (L + 7).factorial * Real.exp 8 * ((jetCorrectorFor L v 0 (δ₁ a j) (δ₂ a j)).size / |v| ^ 5) *
            Real.exp (-(z.re - (point a).re) ^ 2 / 2) := h
      _ ≤ (L + 7).factorial * Real.exp 8 * (jetConstant L * G * |v|) *
            Real.exp (-(z.re - (point a).re) ^ 2 / 2) := by gcongr
      _ = _ := by ring

/-- Strip tests through targets whose vertical first and second derivatives are prescribed, close to those of the
Taylor polynomial of the real jets. The real jets up to `keep + 1` are those given. The box and the neighbourhood
depend on the given room only. With heights and jets at most one modulus at all points, the strips are slow after every
start. Source: `04-calculus.tex:46–57,660–664,695–786`. -/
theorem exists_jetTargetStrips (c : Space r) {near : Set (ComplexSpace r)} (opened : IsOpen near)
    (inside : Blueprint.complexify c ∈ near) :
    ∃ (box : Set (ComplexSpace r)) (N : Set (Space r)), IsCompact box ∧ box ⊆ near ∧ IsOpen N ∧ c ∈ N ∧
      ∀ (keep : ℕ) (M E : ℝ), 0 < M → 0 ≤ E → ∃ back least : ℝ, 0 < back ∧ 0 < least ∧
        ∀ (κ : Type) (point : κ → ℂ) (v : κ → ℕ → Space r) (target d₁ d₂ : κ → ComplexSpace r),
          (∀ a, (point a).im ≠ 0) → (∀ a, |(point a).im| ≤ least) → (∀ a, v a 0 ∈ N) →
          (∀ a e, 0 < e → e ≤ keep + 11 → ‖v a e‖ ≤ M) →
          (∀ a, ‖target a - (fun j => ∑ l ∈ Finset.range (keep + 11 + 1),
            (Complex.I * ((point a).im : ℂ)) ^ l / (l.factorial : ℂ) * (v a l j : ℂ))‖ ≤
              E * |(point a).im| ^ (keep + 12)) →
          (∀ a j, ‖d₁ a j - realJet 1 (jetLine (keep + 9) (v a) j) (point a).im‖ ≤
            E * |(point a).im| ^ (keep + 8)) →
          (∀ a j, ‖d₂ a j - realJet 2 (jetLine (keep + 9) (v a) j) (point a).im‖ ≤
            E * |(point a).im| ^ (keep + 8)) →
          ∃ O : StripTests r c κ,
            (∀ a, MapsTo (O.value a) (interpolationStrip O.width) box) ∧
            (∀ a, point a ∈ interpolationStrip O.width ∧ O.value a (point a) = target a) ∧
            (∀ a e, e ≤ keep + 1 → ∀ j, realJet e (fun s => (O.reference a s j : ℂ)) (point a).re = (v a e j : ℂ)) ∧
            (∀ a j, realJet 1 (fun w : ℝ => O.value a (((point a).re : ℂ) + Complex.I * w) j) (point a).im = d₁ a j ∧
              realJet 2 (fun w : ℝ => O.value a (((point a).re : ℂ) + Complex.I * w) j) (point a).im = d₂ a j) ∧
            (∀ a, O.start a = (point a).re - back) ∧
            (∀ centre : κ → ℝ, (∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(point a).re - centre a| ≤ L →
              |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ keep + 11 → ‖v a e‖ ≤ modulus.value (point a).re) → O.SlowAbout centre O.start) ∧
            ((∃ modulus : VanishingModulus, ∀ a, |(point a).im| ≤ modulus.value (point a).re ∧
                ∀ e, 0 < e → e ≤ keep + 11 → ‖v a e‖ ≤ modulus.value (point a).re) →
              ∀ start : κ → ℝ, O.SlowAfter start) := by
  obtain ⟨R, R0, fit⟩ := Metric.isOpen_iff.mp opened _ inside
  obtain ⟨cc, hcc⟩ : ∃ cc, cc = Blueprint.complexify c := ⟨_, rfl⟩
  rw [← hcc] at fit
  obtain ⟨box, N, _, boxed, openN, inN, strips⟩ :=
    exists_targetStrips c (near := ball cc (R / 2)) isOpen_ball (hcc ▸ mem_ball_self (by positivity))
  refine ⟨closedBall cc (3 * R / 4), N, isCompact_closedBall _ _,
    (closedBall_subset_ball (by linarith)).trans fit, openN, inN, fun keep M E M0 E0 => ?_⟩
  obtain ⟨back, least, back0, back1, least0, serve⟩ := strips (keep + 9) M E M0 E0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ‖cc‖ + R / 2 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (keep + 9 + 1).factorial * B / (back / 2) ^ (keep + 9 + 1) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have C0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * (E + C₁) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have J0 : 0 ≤ jetConstant keep := by unfold jetConstant; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (keep + 7).factorial * Real.exp 8 * (jetConstant keep * G) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨back, min least (min (back / 4) (min 1 (R / (4 * (K + 1))))), back0,
    lt_min least0 (lt_min (by positivity) (lt_min one_pos (by positivity))),
    fun κ point v target d₁ d₂ nonreal low near bounded error first second => ?_⟩
  have lowLeast (a : κ) : |(point a).im| ≤ least := (low a).trans (min_le_left _ _)
  have lowQuarter (a : κ) : |(point a).im| ≤ back / 4 := (low a).trans ((min_le_right _ _).trans (min_le_left _ _))
  have lowOne (a : κ) : |(point a).im| ≤ 1 :=
    (low a).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have lowK (a : κ) : |(point a).im| ≤ R / (4 * (K + 1)) :=
    (low a).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have e₁ : keep + 9 + 2 = keep + 11 := by omega
  have e₂ : keep + 9 + 3 = keep + 12 := by omega
  obtain ⟨O, width, range, target', jets, started, flat, flatAll⟩ := serve κ point v target nonreal lowLeast near
    (by rw [e₁]; exact bounded) (by rw [e₁, e₂]; exact error)
  have narrow : O.width ≤ 1 := by rw [width]; exact back1
  -- the values of the tests are bounded on the strip
  have valueBound (a : κ) : ∀ z ∈ interpolationStrip O.width, ‖O.value a z‖ ≤ B := by
    intro z hz
    have d := (mem_ball_iff_norm.mp (boxed (range a hz))).le
    have := norm_le_norm_add_norm_sub' (O.value a z) cc
    rw [hB]
    linarith
  -- the vertical jets of the tests and their defects
  let vertical (a : κ) (j : Fin r) : ℝ → ℂ := fun w => O.value a (((point a).re : ℂ) + Complex.I * w) j
  let δ₁ (a : κ) : ComplexSpace r := fun j => d₁ a j - realJet 1 (vertical a j) (point a).im
  let δ₂ (a : κ) : ComplexSpace r := fun j => d₂ a j - realJet 2 (vertical a j) (point a).im
  have defect (a : κ) (j : Fin r) (p : ℕ) (hp : p ≤ 2) (d : ℂ)
      (hd : ‖d - realJet p (jetLine (keep + 9) (v a) j) (point a).im‖ ≤ E * |(point a).im| ^ (keep + 8)) :
      ‖d - realJet p (vertical a j) (point a).im‖ ≤ (E + C₁) * |(point a).im| ^ (keep + 8) := by
    have q := stripTests_verticalTaylor O a j (keep + 9) (point a).re (v := (point a).im)
      (by rw [width]; exact lowQuarter a) (valueBound a) p (by omega)
    rw [realTaylor_eq_jetLine fun e he => jets a e he j, width, ← hC₁] at q
    have pw : |(point a).im| ^ (keep + 9 + 1 - p) ≤ |(point a).im| ^ (keep + 8) :=
      pow_le_pow_of_le_one (abs_nonneg _) (lowOne a) (by omega)
    have x0 : 0 ≤ |(point a).im| ^ (keep + 8) := by positivity
    calc ‖d - realJet p (vertical a j) (point a).im‖ ≤ ‖d - realJet p (jetLine (keep + 9) (v a) j) (point a).im‖ +
          ‖realJet p (jetLine (keep + 9) (v a) j) (point a).im - realJet p (vertical a j) (point a).im‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖d - realJet p (jetLine (keep + 9) (v a) j) (point a).im‖ +
          ‖realJet p (vertical a j) (point a).im - realJet p (jetLine (keep + 9) (v a) j) (point a).im‖ := by
          rw [norm_sub_rev (realJet p (jetLine (keep + 9) (v a) j) (point a).im)]
      _ ≤ E * |(point a).im| ^ (keep + 8) + C₁ * |(point a).im| ^ (keep + 9 + 1 - p) := add_le_add hd q
      _ ≤ E * |(point a).im| ^ (keep + 8) + C₁ * |(point a).im| ^ (keep + 8) := by gcongr
      _ = (E + C₁) * |(point a).im| ^ (keep + 8) := by ring
  have small (a : κ) (j : Fin r) : ‖δ₁ a j‖ + ‖δ₂ a j‖ ≤ G * |(point a).im| ^ (keep + 8) := by
    have h₁ := defect a j 1 (by norm_num) (d₁ a j) (first a j)
    have h₂ := defect a j 2 le_rfl (d₂ a j) (second a j)
    calc ‖δ₁ a j‖ + ‖δ₂ a j‖ ≤ (E + C₁) * |(point a).im| ^ (keep + 8) + (E + C₁) * |(point a).im| ^ (keep + 8) :=
          add_le_add h₁ h₂
      _ = G * |(point a).im| ^ (keep + 8) := by rw [hG]; ring
  let ψ := verticalCorrections keep point δ₁ δ₂ G G0 nonreal lowOne small
  have size (a : κ) : ψ.size a = K * |(point a).im| := by rw [hK]; rfl
  have sizeSmall (a : κ) : ψ.size a ≤ R / 4 := by
    rw [size]
    have h := mul_le_mul_of_nonneg_left (lowK a) K0
    have q : K * (R / (4 * (K + 1))) ≤ R / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have onLine (a : κ) : ((point a).re : ℂ) + Complex.I * ((point a).im : ℂ) = point a := by
    rw [mul_comm]
    exact Complex.re_add_im _
  have vanish (a : κ) : ψ.value a (point a) = 0 := by
    funext j
    have h := (jetCorrection_jets keep (point a).re (nonreal a) 0 (δ₁ a j) (δ₂ a j)).1
    have h' : jetCorrection keep (point a).re (point a).im (jetCorrectorFor keep (point a).im 0 (δ₁ a j) (δ₂ a j))
        (((point a).re : ℂ) + Complex.I * ((point a).im : ℂ)) = 0 := h
    rw [onLine a] at h'
    exact h'
  have analyticO (a : κ) (j : Fin r) :
      AnalyticAt ℂ (fun z => O.value a z j) (((point a).re : ℂ) + Complex.I * ((point a).im : ℂ)) := by
    rw [onLine a]
    have h := (O.test 0 a).holomorphic (point a) (by rw [O.test_domain]; exact (target' a).1)
    rw [O.test_value] at h
    exact analyticAt_pi_iff.mp h j
  have verticalJet (a : κ) (j : Fin r) (p : ℕ) :
      realJet p (fun w : ℝ => (correctedStrips O ψ narrow).value a (((point a).re : ℂ) + Complex.I * w) j)
        (point a).im = realJet p (vertical a j) (point a).im +
          realJet p (fun w : ℝ => ψ.value a (((point a).re : ℂ) + Complex.I * w) j) (point a).im :=
    realJet_add_of_contDiffAt (f := vertical a j)
      (g := fun w : ℝ => ψ.value a (((point a).re : ℂ) + Complex.I * w) j)
      (contDiffAt_vertical_of_analyticAt (g := fun z => O.value a z j) _ (analyticO a j))
      (contDiffAt_vertical_of_analyticAt (g := fun z => ψ.value a z j) _
        ((differentiable_jetCorrection _ _ _ _).analyticAt _))
  refine ⟨correctedStrips O ψ narrow, fun a z hz => ?_, fun a => ⟨(target' a).1, ?_⟩, fun a e he j => ?_,
    fun a j => ⟨?_, ?_⟩, started, fun centre windows => ?_, ?_⟩
  · -- the corrected values stay in the larger ball
    have hz' : z ∈ interpolationStrip O.width := hz
    have d := (mem_ball_iff_norm.mp (boxed (range a hz'))).le
    have im2 : |z.im| ≤ 2 := by
      have : |z.im| < O.width := hz'
      linarith
    have ψb := (ψ.norm_value_le a im2).trans (sizeSmall a)
    change O.value a z + ψ.value a z ∈ closedBall cc (3 * R / 4)
    rw [mem_closedBall_iff_norm]
    calc ‖O.value a z + ψ.value a z - cc‖ = ‖(O.value a z - cc) + ψ.value a z‖ := by congr 1; abel
      _ ≤ ‖O.value a z - cc‖ + ‖ψ.value a z‖ := norm_add_le _ _
      _ ≤ R / 2 + R / 4 := add_le_add d ψb
      _ = 3 * R / 4 := by ring
  · change O.value a (point a) + ψ.value a (point a) = target a
    rw [(target' a).2, vanish a, add_zero]
  · rw [correctedStrips_realJet O ψ narrow a j e (point a).re, jets a e (by omega) j]
    have z := jetCorrection_realJet_eq_zero keep (point a).re (point a).im
      (jetCorrectorFor keep (point a).im 0 (δ₁ a j) (δ₂ a j)) he
    rw [show realJet e (fun s : ℝ => ψ.value a s j) (point a).re = 0 from z, add_zero]
  · have h : realJet 1 (fun w : ℝ => ψ.value a (((point a).re : ℂ) + Complex.I * w) j) (point a).im = δ₁ a j :=
      (jetCorrection_jets keep (point a).re (nonreal a) 0 (δ₁ a j) (δ₂ a j)).2.1
    rw [verticalJet a j 1, h]
    change realJet 1 (vertical a j) (point a).im + (d₁ a j - realJet 1 (vertical a j) (point a).im) = d₁ a j
    ring
  · have h : realJet 2 (fun w : ℝ => ψ.value a (((point a).re : ℂ) + Complex.I * w) j) (point a).im = δ₂ a j :=
      (jetCorrection_jets keep (point a).re (nonreal a) 0 (δ₁ a j) (δ₂ a j)).2.2
    rw [verticalJet a j 2, h]
    change realJet 2 (vertical a j) (point a).im + (d₂ a j - realJet 2 (vertical a j) (point a).im) = d₂ a j
    ring
  · refine slowAbout_correctedStrips narrow (flat centre (by rw [e₁]; exact windows)) fun L => ?_
    obtain ⟨modulus, window⟩ := windows L
    refine ⟨⟨fun t => K * modulus.value t, fun t => mul_nonneg K0 (modulus.nonnegative t), by
      simpa using modulus.tends_zero.const_mul K⟩, fun a close => ?_⟩
    rw [size]
    exact mul_le_mul_of_nonneg_left (window a close).1 K0
  · rintro ⟨modulus, bound⟩ start
    refine slowAfter_correctedStrips narrow (flatAll ⟨modulus, by rw [e₁]; exact bound⟩ start) ⟨⟨fun t => K * modulus.value t,
      fun t => mul_nonneg K0 (modulus.nonnegative t), by simpa using modulus.tends_zero.const_mul K⟩, fun a => ?_⟩
    rw [size]
    exact mul_le_mul_of_nonneg_left (bound a).1 K0

#print axioms norm_jetCorrection_le_wide
#print axioms realTaylor_eq_jetLine
#print axioms verticalCorrections
#print axioms exists_jetTargetStrips

end Hilbert16.CleanRoom
