import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSlopeAux
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Shift-monomial decay and quotient derivative bounds for weighted pole sweeps
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem poleSlope_sum_lower {N : ℕ} (ν L : Fin N → ℝ) (f : Fin N) (A c : ℝ)
    (hlow : ∀ l, l < f → ν l = 0) (hA : 0 ≤ A) (hbound : ∀ l, f < l → |ν l| ≤ A)
    (hgap : ∀ l, f < l → L l + c ≤ L f) (hsmall : (N : ℝ) * A * Real.exp (-c) ≤ ν f / 2) :
    ν f / 2 * Real.exp (L f) ≤ ∑ l, ν l * Real.exp (L l) := by
  set X : ℝ := ν f * Real.exp (L f) with hX
  set Y : ℝ := A * Real.exp (L f) * Real.exp (-c) with hY
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le
  have hterm : ∀ l, (if l = f then X else 0) - Y ≤ ν l * Real.exp (L l) := by
    intro l
    rcases lt_trichotomy l f with hlt | heq | hgt
    · rw [if_neg (ne_of_lt hlt), hlow l hlt, zero_mul]
      linarith
    · rw [heq, if_pos rfl]
      linarith
    · rw [if_neg (ne_of_gt hgt)]
      have hexp : Real.exp (L l) ≤ Real.exp (L f) * Real.exp (-c) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hgap l hgt])
      have h1 : -|ν l| * Real.exp (L l) ≤ ν l * Real.exp (L l) :=
        mul_le_mul_of_nonneg_right (neg_abs_le (ν l)) (Real.exp_pos _).le
      have h2 : |ν l| * Real.exp (L l) ≤ A * Real.exp (L l) :=
        mul_le_mul_of_nonneg_right (hbound l hgt) (Real.exp_pos _).le
      have h3 : A * Real.exp (L l) ≤ Y := by
        rw [hY, mul_assoc]
        exact mul_le_mul_of_nonneg_left hexp hA
      linarith
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hNY : (N : ℝ) * Y ≤ X / 2 := by
    have : (N : ℝ) * Y = ((N : ℝ) * A * Real.exp (-c)) * Real.exp (L f) := by rw [hY]; ring
    rw [this, hX]
    nlinarith [mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (L f)).le]
  have hhalf : ν f / 2 * Real.exp (L f) = X / 2 := by rw [hX]; ring
  linarith

theorem poleSlope_shift_norm_le {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (E : FlagChartExtension D) {v : ℝ} (hstart : T.path.start < v)
    (hbg : ∀ l, E.background (T.ordinary.value (v : ℂ)) l = (T.path.referenceBackground v l : ℂ))
    (ν : Space m) (K : ℝ) (_hK : 0 ≤ K) (φ : ℂ) (hφ : ‖φ‖ ≤ K) (f : Fin m) (_hf : 0 < ν f)
    (hlow : ∀ l, l < f → ν l = 0) (A c : ℝ) (hA : 0 ≤ A) (hbound : ∀ l, f < l → |ν l| ≤ A)
    (hgap : ∀ l, f < l → T.path.referenceLog l v + c ≤ T.path.referenceLog f v)
    (hsmall : (m : ℝ) * A * Real.exp (-c) ≤ ν f / 2) :
    ‖flagShiftFrom E 0 ν (T.input (v : ℂ)) * φ‖ ≤
      K * Real.exp (-(ν f / 2 * Real.exp (T.path.referenceLog f v))) := by
  have hflag := poleSlope_flagScales_real T E hstart hbg
  have hS := poleSlope_sum_lower ν (fun l => T.path.referenceLog l v) f A c hlow hA hbound hgap hsmall
  have hre : (-∑ l : Fin m, if 0 ≤ l.val then (ν l : ℂ) * flagScales E (T.input (v : ℂ)) l else 0).re =
      -∑ l, ν l * Real.exp (T.path.referenceLog l v) := by
    simp only [hflag, Nat.zero_le, ite_true, Complex.neg_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hnorm : ‖flagShiftFrom E 0 ν (T.input (v : ℂ))‖ =
      Real.exp (-∑ l, ν l * Real.exp (T.path.referenceLog l v)) := by
    unfold flagShiftFrom
    rw [Complex.norm_exp, hre]
  rw [norm_mul, hnorm, mul_comm K]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hφ (norm_nonneg _) (Real.exp_pos _).le

theorem poleSlope_hasDerivAt_shift_mul {N : ℕ} (ν : Fin N → ℝ) (L : Fin N → ℝ → ℝ)
    (Λ : Fin N → ℝ) (u : ℝ) (hL : ∀ l, HasDerivAt (L l) (Λ l) u)
    (φ : ℝ → ℂ) (φ' : ℂ) (hφ : HasDerivAt φ φ' u) :
    HasDerivAt (fun v => Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l v) : ℂ)) * φ v)
      (Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ)) *
        (φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ)))) u := by
  have hE : ∀ l, HasDerivAt (fun v => (ν l : ℂ) * (Real.exp (L l v) : ℂ))
      ((ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))) u := by
    intro l
    convert ((hL l).exp.ofReal_comp).const_mul (ν l : ℂ) using 1
    push_cast
    ring
  have hS : HasDerivAt (fun v => -∑ l, (ν l : ℂ) * (Real.exp (L l v) : ℂ))
      (-∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))) u := by
    convert (HasDerivAt.sum (fun l (_ : l ∈ Finset.univ) => hE l)).neg using 1
    funext v
    simp [Finset.sum_apply]
  convert hS.cexp.mul hφ using 1
  ring

theorem poleSlope_shift_deriv_bound {N : ℕ} (ν : Fin N → ℝ) (L : Fin N → ℝ → ℝ) (Λ : Fin N → ℝ)
    (u : ℝ) (f j : Fin N) (hf : 0 < ν f) (hlow : ∀ l, l < f → ν l = 0) (A c : ℝ)
    (hA : ∀ l, |ν l| ≤ A) (hgap : ∀ l, f < l → L l u + c ≤ L f u)
    (hsmall : (N : ℝ) * A * Real.exp (-c) ≤ ν f / 2)
    (hΛpos : ∀ l, 0 ≤ Λ l) (hΛle : ∀ l, f ≤ l → Λ l ≤ Λ j) (hΛj : 1 ≤ Λ j)
    (hLpos : ∀ l, 0 < Real.exp (L l u))
    (φ : ℝ → ℂ) (φ' : ℂ) (Kφ Cφ : ℝ) (hKφ : ‖φ u‖ ≤ Kφ) (hCφ : ‖φ'‖ ≤ Cφ) :
    ‖Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ)) *
        (φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ)))‖ ≤
      (Cφ + Kφ * (N * A * (2 / ν f))) * Λ j := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA f)
  have hZf : 0 < Real.exp (L f u) := hLpos f
  have hΛj0 : 0 ≤ Λ j := by linarith
  have hKφ0 : 0 ≤ Kφ := (norm_nonneg _).trans hKφ
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans hCφ
  have hsum := poleSlope_sum_lower ν (fun l => L l u) f A c hlow hA0 (fun l _ => hA l)
    (fun l hl => hgap l hl) hsmall
  set Zf := Real.exp (L f u) with hZf_def
  set Sr := ∑ l, ν l * Real.exp (L l u) with hSr
  have hSc : (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ)) = ((-Sr : ℝ) : ℂ) := by
    rw [hSr]; push_cast; rfl
  have hEdec : Real.exp (-Sr) ≤ Real.exp (-(ν f / 2 * Zf)) := Real.exp_le_exp.mpr (by linarith)
  have hSp : ‖∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖ ≤ N * A * Zf * Λ j := by
    refine (norm_sum_le _ _).trans ?_
    have hRHS0 : 0 ≤ A * Zf * Λ j := mul_nonneg (mul_nonneg hA0 hZf.le) hΛj0
    have hterm : ∀ l : Fin N, ‖(ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖ ≤ A * Zf * Λ j := by
      intro l
      by_cases hν : ν l = 0
      · rw [hν]; simpa using hRHS0
      · have hfl : f ≤ l := by
          by_contra hlt; push_neg at hlt; exact hν (hlow l hlt)
        have hZl : Real.exp (L l u) ≤ Zf := by
          rcases eq_or_lt_of_le hfl with rfl | hlt'
          · exact le_rfl
          · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
              have := f.isLt
              exact_mod_cast (by omega : 1 ≤ N)
            have hNA : ν f ≤ (N : ℝ) * A :=
              (le_abs_self _).trans ((hA f).trans (le_mul_of_one_le_left hA0 hN1))
            have hc0 : 0 ≤ c := by
              by_contra hc
              push Not at hc
              have hexp1 : 1 < Real.exp (-c) := Real.one_lt_exp_iff.mpr (by linarith)
              have h1 : (N : ℝ) * A < (N : ℝ) * A * Real.exp (-c) :=
                lt_mul_of_one_lt_right (lt_of_lt_of_le hf hNA) hexp1
              linarith
            exact Real.exp_le_exp.mpr (by linarith [hgap l hlt'])
        have h3 : Real.exp (L l u) * Λ l ≤ Zf * Λ j := mul_le_mul hZl (hΛle l hfl) (hΛpos l) hZf.le
        have hpos1 : 0 ≤ Real.exp (L l u) * Λ l := mul_nonneg (hLpos l).le (hΛpos l)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hLpos l),
          abs_of_nonneg (hΛpos l)]
        calc |ν l| * (Real.exp (L l u) * Λ l) ≤ A * (Real.exp (L l u) * Λ l) :=
              mul_le_mul_of_nonneg_right (hA l) hpos1
          _ ≤ A * (Zf * Λ j) := mul_le_mul_of_nonneg_left h3 hA0
          _ = A * Zf * Λ j := by ring
    calc ∑ l : Fin N, ‖(ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖
        ≤ ∑ _l : Fin N, A * Zf * Λ j := Finset.sum_le_sum fun l _ => hterm l
      _ = N * A * Zf * Λ j := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hXle : ‖φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖ ≤
      Cφ + Kφ * (N * A * Zf * Λ j) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    linarith [mul_le_mul hKφ hSp (norm_nonneg _) hKφ0]
  have hnorm : ‖Complex.exp (-∑ l, (ν l : ℂ) * (Real.exp (L l u) : ℂ))‖ = Real.exp (-Sr) := by
    rw [hSc, Complex.norm_exp, Complex.ofReal_re]
  have hZE : Zf * Real.exp (-(ν f / 2 * Zf)) ≤ 2 / ν f := by
    set x := ν f / 2 * Zf with hxdef
    have hx : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hxe : x * Real.exp (-x) ≤ 1 := by
      calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hZx : Zf = (2 / ν f) * x := by rw [hxdef]; field_simp
    rw [hZx]
    calc 2 / ν f * x * Real.exp (-x) = (2 / ν f) * (x * Real.exp (-x)) := by ring
      _ ≤ (2 / ν f) * 1 := mul_le_mul_of_nonneg_left hxe (by positivity)
      _ = 2 / ν f := by ring
  rw [norm_mul, hnorm]
  calc Real.exp (-Sr) * ‖φ' - φ u * ∑ l, (ν l : ℂ) * ((Real.exp (L l u) : ℂ) * (Λ l : ℂ))‖
      ≤ Real.exp (-Sr) * (Cφ + Kφ * (N * A * Zf * Λ j)) :=
        mul_le_mul_of_nonneg_left hXle (Real.exp_pos _).le
    _ ≤ Real.exp (-(ν f / 2 * Zf)) * (Cφ + Kφ * (N * A * Zf * Λ j)) :=
        mul_le_mul_of_nonneg_right hEdec (by positivity)
    _ = Cφ * Real.exp (-(ν f / 2 * Zf)) + Kφ * N * A * Λ j *
          (Zf * Real.exp (-(ν f / 2 * Zf))) := by ring
    _ ≤ Cφ * Λ j + Kφ * N * A * Λ j * (2 / ν f) := by
        have h1 : Cφ * Real.exp (-(ν f / 2 * Zf)) ≤ Cφ :=
          mul_le_of_le_one_right hCφ0 (Real.exp_le_one_iff.mpr (by nlinarith))
        have h1' : Cφ ≤ Cφ * Λ j := le_mul_of_one_le_right hCφ0 hΛj
        have hK : 0 ≤ Kφ * N * A * Λ j := by positivity
        linarith [mul_le_mul_of_nonneg_left hZE hK]
    _ = (Cφ + Kφ * (N * A * (2 / ν f))) * Λ j := by ring

theorem poleSlope_small_exp (K δ μ Z : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) (hμ : 0 < μ)
    (hZ : 2 * (K + 1) / (μ * δ) ≤ Z) : K * Real.exp (-(μ / 2 * Z)) ≤ δ := by
  have hμ2 : 0 < μ / 2 := by positivity
  have hxK : (K + 1) / δ ≤ μ / 2 * Z := by
    rw [show (K + 1) / δ = μ / 2 * (2 * (K + 1) / (μ * δ)) by field_simp]
    exact mul_le_mul_of_nonneg_left hZ hμ2.le
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hxpos : 0 < μ / 2 * Z := mul_pos hμ2 hZpos
  have hE : μ / 2 * Z * Real.exp (-(μ / 2 * Z)) ≤ 1 := by
    have hx' : μ / 2 * Z ≤ Real.exp (μ / 2 * Z) := by linarith [Real.add_one_le_exp (μ / 2 * Z)]
    calc μ / 2 * Z * Real.exp (-(μ / 2 * Z)) ≤ Real.exp (μ / 2 * Z) * Real.exp (-(μ / 2 * Z)) :=
          mul_le_mul_of_nonneg_right hx' (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hδx : K + 1 ≤ δ * (μ / 2 * Z) := by
    have := (div_le_iff₀ hδ).mp hxK; linarith
  by_contra hcon
  push Not at hcon
  have h1 : δ * (μ / 2 * Z) < K * Real.exp (-(μ / 2 * Z)) * (μ / 2 * Z) :=
    mul_lt_mul_of_pos_right hcon hxpos
  have h2 : K * (μ / 2 * Z * Real.exp (-(μ / 2 * Z))) ≤ K := mul_le_of_le_one_right hK hE
  linarith [show K * Real.exp (-(μ / 2 * Z)) * (μ / 2 * Z) =
    K * (μ / 2 * Z * Real.exp (-(μ / 2 * Z))) by ring]

theorem poleSlope_one_add_sum_bounds {cnt : ℕ} (κ y : Fin cnt → ℂ) (Kκ δ : ℝ)
    (hκ : ∀ t, ‖κ t‖ ≤ Kκ) (hy : ∀ t, ‖y t‖ ≤ δ) (hKκ : 0 ≤ Kκ)
    (hprod : (cnt : ℝ) * Kκ * δ ≤ 1 / 2) :
    1 / 2 ≤ ‖1 + ∑ t, κ t * y t‖ ∧ ‖1 + ∑ t, κ t * y t‖ ≤ 3 / 2 := by
  have hs : ‖∑ t, κ t * y t‖ ≤ 1 / 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t : Fin cnt, ‖κ t * y t‖
        ≤ ∑ _t : Fin cnt, Kκ * δ := Finset.sum_le_sum fun t _ => by
          rw [norm_mul]
          exact mul_le_mul (hκ t) (hy t) (norm_nonneg _) hKκ
      _ = (cnt : ℝ) * Kκ * δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 / 2 := hprod
  have hup := norm_add_le (1 : ℂ) (∑ t, κ t * y t)
  have hlow := norm_sub_le (1 + ∑ t, κ t * y t) (∑ t, κ t * y t)
  rw [add_sub_cancel_right, norm_one] at hlow
  rw [norm_one] at hup
  constructor <;> linarith

theorem poleSlope_quot_norm_bound (U U' N N' D D' : ℂ) (Ub Up Nb Nd Db Dd : ℝ)
    (hUb : ‖U‖ ≤ Ub) (hUp : ‖U'‖ ≤ Up) (hNb : ‖N‖ ≤ Nb) (hNd : ‖N'‖ ≤ Nd) (hDl : 1 / 2 ≤ ‖D‖)
    (hDu : ‖D‖ ≤ Db) (hDd : ‖D'‖ ≤ Dd) (hNb0 : 0 ≤ Nb) (hUb0 : 0 ≤ Ub) (hUp0 : 0 ≤ Up)
    (hNd0 : 0 ≤ Nd) (_hDd0 : 0 ≤ Dd) (_hDb0 : 0 ≤ Db) :
    ‖U * N / D‖ ≤ 2 * Ub * Nb ∧
      ‖((U' * N + U * N') * D - U * N * D') / D ^ 2‖ ≤
        4 * ((Up * Nb + Ub * Nd) * Db + Ub * Nb * Dd) := by
  have hD0 : 0 < ‖D‖ := by linarith
  constructor
  · rw [norm_div, norm_mul, div_le_iff₀ hD0]
    have h1 : ‖U‖ * ‖N‖ ≤ Ub * Nb := mul_le_mul hUb hNb (norm_nonneg _) hUb0
    nlinarith [mul_nonneg hUb0 hNb0]
  · rw [norm_div, norm_pow]
    have hX : ‖(U' * N + U * N') * D - U * N * D'‖ ≤
        (Up * Nb + Ub * Nd) * Db + Ub * Nb * Dd := by
      refine (norm_sub_le _ _).trans ?_
      have ha : ‖(U' * N + U * N') * D‖ ≤ (Up * Nb + Ub * Nd) * Db := by
        rw [norm_mul]
        refine mul_le_mul ?_ hDu (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hUp hNb (norm_nonneg _) hUp0)
          (mul_le_mul hUb hNd (norm_nonneg _) hUb0)
      have hb : ‖U * N * D'‖ ≤ Ub * Nb * Dd := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hUb hNb (norm_nonneg _) hUb0) hDd (norm_nonneg _) (by positivity)
      linarith
    have hD2 : (1 / 4 : ℝ) ≤ ‖D‖ ^ 2 := by nlinarith
    have hpos : 0 < ‖D‖ ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith [hX, norm_nonneg ((U' * N + U * N') * D - U * N * D')]

theorem poleSlope_assemble_hasDerivAt (mult : ℝ) (Z U N D : ℝ → ℂ) (Z' U' N' D' : ℂ) (u : ℝ)
    (hZ : HasDerivAt Z Z' u) (hU : HasDerivAt U U' u) (hN : HasDerivAt N N' u)
    (hD : HasDerivAt D D' u) (hD0 : D u ≠ 0) :
    HasDerivAt (fun v => mult * (Z v * (U v * N v / D v)).re)
      (mult * (Z' * (U u * N u / D u) +
        Z u * (((U' * N u + U u * N') * D u - U u * N u * D') / D u ^ 2)).re) u := by
  have hq : HasDerivAt (fun v => U v * N v / D v)
      (((U' * N u + U u * N') * D u - U u * N u * D') / D u ^ 2) u :=
    (hU.mul hN).div hD hD0
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hZ.mul hq)
  exact h.const_mul mult

theorem poleSlope_final_bound (mult Zk Zj Λk Λj Ub WD : ℝ) (Z' Zc Wv Wd : ℂ) (hmult : 0 ≤ mult)
    (hZ' : ‖Z'‖ = Zk * Λk) (hZc : ‖Zc‖ = Zk) (hWv : ‖Wv‖ ≤ 3 * Ub) (hWd : ‖Wd‖ ≤ WD * Λj)
    (hZkZj : Zk ≤ Zj) (hΛkΛj : Λk ≤ Λj) (hZk0 : 0 ≤ Zk) (hΛk0 : 0 ≤ Λk) (hΛj0 : 0 ≤ Λj)
    (hUb0 : 0 ≤ Ub) (hWD0 : 0 ≤ WD) :
    |mult * (Z' * Wv + Zc * Wd).re| ≤ mult * (3 * Ub + WD) * Zj * Λj := by
  have hZj0 : 0 ≤ Zj := le_trans hZk0 hZkZj
  have h1 := norm_add_le (Z' * Wv) (Zc * Wd)
  rw [norm_mul, norm_mul] at h1
  have h2 : ‖Z'‖ * ‖Wv‖ ≤ (Zk * Λk) * (3 * Ub) := by
    rw [hZ']; exact mul_le_mul_of_nonneg_left hWv (mul_nonneg hZk0 hΛk0)
  have h3 : ‖Zc‖ * ‖Wd‖ ≤ Zk * (WD * Λj) := by
    rw [hZc]; exact mul_le_mul_of_nonneg_left hWd hZk0
  have a1 : Zk * Λk ≤ Zj * Λj := mul_le_mul hZkZj hΛkΛj hΛk0 hZj0
  have h4 : Zk * Λk * (3 * Ub) + Zk * (WD * Λj) ≤ Zj * Λj * (3 * Ub) + Zj * (WD * Λj) := by
    linarith [mul_le_mul_of_nonneg_right a1 (by linarith : 0 ≤ 3 * Ub),
      mul_le_mul_of_nonneg_right hZkZj (mul_nonneg hWD0 hΛj0)]
  calc |mult * (Z' * Wv + Zc * Wd).re| = mult * |(Z' * Wv + Zc * Wd).re| := by
        rw [abs_mul, abs_of_nonneg hmult]
    _ ≤ mult * ‖Z' * Wv + Zc * Wd‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hmult
    _ ≤ mult * (Zk * Λk * (3 * Ub) + Zk * (WD * Λj)) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hmult
    _ ≤ mult * (Zj * Λj * (3 * Ub) + Zj * (WD * Λj)) := mul_le_mul_of_nonneg_left h4 hmult
    _ = mult * (3 * Ub + WD) * Zj * Λj := by ring

end Hilbert16.MixedLayers
