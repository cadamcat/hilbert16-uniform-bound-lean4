import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnnulusFieldFamily
import Hilbert16.TerminalModels.ContactClockPowers
/-! # One raw analytic field for the later annuli of a monomial annulus

Every later annulus of a monomial annulus `A τ^λ z^m F(X)` has a raw factor
of the form
`(1+t)^e₀ (1+w)^e₁ (α + γ (1+t)^e₂ (1+w)^e₃ F((X⁰ + Y) (1+t)^a (1+w)^s))`,
where `t` and `w` are relative clock and state coordinates, `X⁰` are pinned
generator values, `Y` are the remaining small generators, and `α`, `γ` are
the coefficients of a two-term rate. Each of `α`, `γ` is the sum of an
ordinary argument and a generator, so one layout serves all cases:
ordinary arguments `(o, X⁰, α₀, γ₀)` and generators `(t, w, α₁, γ₁, Y)`.
Source: 09-subdivision.tex:130–146,233–261,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {k r : ℕ} {α : Type*}

/-! ### Argument layout -/

/-- Ordinary part of a master argument. -/
def mOrd (y : Fin (k + r + 2 + (4 + r)) → α) : Fin (k + r + 2) → α :=
  fun i => y (Fin.castAdd (4 + r) i)

/-- Generator part of a master argument. -/
def mGen (y : Fin (k + r + 2 + (4 + r)) → α) : Fin (4 + r) → α :=
  fun i => y (Fin.natAdd (k + r + 2) i)

def mO (y : Fin (k + r + 2 + (4 + r)) → α) : Fin k → α :=
  fun i => mOrd y (Fin.castAdd 2 (Fin.castAdd r i))

def mXp (y : Fin (k + r + 2 + (4 + r)) → α) : Fin r → α :=
  fun j => mOrd y (Fin.castAdd 2 (Fin.natAdd k j))

def mAo (y : Fin (k + r + 2 + (4 + r)) → α) : α := mOrd y (Fin.natAdd (k + r) 0)
def mGo (y : Fin (k + r + 2 + (4 + r)) → α) : α := mOrd y (Fin.natAdd (k + r) 1)
def mT (y : Fin (k + r + 2 + (4 + r)) → α) : α := mGen y (Fin.castAdd r 0)
def mW (y : Fin (k + r + 2 + (4 + r)) → α) : α := mGen y (Fin.castAdd r 1)
def mAg (y : Fin (k + r + 2 + (4 + r)) → α) : α := mGen y (Fin.castAdd r 2)
def mGg (y : Fin (k + r + 2 + (4 + r)) → α) : α := mGen y (Fin.castAdd r 3)

def mY (y : Fin (k + r + 2 + (4 + r)) → α) : Fin r → α :=
  fun j => mGen y (Fin.natAdd 4 j)

/-- Assemble ordinary arguments `(o, X⁰, α₀, γ₀)`. -/
def mkOrd (o : Fin k → α) (Xp : Fin r → α) (a0 g0 : α) : Fin (k + r + 2) → α :=
  Fin.append (Fin.append o Xp) ![a0, g0]

/-- Assemble generators `(t, w, α₁, γ₁, Y)`. -/
def mkGen (t w a1 g1 : α) (Y : Fin r → α) : Fin (4 + r) → α :=
  Fin.append ![t, w, a1, g1] Y

section layout

variable (o : Fin k → α) (Xp : Fin r → α) (a0 g0 t w a1 g1 : α) (Y : Fin r → α)

@[simp] theorem mO_mk : mO (Fin.append (mkOrd o Xp a0 g0) (mkGen t w a1 g1 Y)) = o := by
  funext i; simp [mO, mOrd, mkOrd, Fin.append_left]
@[simp] theorem mXp_mk : mXp (Fin.append (mkOrd o Xp a0 g0) (mkGen t w a1 g1 Y)) = Xp := by
  funext i; simp [mXp, mOrd, mkOrd, Fin.append_left, Fin.append_right]
@[simp] theorem mAo_mk : mAo (Fin.append (mkOrd o Xp a0 g0) (mkGen t w a1 g1 Y)) = a0 := by
  simp [mAo, mOrd, mkOrd, Fin.append_left, Fin.append_right]
@[simp] theorem mGo_mk : mGo (Fin.append (mkOrd o Xp a0 g0) (mkGen t w a1 g1 Y)) = g0 := by
  simp [mGo, mOrd, mkOrd, Fin.append_left, Fin.append_right]
@[simp] theorem mT_mk : mT (Fin.append (mkOrd o Xp a0 g0) (mkGen t w a1 g1 Y)) = t := by
  simp [mT, mGen, mkGen, Fin.append_left, Fin.append_right]
@[simp] theorem mW_mk : mW (Fin.append (mkOrd o Xp a0 g0) (mkGen t w a1 g1 Y)) = w := by
  simp [mW, mGen, mkGen, Fin.append_left, Fin.append_right]
@[simp] theorem mAg_mk : mAg (Fin.append (mkOrd o Xp a0 g0) (mkGen t w a1 g1 Y)) = a1 := by
  simp [mAg, mGen, mkGen, Fin.append_left, Fin.append_right]
@[simp] theorem mGg_mk : mGg (Fin.append (mkOrd o Xp a0 g0) (mkGen t w a1 g1 Y)) = g1 := by
  simp [mGg, mGen, mkGen, Fin.append_left, Fin.append_right]
@[simp] theorem mY_mk : mY (Fin.append (mkOrd o Xp a0 g0) (mkGen t w a1 g1 Y)) = Y := by
  funext j; simp [mY, mGen, mkGen, Fin.append_right]

end layout

/-! ### Complex powers -/

theorem norm_contactComplexPower_le (q : ℝ) {s : ℂ} (hs : ‖s‖ < 1 / 2) :
    ‖contactComplexPower q s‖ ≤ Real.exp (|q| * Real.log 2) := by
  unfold contactComplexPower
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re]
  apply Real.exp_le_exp.mpr
  have h1 : ‖(1 : ℂ) + s‖ ≤ 3 / 2 := by
    have := norm_add_le (1 : ℂ) s; rw [norm_one] at this; linarith
  have h2 : 1 / 2 ≤ ‖(1 : ℂ) + s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-s)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have hpos : 0 < ‖(1 : ℂ) + s‖ := by linarith
  have hlog : |Real.log ‖(1 : ℂ) + s‖| ≤ Real.log 2 := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (by norm_num) h2
      rw [one_div, Real.log_inv] at this; linarith
    · exact (Real.log_le_log hpos h1).trans (Real.log_le_log (by norm_num) (by norm_num))
  calc q * Real.log ‖(1 : ℂ) + s‖ ≤ |q * Real.log ‖(1 : ℂ) + s‖| := le_abs_self _
    _ = |q| * |Real.log ‖(1 : ℂ) + s‖| := abs_mul _ _
    _ ≤ |q| * Real.log 2 := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)

theorem one_add_re_pos_of_norm_lt {s : ℂ} (hs : ‖s‖ < 1 / 2) : 0 < (1 + s).re := by
  have := Complex.abs_re_le_norm s
  rw [Complex.add_re, Complex.one_re]
  have := neg_abs_le s.re
  linarith

theorem coord_analyticAt {N : ℕ} (i : Fin N) (y : ComplexSpace N) :
    AnalyticAt ℂ (fun y : ComplexSpace N => y i) y :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt y

/-! ### The master field -/

/-- Original factor arguments rebuilt from the master argument. -/
def mArg (a s : Fin r → ℝ) (y : ComplexSpace (k + r + 2 + (4 + r))) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (mO y) (fun j => (mXp y j + mY y j) *
    contactComplexPower (a j) (mT y) * contactComplexPower (s j) (mW y))) (fun _ : Fin 1 => 0)

/-- Real original factor arguments rebuilt from a real master argument. -/
def mRealArg (a s : Fin r → ℝ) (x : Space (k + r + 2 + (4 + r))) : Space (k + r + 1) :=
  Fin.append (Fin.append (mO x) (fun j => (mXp x j + mY x j) *
    (1 + mT x) ^ (a j) * (1 + mW x) ^ (s j))) (fun _ : Fin 1 => 0)

/-- The room part of the master domain. -/
def mRoom : Set (ComplexSpace (k + r + 2 + (4 + r))) :=
  {y | ‖mT y‖ < 1 / 2 ∧ ‖mW y‖ < 1 / 2 ∧ ‖mAo y + mAg y‖ < 2 ∧ ‖mGo y + mGg y‖ < 2}

theorem mRoom_open : IsOpen (mRoom (k := k) (r := r)) := by
  have h1 : IsOpen {y : ComplexSpace (k + r + 2 + (4 + r)) | ‖mT y‖ < 1 / 2} :=
    isOpen_lt (continuous_apply _).norm continuous_const
  have h2 : IsOpen {y : ComplexSpace (k + r + 2 + (4 + r)) | ‖mW y‖ < 1 / 2} :=
    isOpen_lt (continuous_apply _).norm continuous_const
  have h3 : IsOpen {y : ComplexSpace (k + r + 2 + (4 + r)) | ‖mAo y + mAg y‖ < 2} :=
    isOpen_lt (Continuous.norm (f := fun y : ComplexSpace (k + r + 2 + (4 + r)) => mAo y + mAg y)
      ((continuous_apply _).add (continuous_apply _))) continuous_const
  have h4 : IsOpen {y : ComplexSpace (k + r + 2 + (4 + r)) | ‖mGo y + mGg y‖ < 2} :=
    isOpen_lt (Continuous.norm (f := fun y : ComplexSpace (k + r + 2 + (4 + r)) => mGo y + mGg y)
      ((continuous_apply _).add (continuous_apply _))) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem mArg_analyticAt (a s : Fin r → ℝ) {y : ComplexSpace (k + r + 2 + (4 + r))}
    (hy : y ∈ mRoom) : AnalyticAt ℂ (mArg a s) y := by
  have hT : AnalyticAt ℂ (fun y : ComplexSpace (k + r + 2 + (4 + r)) => mT y) y :=
    coord_analyticAt _ y
  have hW : AnalyticAt ℂ (fun y : ComplexSpace (k + r + 2 + (4 + r)) => mW y) y :=
    coord_analyticAt _ y
  have hPT : ∀ q : ℝ, AnalyticAt ℂ (fun y => contactComplexPower q (mT y)) y := fun q =>
    AnalyticAt.comp (g := contactComplexPower q) (f := fun y => mT y)
      (contactComplexPower_analytic q (one_add_re_pos_of_norm_lt hy.1)) hT
  have hPW : ∀ q : ℝ, AnalyticAt ℂ (fun y => contactComplexPower q (mW y)) y := fun q =>
    AnalyticAt.comp (g := contactComplexPower q) (f := fun y => mW y)
      (contactComplexPower_analytic q (one_add_re_pos_of_norm_lt hy.2.1)) hW
  refine AnalyticAt.pi fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      simp only [mArg, Fin.append_left]
      exact coord_analyticAt _ y
    | right j =>
      simp only [mArg, Fin.append_left, Fin.append_right]
      exact (((coord_analyticAt _ y).add (coord_analyticAt _ y)).mul (hPT _)).mul (hPW _)
  | right i =>
    simp only [mArg, Fin.append_right]
    exact analyticAt_const

/-- The master value. -/
def masterValue (F0 : BoundedAnalyticField (k + r + 1)) (e : Fin 4 → ℝ) (a s : Fin r → ℝ)
    (y : ComplexSpace (k + r + 2 + (4 + r))) : ℂ :=
  contactComplexPower (e 0) (mT y) * contactComplexPower (e 1) (mW y) *
    ((mAo y + mAg y) + (mGo y + mGg y) * contactComplexPower (e 2) (mT y) *
      contactComplexPower (e 3) (mW y) * F0.value (mArg a s y))

/-- The real master value. -/
def masterReal (F0 : BoundedAnalyticField (k + r + 1)) (e : Fin 4 → ℝ) (a s : Fin r → ℝ)
    (x : Space (k + r + 2 + (4 + r))) : ℝ :=
  (1 + mT x) ^ (e 0) * (1 + mW x) ^ (e 1) *
    ((mAo x + mAg x) + (mGo x + mGg x) * (1 + mT x) ^ (e 2) * (1 + mW x) ^ (e 3) *
      F0.realValue (mRealArg a s x))

/-- The constant `2 ^ |q|`. -/
def powBound (q : ℝ) : ℝ := Real.exp (|q| * Real.log 2)

theorem powBound_pos (q : ℝ) : 0 < powBound q := Real.exp_pos _

theorem mArg_complexify (a s : Fin r → ℝ) (x : Space (k + r + 2 + (4 + r)))
    (hT : 0 < 1 + mT x) (hW : 0 < 1 + mW x) :
    mArg a s (complexify x) = complexify (mRealArg a s x) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simp [mArg, mRealArg, complexify, Fin.append_left, mO, mOrd]
    | right j =>
      simp only [mArg, mRealArg, Fin.append_left, Fin.append_right]
      have h1 : mT (complexify x) = ((mT x : ℝ) : ℂ) := rfl
      have h2 : mW (complexify x) = ((mW x : ℝ) : ℂ) := rfl
      rw [h1, h2, contactComplexPower_real _ _ hT, contactComplexPower_real _ _ hW]
      simp [complexify, mXp, mY, mOrd, mGen]
  | right i => simp [mArg, mRealArg, complexify, Fin.append_right]

/-- The master field: one bounded analytic field for all later annuli. -/
def masterField (F0 : BoundedAnalyticField (k + r + 1)) (e : Fin 4 → ℝ) (a s : Fin r → ℝ) :
    BoundedAnalyticField (k + r + 2 + (4 + r)) where
  domain := mRoom ∩ (mArg a s) ⁻¹' F0.domain
  domain_open := by
    refine ContinuousOn.isOpen_inter_preimage ?_ mRoom_open F0.domain_open
    exact fun y hy => (mArg_analyticAt a s hy).continuousAt.continuousWithinAt
  value := masterValue F0 e a s
  analytic := by
    intro y hy
    have hT : AnalyticAt ℂ (fun y : ComplexSpace (k + r + 2 + (4 + r)) => mT y) y :=
      coord_analyticAt _ y
    have hW : AnalyticAt ℂ (fun y : ComplexSpace (k + r + 2 + (4 + r)) => mW y) y :=
      coord_analyticAt _ y
    have hPT : ∀ q : ℝ, AnalyticAt ℂ (fun y => contactComplexPower q (mT y)) y := fun q =>
      AnalyticAt.comp (g := contactComplexPower q) (f := fun y => mT y)
        (contactComplexPower_analytic q (one_add_re_pos_of_norm_lt hy.1.1)) hT
    have hPW : ∀ q : ℝ, AnalyticAt ℂ (fun y => contactComplexPower q (mW y)) y := fun q =>
      AnalyticAt.comp (g := contactComplexPower q) (f := fun y => mW y)
        (contactComplexPower_analytic q (one_add_re_pos_of_norm_lt hy.1.2.1)) hW
    have hF : AnalyticAt ℂ (fun y => F0.value (mArg a s y)) y :=
      AnalyticAt.comp (g := F0.value) (F0.analytic _ hy.2) (mArg_analyticAt a s hy.1)
    have hA : AnalyticAt ℂ (fun y : ComplexSpace (k + r + 2 + (4 + r)) => mAo y + mAg y) y :=
      (coord_analyticAt _ y).add (coord_analyticAt _ y)
    have hG : AnalyticAt ℂ (fun y : ComplexSpace (k + r + 2 + (4 + r)) => mGo y + mGg y) y :=
      (coord_analyticAt _ y).add (coord_analyticAt _ y)
    exact ((hPT _).mul (hPW _)).mul (hA.add ((((hG.mul (hPT _)).mul (hPW _))).mul hF))
  bound := powBound (e 0) * powBound (e 1) *
    (2 + 2 * powBound (e 2) * powBound (e 3) * F0.bound)
  bound_positive := by
    have := F0.bound_positive
    have := powBound_pos (e 0); have := powBound_pos (e 1)
    have := powBound_pos (e 2); have := powBound_pos (e 3)
    positivity
  bounded := by
    intro y hy
    have h0 := norm_contactComplexPower_le (e 0) hy.1.1
    have h1 := norm_contactComplexPower_le (e 1) hy.1.2.1
    have h2 := norm_contactComplexPower_le (e 2) hy.1.1
    have h3 := norm_contactComplexPower_le (e 3) hy.1.2.1
    have hA := hy.1.2.2.1
    have hG := hy.1.2.2.2
    have hF := F0.bounded _ hy.2
    have hp0 := powBound_pos (e 0); have hp1 := powBound_pos (e 1)
    have hp2 := powBound_pos (e 2); have hp3 := powBound_pos (e 3)
    have hB := F0.bound_positive
    unfold masterValue
    rw [norm_mul, norm_mul]
    refine mul_le_mul (mul_le_mul h0 h1 (norm_nonneg _) hp0.le) ?_ (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans (add_le_add hA.le ?_)
    rw [norm_mul, norm_mul, norm_mul]
    have := mul_le_mul (mul_le_mul (mul_le_mul hG.le h2 (norm_nonneg _) (by norm_num))
      h3 (norm_nonneg _) (by positivity)) hF (norm_nonneg _) (by positivity)
    unfold powBound at *
    linarith
  real_values := by
    intro x hx
    have hT : 0 < 1 + mT x := by
      have := one_add_re_pos_of_norm_lt hx.1.1
      simpa [mT, mGen, complexify] using this
    have hW : 0 < 1 + mW x := by
      have := one_add_re_pos_of_norm_lt hx.1.2.1
      simpa [mW, mGen, complexify] using this
    have hdom : complexify (mRealArg a s x) ∈ F0.domain := by
      have := hx.2
      rwa [mem_preimage, show (fun j => (x j : ℂ)) = complexify x from rfl,
        mArg_complexify a s x hT hW] at this
    have hFr : (F0.value (complexify (mRealArg a s x))).im = 0 := F0.real_values _ hdom
    change (masterValue F0 e a s (complexify x)).im = 0
    unfold masterValue
    rw [mArg_complexify a s x hT hW]
    have h1 : mT (complexify x) = ((mT x : ℝ) : ℂ) := rfl
    have h2 : mW (complexify x) = ((mW x : ℝ) : ℂ) := rfl
    have h3 : mAo (complexify x) + mAg (complexify x) = ((mAo x + mAg x : ℝ) : ℂ) := by
      simp [mAo, mAg, mOrd, mGen, complexify]
    have h4 : mGo (complexify x) + mGg (complexify x) = ((mGo x + mGg x : ℝ) : ℂ) := by
      simp [mGo, mGg, mOrd, mGen, complexify]
    rw [h1, h2, h3, h4, contactComplexPower_real _ _ hT, contactComplexPower_real _ _ hW,
      contactComplexPower_real _ _ hT, contactComplexPower_real _ _ hW]
    simp [Complex.mul_im, Complex.add_im, hFr]

theorem masterField_realValue (F0 : BoundedAnalyticField (k + r + 1)) (e : Fin 4 → ℝ)
    (a s : Fin r → ℝ) (x : Space (k + r + 2 + (4 + r))) (hT : |mT x| < 1 / 2)
    (hW : |mW x| < 1 / 2) (hdom : complexify (mRealArg a s x) ∈ F0.domain) :
    (masterField F0 e a s).realValue x = masterReal F0 e a s x := by
  have hT' : 0 < 1 + mT x := by have := neg_abs_le (mT x); linarith
  have hW' : 0 < 1 + mW x := by have := neg_abs_le (mW x); linarith
  have hFr : (F0.value (complexify (mRealArg a s x))).im = 0 := F0.real_values _ hdom
  have hre : F0.realValue (mRealArg a s x) = (F0.value (complexify (mRealArg a s x))).re := rfl
  change (masterValue F0 e a s (complexify x)).re = _
  unfold masterValue masterReal
  rw [hre]
  rw [mArg_complexify a s x hT' hW']
  have h1 : mT (complexify x) = ((mT x : ℝ) : ℂ) := rfl
  have h2 : mW (complexify x) = ((mW x : ℝ) : ℂ) := rfl
  have h3 : mAo (complexify x) + mAg (complexify x) = ((mAo x + mAg x : ℝ) : ℂ) := by
    simp [mAo, mAg, mOrd, mGen, complexify]
  have h4 : mGo (complexify x) + mGg (complexify x) = ((mGo x + mGg x : ℝ) : ℂ) := by
    simp [mGo, mGg, mOrd, mGen, complexify]
  rw [h1, h2, h3, h4, contactComplexPower_real _ _ hT', contactComplexPower_real _ _ hW',
    contactComplexPower_real _ _ hT', contactComplexPower_real _ _ hW']
  simp [Complex.mul_re, Complex.add_re, Complex.mul_im, hFr]

#print axioms masterField
#print axioms masterField_realValue

end Hilbert16.TerminalModels
