import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
/-! # Exponentials of outer series -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Finset Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ContDiff



/-- The truncated polynomial `c * ∑_{i < N} a i * t ^ i`. -/
def oePoly (c : ℂ) (a : ℕ → ℂ) (N : ℕ) (t : ℂ) : ℂ :=
  c * ∑ i ∈ Finset.range N, a i * t ^ i

/-- Recursive `m`-th derivatives at `0` of `t ↦ exp (oePoly c a N t)`; they do not depend on
the truncation `N > m`. -/
def oeDer (c : ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => Complex.exp (c * a 0)
  | m + 1 => ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ) * a (i + 1))) * oeDer c a (m - i)

lemma contDiffAt_of_inf {f : ℂ → ℂ} (h : ContDiff ℂ ∞ f) (n : ℕ) (x : ℂ) :
    ContDiffAt ℂ n f x :=
  (h.contDiffAt).of_le (by exact_mod_cast le_top)

lemma oePoly_contDiff (c : ℂ) (a : ℕ → ℂ) (N : ℕ) : ContDiff ℂ ∞ (oePoly c a N) := by
  unfold oePoly
  fun_prop

lemma iteratedDeriv_mono_pow (α : ℂ) (i k : ℕ) :
    iteratedDeriv k (fun t : ℂ => α * t ^ i) 0 = if k = i then α * (i.factorial : ℂ) else 0 := by
  rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

lemma iteratedDeriv_oePoly (c : ℂ) (a : ℕ → ℂ) (N k : ℕ) :
    iteratedDeriv k (oePoly c a N) 0 = if k < N then c * ((k.factorial : ℂ) * a k) else 0 := by
  have hfun : oePoly c a N = fun t => c * ∑ i ∈ Finset.range N, (fun t : ℂ => a i * t ^ i) t := by
    funext t
    simp [oePoly, Finset.sum_apply]
  rw [hfun, iteratedDeriv_const_mul _ (by fun_prop)]
  have hsum : (fun t : ℂ => ∑ i ∈ Finset.range N, (fun t : ℂ => a i * t ^ i) t) =
      ∑ i ∈ Finset.range N, (fun t : ℂ => a i * t ^ i) := by
    funext t
    simp [Finset.sum_apply]
  rw [hsum, iteratedDeriv_sum (fun i _ => by fun_prop)]
  simp only [iteratedDeriv_mono_pow]
  by_cases hk : k < N
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro i _ hi
      simp [Ne.symm hi]
    · intro hk'
      exact absurd (Finset.mem_range.mpr hk) hk'
  · rw [if_neg hk]
    have : ∀ i ∈ Finset.range N, (if k = i then a i * (i.factorial : ℂ) else 0) = 0 := by
      intro i hi
      have : k ≠ i := by
        intro h; subst h; exact hk (Finset.mem_range.mp hi)
      simp [this]
    rw [Finset.sum_eq_zero this, mul_zero]


lemma differentiable_oePoly (c : ℂ) (a : ℕ → ℂ) (N : ℕ) :
    Differentiable ℂ (oePoly c a N) :=
  (oePoly_contDiff c a N).differentiable (by simp)

lemma iteratedDeriv_exp_oePoly (c : ℂ) (a : ℕ → ℂ) (m : ℕ) :
    ∀ N : ℕ, m < N → iteratedDeriv m (fun t => Complex.exp (oePoly c a N t)) 0 = oeDer c a m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro N hN
  cases m with
  | zero =>
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [iteratedDeriv_zero]
    simp [oePoly, oeDer, Finset.sum_range_succ']
  | succ m =>
    have hP := oePoly_contDiff c a N
    have hdP : ContDiff ℂ ∞ (deriv (oePoly c a N)) := by
      have := hP.iterate_deriv 1
      simpa [iteratedDeriv_one] using this
    have hE : ContDiff ℂ ∞ (fun t => Complex.exp (oePoly c a N t)) := hP.cexp
    have hfun : deriv (fun t => Complex.exp (oePoly c a N t)) =
        fun t => deriv (oePoly c a N) t * Complex.exp (oePoly c a N t) := by
      funext t
      rw [deriv_cexp ((differentiable_oePoly c a N) t)]
      ring
    have hmul := iteratedDeriv_mul (𝕜 := ℂ) (n := m) (x := 0)
      (f := deriv (oePoly c a N)) (g := fun t => Complex.exp (oePoly c a N t))
      (contDiffAt_of_inf hdP m 0) (contDiffAt_of_inf hE m 0)
    rw [iteratedDeriv_succ', hfun, show (fun t => deriv (oePoly c a N) t *
      Complex.exp (oePoly c a N t)) = deriv (oePoly c a N) * (fun t => Complex.exp (oePoly c a N t)) from rfl,
      hmul]
    rw [oeDer]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : iteratedDeriv i (deriv (oePoly c a N)) 0 = iteratedDeriv (i + 1) (oePoly c a N) 0 := by
      rw [iteratedDeriv_succ']
    have h2 : iteratedDeriv (m - i) (fun t => Complex.exp (oePoly c a N t)) 0 = oeDer c a (m - i) :=
      ih (m - i) (by omega) N (by omega)
    rw [h1, h2, iteratedDeriv_oePoly, if_pos (by omega)]

lemma norm_iteratedDeriv_le_of_sphere {f : ℂ → ℂ} (hf : Differentiable ℂ f) (m : ℕ) {ρ C : ℝ}
    (hρ : 0 < ρ) (hC : ∀ t : ℂ, ‖t‖ = ρ → ‖f t‖ ≤ C) :
    ‖iteratedDeriv m f 0‖ ≤ m.factorial * C / ρ ^ m := by
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) m hρ
    hf.diffContOnCl (fun z hz => hC z (by simpa using hz))
  simpa using this

lemma norm_oeDer_le (c : ℂ) (a : ℕ → ℂ) (N m : ℕ) (hm : m < N) {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : ∀ t : ℂ, ‖t‖ = ρ → ‖oePoly c a N t‖ ≤ L) :
    ‖oeDer c a m‖ ≤ m.factorial * Real.exp L / ρ ^ m := by
  rw [← iteratedDeriv_exp_oePoly c a m N hm]
  refine norm_iteratedDeriv_le_of_sphere ((differentiable_oePoly c a N).cexp) m hρ ?_
  intro t ht
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hL t ht))

lemma norm_exp_sub_exp_le {x y : ℂ} {L : ℝ} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    ‖Complex.exp x - Complex.exp y‖ ≤ ‖x - y‖ * Real.exp (3 * L) := by
  have h1 : Complex.exp x - Complex.exp y = Complex.exp y * (Complex.exp (x - y) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
  have h2 := Complex.norm_exp_sub_sum_le_norm_mul_exp (x - y) 1
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    pow_one] at h2
  have h3 : ‖Complex.exp y‖ ≤ Real.exp L :=
    (Complex.norm_exp_le_exp_norm y).trans (Real.exp_le_exp.mpr hy)
  have h4 : Real.exp ‖x - y‖ ≤ Real.exp (2 * L) :=
    Real.exp_le_exp.mpr (by linarith [norm_sub_le x y])
  have h5 : ‖Complex.exp (x - y) - 1‖ ≤ ‖x - y‖ * Real.exp (2 * L) :=
    h2.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
  rw [h1, norm_mul]
  calc ‖Complex.exp y‖ * ‖Complex.exp (x - y) - 1‖
      ≤ Real.exp L * (‖x - y‖ * Real.exp (2 * L)) :=
        mul_le_mul h3 h5 (norm_nonneg _) (Real.exp_pos _).le
    _ = ‖x - y‖ * Real.exp (3 * L) := by
        rw [show 3 * L = L + 2 * L by ring, Real.exp_add]; ring

lemma norm_oePoly_le (c : ℂ) (a : ℕ → ℂ) (B : ℕ → ℝ) (N : ℕ) (ha : ∀ i, ‖a i‖ ≤ B i)
    (t : ℂ) : ‖oePoly c a N t‖ ≤ ‖c‖ * ∑ i ∈ Finset.range N, B i * ‖t‖ ^ i := by
  unfold oePoly
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (ha i) (by positivity)

lemma norm_oeDer_sub_le (c : ℂ) (a b : ℕ → ℂ) (N m : ℕ) (hm : m < N) {ρ L ε : ℝ}
    (hρ : 0 < ρ) (ha : ∀ t : ℂ, ‖t‖ = ρ → ‖oePoly c a N t‖ ≤ L)
    (hb : ∀ t : ℂ, ‖t‖ = ρ → ‖oePoly c b N t‖ ≤ L)
    (hab : ∀ t : ℂ, ‖t‖ = ρ → ‖oePoly c a N t - oePoly c b N t‖ ≤ ε) :
    ‖oeDer c a m - oeDer c b m‖ ≤ m.factorial * (Real.exp (3 * L) * ε) / ρ ^ m := by
  rw [← iteratedDeriv_exp_oePoly c a m N hm, ← iteratedDeriv_exp_oePoly c b m N hm]
  have hF : (fun t : ℂ => Complex.exp (oePoly c a N t) - Complex.exp (oePoly c b N t)) =
      (fun t => Complex.exp (oePoly c a N t)) - (fun t => Complex.exp (oePoly c b N t)) := rfl
  have hdiff : iteratedDeriv m (fun t : ℂ => Complex.exp (oePoly c a N t)) 0 -
      iteratedDeriv m (fun t : ℂ => Complex.exp (oePoly c b N t)) 0 =
      iteratedDeriv m (fun t : ℂ => Complex.exp (oePoly c a N t) -
        Complex.exp (oePoly c b N t)) 0 := by
    rw [hF, iteratedDeriv_sub (contDiffAt_of_inf
        ((differentiable_oePoly c a N).cexp.contDiff) m 0) (contDiffAt_of_inf
        ((differentiable_oePoly c b N).cexp.contDiff) m 0)]
  rw [hdiff]
  refine norm_iteratedDeriv_le_of_sphere ?_ m hρ ?_
  · exact (((differentiable_oePoly c a N).cexp).sub ((differentiable_oePoly c b N).cexp))
  · intro t ht
    refine (norm_exp_sub_exp_le (ha t ht) (hb t ht)).trans ?_
    rw [mul_comm (Real.exp (3 * L))]
    exact mul_le_mul_of_nonneg_right (hab t ht) (Real.exp_pos _).le

lemma contDiff_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) : ContDiff ℂ ∞ f :=
  contDiff_iff_contDiffAt.mpr fun x => (hf.analyticAt x).contDiffAt

lemma analyticAt_oeDer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x0 : E}
    (c : ℂ) (a : ℕ → E → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) x0) (m : ℕ) :
    AnalyticAt ℂ (fun x => oeDer c (fun i => a i x) m) x0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  cases m with
  | zero =>
    have hfun : (fun x => oeDer c (fun i => a i x) 0) = fun x => Complex.exp (c * a 0 x) := by
      funext x; rw [oeDer]
    rw [hfun]
    exact (analyticAt_const.mul (ha 0)).cexp
  | succ m =>
    have hfun : (fun x => oeDer c (fun i => a i x) (m + 1)) = fun x =>
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ) * a (i + 1) x))
          * oeDer c (fun j => a j x) (m - i) := by
      funext x; rw [oeDer]
    rw [hfun]
    refine Finset.analyticAt_fun_sum _ fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : AnalyticAt ℂ (fun x => ((i + 1).factorial : ℂ) * a (i + 1) x) x0 :=
      analyticAt_const.mul (ha (i + 1))
    have h2 : AnalyticAt ℂ (fun x => c * (((i + 1).factorial : ℂ) * a (i + 1) x)) x0 :=
      analyticAt_const.mul h1
    have h3 : AnalyticAt ℂ (fun x => (m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ) * a (i + 1) x)))
        x0 := analyticAt_const.mul h2
    exact h3.mul (ih (m - i) (by omega))

lemma differentiable_oeDer {a : ℕ → ℂ → ℂ} (ha : ∀ i, Differentiable ℂ (a i)) (c : ℂ) (m : ℕ) :
    Differentiable ℂ (fun s => oeDer c (fun i => a i s) m) := fun x =>
  (analyticAt_oeDer c a (fun i => (ha i).analyticAt x) m).differentiableAt

/-- `g` vanishes to order `M` at `0`: its iterated derivatives of order `< M` vanish at `0`. -/
def VanishTo (M : ℕ) (g : ℂ → ℂ) : Prop := ∀ k < M, iteratedDeriv k g 0 = 0

lemma VanishTo.mul {M : ℕ} {g h : ℂ → ℂ} (hg : VanishTo M g) (hgd : Differentiable ℂ g)
    (hhd : Differentiable ℂ h) : VanishTo M (fun t => g t * h t) := by
  intro k hk
  show iteratedDeriv k (g * h) 0 = 0
  rw [iteratedDeriv_mul (contDiffAt_of_inf (contDiff_of_differentiable hgd) k 0)
    (contDiffAt_of_inf (contDiff_of_differentiable hhd) k 0)]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hg i (by have := Finset.mem_range.mp hi; omega), mul_zero, zero_mul]

lemma VanishTo.const_mul {M : ℕ} {g : ℂ → ℂ} (α : ℂ) (hg : VanishTo M g)
    (hgd : Differentiable ℂ g) : VanishTo M (fun t => α * g t) := by
  intro k hk
  rw [iteratedDeriv_const_mul α (contDiffAt_of_inf (contDiff_of_differentiable hgd) k 0),
    hg k hk, mul_zero]

lemma VanishTo.add {M : ℕ} {g h : ℂ → ℂ} (hg : VanishTo M g) (hh : VanishTo M h)
    (hgd : Differentiable ℂ g) (hhd : Differentiable ℂ h) :
    VanishTo M (fun t => g t + h t) := by
  intro k hk
  show iteratedDeriv k (g + h) 0 = 0
  rw [iteratedDeriv_add (contDiffAt_of_inf (contDiff_of_differentiable hgd) k 0)
    (contDiffAt_of_inf (contDiff_of_differentiable hhd) k 0), hg k hk, hh k hk, add_zero]

lemma VanishTo.sum {M : ℕ} {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, VanishTo M (f i)) (hfd : ∀ i ∈ S, Differentiable ℂ (f i)) :
    VanishTo M (fun t => ∑ i ∈ S, f i t) := by
  intro k hk
  have hfun : (fun t => ∑ i ∈ S, f i t) = ∑ i ∈ S, f i := by
    funext t; simp [Finset.sum_apply]
  rw [hfun, iteratedDeriv_sum (fun i hi => contDiffAt_of_inf (contDiff_of_differentiable (hfd i hi)) k 0)]
  exact Finset.sum_eq_zero fun i hi => hf i hi k hk

lemma VanishTo.mono {M M' : ℕ} {g : ℂ → ℂ} (h : M' ≤ M) (hg : VanishTo M g) :
    VanishTo M' g := fun k hk => hg k (lt_of_lt_of_le hk h)

lemma VanishTo.pow_of_le (α : ℂ) {M N : ℕ} (h : M ≤ N) :
    VanishTo M (fun t : ℂ => α * t ^ N) := by
  intro k hk
  rw [iteratedDeriv_mono_pow, if_neg (by omega)]

lemma VanishTo.exp_sub_one {M : ℕ} {g : ℂ → ℂ} (hg : VanishTo M g) (hgd : Differentiable ℂ g) :
    VanishTo M (fun t => Complex.exp (g t) - 1) := by
  intro k hk
  have hgs := contDiff_of_differentiable hgd
  cases k with
  | zero =>
    have h0 : g 0 = 0 := by
      have := hg 0 hk
      simpa using this
    rw [iteratedDeriv_zero]
    simp [h0]
  | succ l =>
    have hdg : ContDiff ℂ ∞ (deriv g) := by
      simpa [iteratedDeriv_one] using hgs.iterate_deriv 1
    have hE : ContDiff ℂ ∞ (fun t => Complex.exp (g t)) := hgs.cexp
    have hfun : deriv (fun t => Complex.exp (g t) - 1) =
        deriv g * (fun t => Complex.exp (g t)) := by
      funext t
      rw [deriv_sub_const, deriv_cexp (hgd t)]
      simp [mul_comm]
    rw [iteratedDeriv_succ', hfun, iteratedDeriv_mul (contDiffAt_of_inf hdg l 0)
      (contDiffAt_of_inf hE l 0)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i + 1 ≤ l + 1 := by have := Finset.mem_range.mp hi; omega
    have hd : iteratedDeriv i (deriv g) 0 = iteratedDeriv (i + 1) g 0 := by
      rw [iteratedDeriv_succ']
    rw [hd, hg (i + 1) (by omega), mul_zero, zero_mul]

lemma vanishTo_oeDer_sub (c : ℂ) {a b : ℕ → ℂ → ℂ} (ha : ∀ i, Differentiable ℂ (a i))
    (hb : ∀ i, Differentiable ℂ (b i)) (M : ℕ) (m : ℕ) :
    (∀ i ≤ m, VanishTo M (fun s => a i s - b i s)) →
      VanishTo M (fun s => oeDer c (fun i => a i s) m - oeDer c (fun i => b i s) m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hab
  cases m with
  | zero =>
    have d0 : Differentiable ℂ (fun s => a 0 s - b 0 s) := (ha 0).sub (hb 0)
    have v0 : VanishTo M (fun s => c * (a 0 s - b 0 s)) :=
      VanishTo.const_mul c (hab 0 le_rfl) d0
    have hfun : (fun s => oeDer c (fun i => a i s) 0 - oeDer c (fun i => b i s) 0) =
        fun s => (Complex.exp (c * (a 0 s - b 0 s)) - 1) * Complex.exp (c * b 0 s) := by
      funext s
      simp only [oeDer]
      rw [sub_mul, one_mul, ← Complex.exp_add,
        show c * (a 0 s - b 0 s) + c * b 0 s = c * a 0 s by ring]
    have dA : Differentiable ℂ (fun s => Complex.exp (c * (a 0 s - b 0 s)) - 1) :=
      ((d0.const_mul c).cexp).sub (differentiable_const _)
    have dB : Differentiable ℂ (fun s => Complex.exp (c * b 0 s)) :=
      ((hb 0).const_mul c).cexp
    rw [hfun]
    exact VanishTo.mul (VanishTo.exp_sub_one v0 (d0.const_mul c)) dA dB
  | succ m =>
    have hD : ∀ k, Differentiable ℂ (fun s => oeDer c (fun i => a i s) k) :=
      fun k => differentiable_oeDer ha c k
    have hE : ∀ k, Differentiable ℂ (fun s => oeDer c (fun i => b i s) k) :=
      fun k => differentiable_oeDer hb c k
    have hterm : ∀ i ∈ Finset.range (m + 1), VanishTo M (fun s =>
        (m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ) * a (i + 1) s)) *
          oeDer c (fun j => a j s) (m - i) -
        (m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ) * b (i + 1) s)) *
          oeDer c (fun j => b j s) (m - i)) := by
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have d1 : Differentiable ℂ (fun s => a (i + 1) s - b (i + 1) s) := (ha (i + 1)).sub (hb (i + 1))
      have d2 : Differentiable ℂ (fun s => oeDer c (fun j => a j s) (m - i)) := hD (m - i)
      have d3 : Differentiable ℂ (fun s => oeDer c (fun j => b j s) (m - i)) := hE (m - i)
      have d4 : Differentiable ℂ (fun s => oeDer c (fun j => a j s) (m - i) -
          oeDer c (fun j => b j s) (m - i)) := d2.sub d3
      have v1 : VanishTo M (fun s => a (i + 1) s - b (i + 1) s) := hab (i + 1) (by omega)
      have v2 : VanishTo M (fun s => oeDer c (fun j => a j s) (m - i) -
          oeDer c (fun j => b j s) (m - i)) :=
        ih (m - i) (by omega) (fun i' hi'' => hab i' (by omega))
      have hb1 : Differentiable ℂ (b (i + 1)) := hb (i + 1)
      have w1 := VanishTo.const_mul ((m.choose i : ℂ) * (c * ((i + 1).factorial : ℂ)))
        (VanishTo.mul v1 d1 d2) (d1.mul d2)
      have w2 := VanishTo.const_mul ((m.choose i : ℂ) * (c * ((i + 1).factorial : ℂ)))
        (VanishTo.mul v2 d4 hb1) (d4.mul hb1)
      have key : (fun s => (m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ) * a (i + 1) s)) *
          oeDer c (fun j => a j s) (m - i) -
          (m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ) * b (i + 1) s)) *
          oeDer c (fun j => b j s) (m - i)) =
          fun s => ((m.choose i : ℂ) * (c * ((i + 1).factorial : ℂ))) *
              ((a (i + 1) s - b (i + 1) s) * oeDer c (fun j => a j s) (m - i)) +
            ((m.choose i : ℂ) * (c * ((i + 1).factorial : ℂ))) *
              ((oeDer c (fun j => a j s) (m - i) - oeDer c (fun j => b j s) (m - i)) * b (i + 1) s) := by
        funext s; ring
      rw [key]
      exact VanishTo.add w1 w2 ((d1.mul d2).const_mul _) ((d4.mul hb1).const_mul _)
    have hsum : (fun s => oeDer c (fun i => a i s) (m + 1) - oeDer c (fun i => b i s) (m + 1)) =
        fun s => ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ) * a (i + 1) s)) *
          oeDer c (fun j => a j s) (m - i) -
          (m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ) * b (i + 1) s)) *
          oeDer c (fun j => b j s) (m - i)) := by
      funext s
      rw [oeDer, oeDer, Finset.sum_sub_distrib]
    rw [hsum]
    refine VanishTo.sum _ _ hterm fun i _ => ?_
    have d1 : Differentiable ℂ (fun s => a (i + 1) s) := ha (i + 1)
    exact (((differentiable_const _).mul ((differentiable_const _).mul (d1.const_mul _))).mul (hD _)).sub
      (((differentiable_const _).mul ((differentiable_const _).mul ((hb (i + 1)).const_mul _))).mul (hE _))


/-- Derivatives at `0` of `t ↦ exp (c * g t)` for a smooth `g`, in terms of the Taylor coefficients of `g`. -/
lemma iteratedDeriv_exp_smul (c : ℂ) (g : ℂ → ℂ) (hg : Differentiable ℂ g) (m : ℕ) :
    iteratedDeriv m (fun t => Complex.exp (c * g t)) 0 =
      oeDer c (fun i => (i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  cases m with
  | zero =>
    rw [iteratedDeriv_zero, oeDer]
    simp
  | succ m =>
    have hgs := contDiff_of_differentiable hg
    have hdg : ContDiff ℂ ∞ (deriv g) := by
      simpa [iteratedDeriv_one] using hgs.iterate_deriv 1
    have hcg : Differentiable ℂ (fun t => c * g t) := hg.const_mul c
    have hE : ContDiff ℂ ∞ (fun t => Complex.exp (c * g t)) := (contDiff_of_differentiable hcg).cexp
    have hfun : deriv (fun t => Complex.exp (c * g t)) =
        (fun t => c * deriv g t) * (fun t => Complex.exp (c * g t)) := by
      funext t
      rw [deriv_cexp (hcg t), deriv_const_mul _ (hg t)]
      simp [Pi.mul_apply, mul_comm]
    have hdc : ContDiff ℂ ∞ (fun t => c * deriv g t) := contDiff_const.mul hdg
    rw [iteratedDeriv_succ', hfun, iteratedDeriv_mul (contDiffAt_of_inf hdc m 0)
      (contDiffAt_of_inf hE m 0), oeDer]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : iteratedDeriv i (fun t => c * deriv g t) 0 = c * iteratedDeriv (i + 1) g 0 := by
      rw [iteratedDeriv_const_mul c (contDiffAt_of_inf hdg i 0), iteratedDeriv_succ']
    have h2 := ih (m - i) (by omega)
    rw [h1, h2]
    have hF0 : ((i + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [mul_inv_cancel_left₀ hF0]

lemma iteratedDeriv_fun_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ S, Differentiable ℂ (F i)) (k : ℕ) (x : ℂ) :
    iteratedDeriv k (fun s => ∑ i ∈ S, F i s) x = ∑ i ∈ S, iteratedDeriv k (F i) x := by
  have hfun : (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, F i := by
    funext s; simp [Finset.sum_apply]
  rw [hfun, iteratedDeriv_sum (fun i hi => contDiffAt_of_inf (contDiff_of_differentiable (hF i hi)) k x)]

lemma iteratedDeriv_mul_fun' {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (k : ℕ) (x : ℂ) :
    iteratedDeriv k (fun s => F s * G s) x =
      ∑ l ∈ Finset.range (k + 1), (k.choose l : ℂ) * iteratedDeriv l F x * iteratedDeriv (k - l) G x :=
  iteratedDeriv_mul (contDiffAt_of_inf (contDiff_of_differentiable hF) k x)
    (contDiffAt_of_inf (contDiff_of_differentiable hG) k x)

/-- A recursion-defined family of derivatives is analytic in the parameter when its Taylor
coefficients are. -/
lemma analyticAt_iteratedDeriv_oeDer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x0 : E} (c : ℂ) (a : ℕ → ℂ → E → ℂ) (hdiff : ∀ i x, Differentiable ℂ (fun s => a i s x))
    (hcoef : ∀ i l, AnalyticAt ℂ (fun x => iteratedDeriv l (fun s => a i s x) 0) x0) (m : ℕ) :
    ∀ k : ℕ, AnalyticAt ℂ (fun x => iteratedDeriv k (fun s => oeDer c (fun i => a i s x) m) 0) x0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k
  cases m with
  | zero =>
    have hfun : (fun x => iteratedDeriv k (fun s => oeDer c (fun i => a i s x) 0) 0) =
        fun x => oeDer c (fun i => (i.factorial : ℂ)⁻¹ * iteratedDeriv i (fun s => a 0 s x) 0) k := by
      funext x
      have h0 : (fun s => oeDer c (fun i => a i s x) 0) = fun s => Complex.exp (c * a 0 s x) := by
        funext s; rw [oeDer]
      rw [h0, iteratedDeriv_exp_smul c (fun s => a 0 s x) (hdiff 0 x) k]
    rw [hfun]
    exact analyticAt_oeDer c (fun i x => (i.factorial : ℂ)⁻¹ * iteratedDeriv i (fun s => a 0 s x) 0)
      (fun i => analyticAt_const.mul (hcoef 0 i)) k
  | succ m =>
    have hD : ∀ x, ∀ j, Differentiable ℂ (fun s => oeDer c (fun i => a i s x) j) :=
      fun x j => differentiable_oeDer (fun i => hdiff i x) c j
    have hpt : ∀ x, iteratedDeriv k (fun s => oeDer c (fun i => a i s x) (m + 1)) 0 =
        ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ)))) *
          ∑ l ∈ Finset.range (k + 1), (k.choose l : ℂ) * iteratedDeriv l (fun s => a (i + 1) s x) 0 *
            iteratedDeriv (k - l) (fun s => oeDer c (fun j => a j s x) (m - i)) 0 := by
      intro x
      have hfun : (fun s => oeDer c (fun i => a i s x) (m + 1)) = fun s =>
          ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ)))) *
            (a (i + 1) s x * oeDer c (fun j => a j s x) (m - i)) := by
        funext s
        rw [oeDer]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hFd : ∀ i ∈ Finset.range (m + 1), Differentiable ℂ (fun s =>
          ((m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ)))) *
            (a (i + 1) s x * oeDer c (fun j => a j s x) (m - i))) :=
        fun i _ => ((hdiff (i + 1) x).mul (hD x (m - i))).const_mul _
      rw [hfun, iteratedDeriv_fun_sum (Finset.range (m + 1)) (fun i s =>
          ((m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ)))) *
            (a (i + 1) s x * oeDer c (fun j => a j s x) (m - i))) hFd k 0]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcd : ContDiffAt ℂ k (fun s => a (i + 1) s x * oeDer c (fun j => a j s x) (m - i)) 0 :=
        contDiffAt_of_inf (contDiff_of_differentiable ((hdiff (i + 1) x).mul (hD x (m - i)))) k 0
      have hc : iteratedDeriv k (fun s => ((m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ)))) *
          (a (i + 1) s x * oeDer c (fun j => a j s x) (m - i))) 0 =
          ((m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ)))) *
            iteratedDeriv k (fun s => a (i + 1) s x * oeDer c (fun j => a j s x) (m - i)) 0 :=
        iteratedDeriv_const_mul _ hcd
      rw [hc]
      exact congrArg (fun z => ((m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ)))) * z)
        (iteratedDeriv_mul_fun' (hdiff (i + 1) x) (hD x (m - i)) k 0)
    have hfunx : (fun x => iteratedDeriv k (fun s => oeDer c (fun i => a i s x) (m + 1)) 0) =
        fun x => ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℂ) * (c * (((i + 1).factorial : ℂ)))) *
          ∑ l ∈ Finset.range (k + 1), (k.choose l : ℂ) * iteratedDeriv l (fun s => a (i + 1) s x) 0 *
            iteratedDeriv (k - l) (fun s => oeDer c (fun j => a j s x) (m - i)) 0 :=
      funext hpt
    rw [hfunx]
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
      (Finset.analyticAt_fun_sum _ fun l _ => ((analyticAt_const.mul (hcoef (i + 1) l)).mul
        (ih (m - i) (by omega) (k - l))))


/-- A finite geometric-factorial sum: `∑_{l<N} l! x^l ≤ 2` when `N x ≤ 1/2`. -/
lemma sum_fact_mul_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hN : (N : ℝ) * x ≤ 1 / 2) :
    ∑ l ∈ Finset.range N, (l.factorial : ℝ) * x ^ l ≤ 2 := by
  have hterm : ∀ l ∈ Finset.range N, (l.factorial : ℝ) * x ^ l ≤ (1 / 2 : ℝ) ^ l := by
    intro l hl
    have hlN : l ≤ N := (Finset.mem_range.mp hl).le
    have h1 : (l.factorial : ℝ) ≤ (N : ℝ) ^ l := by
      have : l.factorial ≤ l ^ l := Nat.factorial_le_pow l
      have h2 : l ^ l ≤ N ^ l := Nat.pow_le_pow_left hlN l
      exact_mod_cast this.trans h2
    calc (l.factorial : ℝ) * x ^ l ≤ (N : ℝ) ^ l * x ^ l :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hx l)
      _ = ((N : ℝ) * x) ^ l := by rw [mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ l := pow_le_pow_left₀ (by positivity) hN l
  calc ∑ l ∈ Finset.range N, (l.factorial : ℝ) * x ^ l
      ≤ ∑ l ∈ Finset.range N, (1 / 2 : ℝ) ^ l := Finset.sum_le_sum hterm
    _ ≤ 2 := sum_geometric_two_le N

/-- Sums of the Cauchy-type terms `G^{l+1} l! ρ^l`. -/
lemma sum_gevrey_pow_le {G ρ : ℝ} (hG : 0 ≤ G) (hρ : 0 ≤ ρ) (N : ℕ)
    (hN : (N : ℝ) * (G * ρ) ≤ 1 / 2) :
    ∑ l ∈ Finset.range N, G ^ (l + 1) * (l.factorial : ℝ) * ρ ^ l ≤ 2 * G := by
  have h := sum_fact_mul_pow_le (mul_nonneg hG hρ) N hN
  have : ∑ l ∈ Finset.range N, G ^ (l + 1) * (l.factorial : ℝ) * ρ ^ l =
      G * ∑ l ∈ Finset.range N, (l.factorial : ℝ) * (G * ρ) ^ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow, pow_succ]
    ring
  rw [this]
  nlinarith

/-- Taylor tail of an entire function at a point inside a disc of radius `ρ` with `2‖x‖ ≤ ρ`. -/
lemma taylor_tail_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {x : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hx : 2 * ‖x‖ ≤ ρ) (hM : ∀ t : ℂ, ‖t‖ = ρ → ‖F t‖ ≤ M) (J : ℕ) :
    ‖F x - ∑ k ∈ Finset.range J, (k.factorial : ℂ)⁻¹ * iteratedDeriv k F 0 * x ^ k‖ ≤
      2 * M * (1 / 2) ^ J := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (ρ : ℂ) (by simp [abs_of_pos hρ]))
  have hT : ∀ k : ℕ, ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k F 0 * x ^ k‖ ≤ M * (1 / 2) ^ k := by
    intro k
    have hc := norm_iteratedDeriv_le_of_sphere hF k hρ hM
    have hxk : ‖x‖ / ρ ≤ 1 / 2 := by
      rw [div_le_iff₀ hρ]; linarith
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    calc ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k F 0 * x ^ k‖
        = ‖iteratedDeriv k F 0‖ / k.factorial * ‖x‖ ^ k := by
          rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
          ring
      _ ≤ (k.factorial * M / ρ ^ k) / k.factorial * ‖x‖ ^ k := by
          gcongr
      _ = M * (‖x‖ / ρ) ^ k := by
          rw [div_pow]; field_simp
      _ ≤ M * (1 / 2) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxk k) hM0
  have hsum := Complex.hasSum_taylorSeries_of_entire hF 0 x
  have hsum' : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0 * x ^ n) (F x) := by
    convert hsum using 2 with n
    · simp [smul_eq_mul]; ring
  have htail := (hasSum_nat_add_iff' J).mpr hsum'
  have hgeom : HasSum (fun n : ℕ => M * (1 / 2) ^ J * (1 / 2 : ℝ) ^ n)
      (M * (1 / 2) ^ J * 2) := by
    have := hasSum_geometric_two
    exact this.mul_left (M * (1 / 2) ^ J)
  have hbound := HasSum.norm_le_of_bounded htail hgeom (fun n => by
    calc ‖((n + J).factorial : ℂ)⁻¹ * iteratedDeriv (n + J) F 0 * x ^ (n + J)‖ ≤ M * (1 / 2) ^ (n + J) := hT (n + J)
      _ = M * (1 / 2) ^ J * (1 / 2) ^ n := by rw [pow_add]; ring)
  calc ‖F x - ∑ k ∈ Finset.range J, (k.factorial : ℂ)⁻¹ * iteratedDeriv k F 0 * x ^ k‖
      ≤ M * (1 / 2) ^ J * 2 := hbound
    _ = 2 * M * (1 / 2) ^ J := by ring


/-- The exponent bound `L = 4 |c| G` used for all exponential estimates. -/
def oeL (c : ℂ) (G : ℝ) : ℝ := 4 * ‖c‖ * G

/-- The Gevrey constant of the new outer series. -/
def oeGp (c : ℂ) (G : ℝ) : ℝ := Real.exp 2 * (Real.exp (3 * oeL c G) + 2 * G + 1)

/-- The new outer series: coefficients of `exp (c · ∑ o_i t^i)`. -/
def oeOuter {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) : ℂ :=
  ((j.factorial : ℂ))⁻¹ * oeDer c (fun i => O.outer i q ζ w) j

/-- Truncated formal series of the outer series, as a function of the small variable. -/
def oePhi {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (N : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (s : ℂ) (i : ℕ) : ℂ :=
  oePoly 1 (fun l => O.outerFormal i l ζ w) N s

/-- The new formal coefficients: Taylor coefficients in the small variable. -/
def oeFormal {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j k : ℕ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) : ℂ :=
  ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun s => ((j.factorial : ℂ))⁻¹ *
    oeDer c (fun i => oePhi O (k + 1) ζ w s i) j) 0

lemma oeGp_one_le (c : ℂ) (G : ℝ) (hG : 1 ≤ G) : 1 ≤ oeGp c G := by
  unfold oeGp
  have h1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have h2 : 0 ≤ Real.exp (3 * oeL c G) := (Real.exp_pos _).le
  nlinarith

lemma exp_mul_exp1_le_oeGp (c : ℂ) (G : ℝ) (hG : 1 ≤ G) :
    Real.exp (oeL c G) * Real.exp 1 ≤ oeGp c G := by
  unfold oeGp
  have hL : 0 ≤ oeL c G := by unfold oeL; positivity
  have h1 : Real.exp (oeL c G) ≤ Real.exp (3 * oeL c G) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have h3 : 0 ≤ Real.exp (3 * oeL c G) := (Real.exp_pos _).le
  have h4 : 0 < Real.exp 2 := Real.exp_pos 2
  have h5 : Real.exp 1 ≤ Real.exp 2 * 1 := by linarith [Real.exp_pos 1]
  nlinarith [Real.exp_pos 1, Real.exp_pos 2]

lemma two_mul_exp1_le_oeGp (c : ℂ) (G : ℝ) (hG : 1 ≤ G) :
    2 * Real.exp 1 * G ≤ oeGp c G := by
  unfold oeGp
  have h1 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have h2 : 0 ≤ Real.exp (3 * oeL c G) := (Real.exp_pos _).le
  have h3 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  nlinarith [Real.exp_pos 2]

/-- `(2 G (j+1))^j ≤ e (2 e G)^j j!`. -/
lemma pow_two_mul_succ_le (G : ℝ) (hG : 0 ≤ G) (j : ℕ) :
    (2 * G * ((j : ℝ) + 1)) ^ j ≤ Real.exp 1 * (2 * Real.exp 1 * G) ^ j * (j.factorial : ℝ) := by
  have h1 : ((j : ℝ) + 1) ^ j ≤ Real.exp ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    have := Real.pow_div_factorial_le_exp (x := (j : ℝ) + 1) (by positivity) j
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    rw [div_le_iff₀ hf] at this
    linarith
  have hexp : Real.exp ((j : ℝ) + 1) = Real.exp 1 * Real.exp j := by
    rw [← Real.exp_add]; ring_nf
  have hexpj : Real.exp (j : ℝ) = Real.exp 1 ^ j := by
    rw [← Real.exp_nat_mul]; ring_nf
  calc (2 * G * ((j : ℝ) + 1)) ^ j = (2 * G) ^ j * ((j : ℝ) + 1) ^ j := by rw [mul_pow]
    _ ≤ (2 * G) ^ j * (Real.exp ((j : ℝ) + 1) * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp 1 * (2 * Real.exp 1 * G) ^ j * (j.factorial : ℝ) := by
        rw [hexp, mul_pow, hexpj]; ring

lemma norm_oePoly_le' (c : ℂ) (a : ℕ → ℂ) (B : ℕ → ℝ) (N : ℕ) (ha : ∀ i ∈ Finset.range N, ‖a i‖ ≤ B i)
    (t : ℂ) : ‖oePoly c a N t‖ ≤ ‖c‖ * ∑ i ∈ Finset.range N, B i * ‖t‖ ^ i := by
  unfold oePoly
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (ha i hi) (by positivity)

/-- Bounds on `oePhi`: the truncated formal series is bounded on a disc of small radius. -/
lemma norm_oePhi_le {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (N : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (hζ : ζ ∈ Metric.ball 0 O.formalRadius) (hw : w ∈ room) (i : ℕ)
    (s : ℂ) {ρ : ℝ} (hs : ‖s‖ = ρ) (hN : (N : ℝ) * (O.gevrey * ρ) ≤ 1 / 2) :
    ‖oePhi O N ζ w s i‖ ≤ 2 * O.gevrey ^ (i + 1) * (i.factorial : ℝ) := by
  have hG0 : 0 ≤ O.gevrey := by linarith [O.one_le_gevrey]
  have hρ : 0 ≤ ρ := hs ▸ norm_nonneg s
  unfold oePhi oePoly
  rw [one_mul]
  have hterm : ∀ l ∈ Finset.range N, ‖O.outerFormal i l ζ w * s ^ l‖ ≤
      O.gevrey ^ (i + 1) * (i.factorial : ℝ) * ((l.factorial : ℝ) * (O.gevrey * ρ) ^ l) := by
    intro l _
    rw [norm_mul, norm_pow, hs]
    have h1 := O.outerFormal_bound i l ζ w hζ hw
    have h2 : O.gevrey ^ (i + l + 1) * (i.factorial : ℝ) * (l.factorial : ℝ) * ρ ^ l =
        O.gevrey ^ (i + 1) * (i.factorial : ℝ) * ((l.factorial : ℝ) * (O.gevrey * ρ) ^ l) := by
      rw [mul_pow, show i + l + 1 = (i + 1) + l by ring, pow_add]; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ l)
  have hsum := sum_fact_mul_pow_le (mul_nonneg hG0 hρ) N hN
  calc ‖∑ l ∈ Finset.range N, O.outerFormal i l ζ w * s ^ l‖
      ≤ ∑ l ∈ Finset.range N, ‖O.outerFormal i l ζ w * s ^ l‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.range N, O.gevrey ^ (i + 1) * (i.factorial : ℝ) *
          ((l.factorial : ℝ) * (O.gevrey * ρ) ^ l) := Finset.sum_le_sum hterm
    _ = O.gevrey ^ (i + 1) * (i.factorial : ℝ) *
          ∑ l ∈ Finset.range N, (l.factorial : ℝ) * (O.gevrey * ρ) ^ l := by
        rw [Finset.mul_sum]
    _ ≤ O.gevrey ^ (i + 1) * (i.factorial : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * O.gevrey ^ (i + 1) * (i.factorial : ℝ) := by ring

/-- Bound for the new outer coefficients. -/
lemma oeOuter_norm_le {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ : ζ ∈ Metric.ball 0 (2 * r))
    (hw : w ∈ room) :
    ‖oeOuter O c j q ζ w‖ ≤ Real.exp (oeL c O.gevrey) * (2 * O.gevrey * ((j : ℝ) + 1)) ^ j := by
  have hG1 : 1 ≤ O.gevrey := O.one_le_gevrey
  have hG0 : 0 < O.gevrey := by linarith
  set G := O.gevrey with hGdef
  set ρ : ℝ := 1 / (2 * G * ((j : ℝ) + 1)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hN : ((j + 1 : ℕ) : ℝ) * (G * ρ) ≤ 1 / 2 := by
    rw [hρdef]; push_cast; field_simp; linarith
  have hL : ∀ t : ℂ, ‖t‖ = ρ → ‖oePoly c (fun i => O.outer i q ζ w) (j + 1) t‖ ≤ oeL c G := by
    intro t ht
    have h1 := norm_oePoly_le' c (fun i => O.outer i q ζ w) (fun i => G ^ (i + 1) * (i.factorial : ℝ))
      (j + 1) (fun i _ => O.outer_bound i q ζ w hq hζ hw) t
    rw [ht] at h1
    have h2 := sum_gevrey_pow_le hG0.le hρ.le (j + 1) hN
    have h3 : ∑ i ∈ Finset.range (j + 1), G ^ (i + 1) * (i.factorial : ℝ) * ρ ^ i ≤ 2 * G := h2
    have h4 : ∑ i ∈ Finset.range (j + 1), (G ^ (i + 1) * (i.factorial : ℝ)) * ρ ^ i ≤ 2 * G := by
      simpa [mul_assoc] using h3
    have h5 : ‖c‖ * ∑ i ∈ Finset.range (j + 1), (G ^ (i + 1) * (i.factorial : ℝ)) * ρ ^ i ≤
        ‖c‖ * (2 * G) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    unfold oeL
    nlinarith [norm_nonneg c]
  have hD := norm_oeDer_le c (fun i => O.outer i q ζ w) (j + 1) j (Nat.lt_succ_self j) hρ hL
  unfold oeOuter
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  calc (j.factorial : ℝ)⁻¹ * ‖oeDer c (fun i => O.outer i q ζ w) j‖
      ≤ (j.factorial : ℝ)⁻¹ * ((j.factorial : ℝ) * Real.exp (oeL c G) / ρ ^ j) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ = Real.exp (oeL c G) / ρ ^ j := by field_simp
    _ = Real.exp (oeL c G) * (2 * G * ((j : ℝ) + 1)) ^ j := by
        rw [hρdef, one_div_pow]
        field_simp


lemma oePoly_sub (c : ℂ) (a b : ℕ → ℂ) (N : ℕ) (t : ℂ) :
    oePoly c a N t - oePoly c b N t = oePoly c (fun i => a i - b i) N t := by
  unfold oePoly
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

lemma differentiable_oePhi {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (N : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (i : ℕ) :
    Differentiable ℂ (fun s => oePhi O N ζ w s i) :=
  differentiable_oePoly 1 _ N

lemma vanishTo_phi_sub {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (i k : ℕ) :
    ∀ J : ℕ, k + 1 ≤ J → VanishTo (k + 1) (fun s => oePhi O J ζ w s i - oePhi O (k + 1) ζ w s i) := by
  intro J hJ
  induction J, hJ using Nat.le_induction with
  | base =>
    have : (fun s => oePhi O (k + 1) ζ w s i - oePhi O (k + 1) ζ w s i) = fun _ => (0 : ℂ) := by
      funext s; simp
    rw [this]
    intro k' _
    simp
  | succ J hJ ih =>
    have hfun : (fun s => oePhi O (J + 1) ζ w s i - oePhi O (k + 1) ζ w s i) = fun s =>
        (oePhi O J ζ w s i - oePhi O (k + 1) ζ w s i) + O.outerFormal i J ζ w * s ^ J := by
      funext s
      unfold oePhi oePoly
      rw [Finset.sum_range_succ]
      ring
    rw [hfun]
    refine VanishTo.add ih (VanishTo.pow_of_le _ hJ) ?_ ?_
    · exact (differentiable_oePhi O J ζ w i).sub (differentiable_oePhi O (k + 1) ζ w i)
    · fun_prop

/-- Coefficient-level truncation: the Taylor coefficients below `J` of `A_J` are the formal ones. -/
lemma iteratedDeriv_oeA_eq {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j k J : ℕ) (hkJ : k + 1 ≤ J)
    (ζ : Fin 5 → ℂ) (w : ComplexSpace a) :
    iteratedDeriv k (fun s => ((j.factorial : ℂ))⁻¹ * oeDer c (fun i => oePhi O J ζ w s i) j) 0 =
      iteratedDeriv k (fun s => ((j.factorial : ℂ))⁻¹ * oeDer c (fun i => oePhi O (k + 1) ζ w s i) j) 0 := by
  have hV : VanishTo (k + 1) (fun s => ((j.factorial : ℂ))⁻¹ *
      oeDer c (fun i => oePhi O J ζ w s i) j - ((j.factorial : ℂ))⁻¹ *
      oeDer c (fun i => oePhi O (k + 1) ζ w s i) j) := by
    have h1 := vanishTo_oeDer_sub c (a := fun i s => oePhi O J ζ w s i)
      (b := fun i s => oePhi O (k + 1) ζ w s i) (fun i => differentiable_oePhi O J ζ w i)
      (fun i => differentiable_oePhi O (k + 1) ζ w i) (k + 1) j
      (fun i hi => vanishTo_phi_sub O ζ w i k J hkJ)
    have h2 := VanishTo.const_mul ((j.factorial : ℂ))⁻¹ h1
      ((differentiable_oeDer (fun i => differentiable_oePhi O J ζ w i) c j).sub
        (differentiable_oeDer (fun i => differentiable_oePhi O (k + 1) ζ w i) c j))
    have hfun : (fun s => ((j.factorial : ℂ))⁻¹ * (oeDer c (fun i => oePhi O J ζ w s i) j -
        oeDer c (fun i => oePhi O (k + 1) ζ w s i) j)) = fun s => ((j.factorial : ℂ))⁻¹ *
        oeDer c (fun i => oePhi O J ζ w s i) j - ((j.factorial : ℂ))⁻¹ *
        oeDer c (fun i => oePhi O (k + 1) ζ w s i) j := by
      funext s; ring
    rw [← hfun]
    exact h2
  have hFd : Differentiable ℂ (fun s => ((j.factorial : ℂ))⁻¹ *
      oeDer c (fun i => oePhi O J ζ w s i) j) :=
    ((differentiable_oeDer (fun i => differentiable_oePhi O J ζ w i) c j)).const_mul _
  have hGd : Differentiable ℂ (fun s => ((j.factorial : ℂ))⁻¹ *
      oeDer c (fun i => oePhi O (k + 1) ζ w s i) j) :=
    ((differentiable_oeDer (fun i => differentiable_oePhi O (k + 1) ζ w i) c j)).const_mul _
  have h0 := hV k (Nat.lt_succ_self k)
  have hsub := iteratedDeriv_sub (contDiffAt_of_inf (contDiff_of_differentiable hFd) k 0)
    (contDiffAt_of_inf (contDiff_of_differentiable hGd) k 0)
  have h1 : iteratedDeriv k (fun s => ((j.factorial : ℂ))⁻¹ *
      oeDer c (fun i => oePhi O J ζ w s i) j - ((j.factorial : ℂ))⁻¹ *
      oeDer c (fun i => oePhi O (k + 1) ζ w s i) j) 0 = 0 := h0
  have h2 : iteratedDeriv k (fun s => ((j.factorial : ℂ))⁻¹ *
      oeDer c (fun i => oePhi O J ζ w s i) j - ((j.factorial : ℂ))⁻¹ *
      oeDer c (fun i => oePhi O (k + 1) ζ w s i) j) 0 =
      iteratedDeriv k (fun s => ((j.factorial : ℂ))⁻¹ *
        oeDer c (fun i => oePhi O J ζ w s i) j) 0 -
      iteratedDeriv k (fun s => ((j.factorial : ℂ))⁻¹ *
        oeDer c (fun i => oePhi O (k + 1) ζ w s i) j) 0 := hsub
  rw [h2] at h1
  exact sub_eq_zero.mp h1


/-- The exponential of the truncated outer sum has the new outer coefficients as Taylor coefficients,
up to the tail at `x = Q⁻¹`: the core of the link. -/
lemma oe_exp_taylor_tail {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ : ζ ∈ Metric.ball 0 (2 * r)) (hw : w ∈ room)
    (J : ℕ) (x : ℂ) (hJ : 1 ≤ J) (hx : 2 * ‖x‖ ≤ 1 / (4 * O.gevrey * J)) :
    ‖Complex.exp (c * ∑ i ∈ Finset.range J, O.outer i q ζ w * x ^ i) -
        ∑ k ∈ Finset.range J, oeOuter O c k q ζ w * x ^ k‖ ≤
      2 * Real.exp (oeL c O.gevrey) * (1 / 2) ^ J := by
  have hG1 : 1 ≤ O.gevrey := O.one_le_gevrey
  have hG0 : 0 < O.gevrey := by linarith
  set G := O.gevrey with hGdef
  set ρ : ℝ := 1 / (4 * G * J) with hρdef
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hρ : 0 < ρ := by positivity
  have hN : (J : ℝ) * (G * ρ) ≤ 1 / 4 := by
    rw [hρdef]; field_simp; linarith
  have hL : ∀ t : ℂ, ‖t‖ = ρ → ‖oePoly c (fun i => O.outer i q ζ w) J t‖ ≤ oeL c G := by
    intro t ht
    have h1 := norm_oePoly_le' c (fun i => O.outer i q ζ w) (fun i => G ^ (i + 1) * (i.factorial : ℝ))
      J (fun i _ => O.outer_bound i q ζ w hq hζ hw) t
    rw [ht] at h1
    have h2 := sum_gevrey_pow_le hG0.le hρ.le J (by linarith)
    have h4 : ∑ i ∈ Finset.range J, (G ^ (i + 1) * (i.factorial : ℝ)) * ρ ^ i ≤ 2 * G := by
      simpa [mul_assoc] using h2
    have h5 : ‖c‖ * ∑ i ∈ Finset.range J, (G ^ (i + 1) * (i.factorial : ℝ)) * ρ ^ i ≤ ‖c‖ * (2 * G) :=
      mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    unfold oeL
    nlinarith [norm_nonneg c]
  have hE : Differentiable ℂ (fun t => Complex.exp (oePoly c (fun i => O.outer i q ζ w) J t)) :=
    (differentiable_oePoly c _ J).cexp
  have hM : ∀ t : ℂ, ‖t‖ = ρ → ‖Complex.exp (oePoly c (fun i => O.outer i q ζ w) J t)‖ ≤ Real.exp (oeL c G) := by
    intro t ht
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hL t ht))
  have htail := taylor_tail_le hE hρ (x := x) (by rw [hρdef]; exact hx) hM J
  -- identify the Taylor coefficients below `J` with the new outer coefficients
  have hcoef : ∀ k ∈ Finset.range J, (k.factorial : ℂ)⁻¹ * iteratedDeriv k
      (fun t => Complex.exp (oePoly c (fun i => O.outer i q ζ w) J t)) 0 = oeOuter O c k q ζ w := by
    intro k hk
    have hkJ : k < J := Finset.mem_range.mp hk
    rw [iteratedDeriv_exp_oePoly c _ k J hkJ]
    rfl
  have hsum : ∑ k ∈ Finset.range J, (k.factorial : ℂ)⁻¹ * iteratedDeriv k
      (fun t => Complex.exp (oePoly c (fun i => O.outer i q ζ w) J t)) 0 * x ^ k =
      ∑ k ∈ Finset.range J, oeOuter O c k q ζ w * x ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← hcoef k hk]
  have hexp : Complex.exp (c * ∑ i ∈ Finset.range J, O.outer i q ζ w * x ^ i) =
      Complex.exp (oePoly c (fun i => O.outer i q ζ w) J x) := by
    unfold oePoly; rfl
  rw [hexp, ← hsum]
  exact htail


lemma oe_outer_analytic {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => oeOuter O c j p.1 p.2.1 p.2.2)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room) := by
  intro x hx
  have hfun : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => oeOuter O c j p.1 p.2.1 p.2.2) =
      fun p => ((j.factorial : ℂ))⁻¹ * oeDer c (fun i => O.outer i p.1 p.2.1 p.2.2) j := rfl
  rw [hfun]
  exact analyticAt_const.mul (analyticAt_oeDer c (fun i (p : ℂ × (Fin 5 → ℂ) × ComplexSpace a) => O.outer i p.1 p.2.1 p.2.2)
    (fun i => O.outer_analytic i x hx) j)

lemma oe_formal_analytic {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j k : ℕ) :
    AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => oeFormal O c j k p.1 p.2)
      (Metric.ball 0 O.formalRadius ×ˢ room) := by
  intro x hx
  have hcoef : ∀ i l, AnalyticAt ℂ (fun y : (Fin 5 → ℂ) × ComplexSpace a =>
      iteratedDeriv l (fun s => oePhi O (k + 1) y.1 y.2 s i) 0) x := by
    intro i l
    have hfun : (fun y : (Fin 5 → ℂ) × ComplexSpace a =>
        iteratedDeriv l (fun s => oePhi O (k + 1) y.1 y.2 s i) 0) = fun y =>
        if l < k + 1 then (1 * ((l.factorial : ℂ) * O.outerFormal i l y.1 y.2)) else 0 := by
      funext y
      unfold oePhi
      rw [iteratedDeriv_oePoly]
    rw [hfun]
    split_ifs
    · exact analyticAt_const.mul (analyticAt_const.mul (O.outerFormal_analytic i l x hx))
    · exact analyticAt_const
  have hX := analyticAt_iteratedDeriv_oeDer (E := (Fin 5 → ℂ) × ComplexSpace a) (x0 := x) c
    (fun i s y => oePhi O (k + 1) y.1 y.2 s i)
    (fun i y => differentiable_oePhi O (k + 1) y.1 y.2 i) hcoef j k
  have hfun2 : (fun y : (Fin 5 → ℂ) × ComplexSpace a => oeFormal O c j k y.1 y.2) = fun y =>
      ((k.factorial : ℂ))⁻¹ * (((j.factorial : ℂ))⁻¹ *
        iteratedDeriv k (fun s => oeDer c (fun i => oePhi O (k + 1) y.1 y.2 s i) j) 0) := by
    funext y
    unfold oeFormal
    rw [iteratedDeriv_const_mul _ (contDiffAt_of_inf (contDiff_of_differentiable
      (differentiable_oeDer (fun i => differentiable_oePhi O (k + 1) y.1 y.2 i) c j)) k 0)]
  rw [hfun2]
  exact analyticAt_const.mul (analyticAt_const.mul hX)

lemma oe_outer_bound {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ : ζ ∈ Metric.ball 0 (2 * r))
    (hw : w ∈ room) :
    ‖oeOuter O c j q ζ w‖ ≤ oeGp c O.gevrey ^ (j + 1) * (j.factorial : ℝ) := by
  have hG1 : 1 ≤ O.gevrey := O.one_le_gevrey
  have hG0 : 0 ≤ O.gevrey := by linarith
  have h1 := oeOuter_norm_le O c j q ζ w hq hζ hw
  have h2 := pow_two_mul_succ_le O.gevrey hG0 j
  have hfac : (0 : ℝ) ≤ j.factorial := Nat.cast_nonneg _
  have h3 : (Real.exp (oeL c O.gevrey) * Real.exp 1) * (2 * Real.exp 1 * O.gevrey) ^ j ≤
      oeGp c O.gevrey * oeGp c O.gevrey ^ j := by
    apply mul_le_mul (exp_mul_exp1_le_oeGp c O.gevrey hG1) _ (by positivity) (by
      have := oeGp_one_le c O.gevrey hG1; positivity)
    exact pow_le_pow_left₀ (by positivity) (two_mul_exp1_le_oeGp c O.gevrey hG1) j
  calc ‖oeOuter O c j q ζ w‖
      ≤ Real.exp (oeL c O.gevrey) * (2 * O.gevrey * ((j : ℝ) + 1)) ^ j := h1
    _ ≤ Real.exp (oeL c O.gevrey) * (Real.exp 1 * (2 * Real.exp 1 * O.gevrey) ^ j *
          (j.factorial : ℝ)) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = ((Real.exp (oeL c O.gevrey) * Real.exp 1) * (2 * Real.exp 1 * O.gevrey) ^ j) *
          (j.factorial : ℝ) := by ring
    _ ≤ (oeGp c O.gevrey * oeGp c O.gevrey ^ j) * (j.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right h3 hfac
    _ = oeGp c O.gevrey ^ (j + 1) * (j.factorial : ℝ) := by ring

lemma oeFormal_norm_le {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j k : ℕ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (hζ : ζ ∈ Metric.ball 0 O.formalRadius) (hw : w ∈ room) :
    ‖oeFormal O c j k ζ w‖ ≤
      Real.exp (oeL c O.gevrey) * (2 * O.gevrey * ((j : ℝ) + 1)) ^ j *
        (2 * O.gevrey * ((k : ℝ) + 1)) ^ k := by
  have hG1 : 1 ≤ O.gevrey := O.one_le_gevrey
  have hG0 : 0 < O.gevrey := by linarith
  set G := O.gevrey with hGdef
  set R : ℝ := 1 / (2 * G * ((k : ℝ) + 1)) with hRdef
  have hR : 0 < R := by positivity
  set A : ℂ → ℂ := fun s => ((j.factorial : ℂ))⁻¹ *
    oeDer c (fun i => oePhi O (k + 1) ζ w s i) j with hAdef
  have hA : Differentiable ℂ A :=
    (differentiable_oeDer (fun i => differentiable_oePhi O (k + 1) ζ w i) c j).const_mul _
  set ρt : ℝ := 1 / (2 * G * ((j : ℝ) + 1)) with hρtdef
  have hρt : 0 < ρt := by positivity
  have hNt : ((j + 1 : ℕ) : ℝ) * (G * ρt) ≤ 1 / 2 := by
    rw [hρtdef]; push_cast; field_simp; linarith
  have hNk : ((k + 1 : ℕ) : ℝ) * (G * R) ≤ 1 / 2 := by
    rw [hRdef]; push_cast; field_simp; linarith
  have hM : ∀ s : ℂ, ‖s‖ = R → ‖A s‖ ≤ Real.exp (oeL c G) * (2 * G * ((j : ℝ) + 1)) ^ j := by
    intro s hs
    have hL : ∀ t : ℂ, ‖t‖ = ρt → ‖oePoly c (fun i => oePhi O (k + 1) ζ w s i) (j + 1) t‖ ≤ oeL c G := by
      intro t ht
      have h1 := norm_oePoly_le' c (fun i => oePhi O (k + 1) ζ w s i)
        (fun i => 2 * G ^ (i + 1) * (i.factorial : ℝ)) (j + 1)
        (fun i _ => norm_oePhi_le O (k + 1) ζ w hζ hw i s hs hNk) t
      rw [ht] at h1
      have h2 := sum_gevrey_pow_le hG0.le hρt.le (j + 1) hNt
      have h4 : ∑ i ∈ Finset.range (j + 1), (2 * G ^ (i + 1) * (i.factorial : ℝ)) * ρt ^ i ≤ 4 * G := by
        have : ∑ i ∈ Finset.range (j + 1), (2 * G ^ (i + 1) * (i.factorial : ℝ)) * ρt ^ i =
            2 * ∑ i ∈ Finset.range (j + 1), G ^ (i + 1) * (i.factorial : ℝ) * ρt ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; linarith
      have h5 : ‖c‖ * ∑ i ∈ Finset.range (j + 1), (2 * G ^ (i + 1) * (i.factorial : ℝ)) * ρt ^ i ≤
          ‖c‖ * (4 * G) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      unfold oeL
      linarith
    have hD := norm_oeDer_le c (fun i => oePhi O (k + 1) ζ w s i) (j + 1) j (Nat.lt_succ_self j) hρt hL
    have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    simp only [hAdef, norm_mul, norm_inv, Complex.norm_natCast]
    calc (j.factorial : ℝ)⁻¹ * ‖oeDer c (fun i => oePhi O (k + 1) ζ w s i) j‖
        ≤ (j.factorial : ℝ)⁻¹ * ((j.factorial : ℝ) * Real.exp (oeL c G) / ρt ^ j) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = Real.exp (oeL c G) / ρt ^ j := by field_simp
      _ = Real.exp (oeL c G) * (2 * G * ((j : ℝ) + 1)) ^ j := by
          rw [hρtdef, one_div_pow]
          field_simp
  have hC := norm_iteratedDeriv_le_of_sphere hA k hR hM
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold oeFormal
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k A 0‖
      ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * (Real.exp (oeL c G) * (2 * G * ((j : ℝ) + 1)) ^ j) / R ^ k) :=
        mul_le_mul_of_nonneg_left hC (by positivity)
    _ = Real.exp (oeL c G) * (2 * G * ((j : ℝ) + 1)) ^ j * (2 * G * ((k : ℝ) + 1)) ^ k := by
        rw [hRdef, one_div_pow]
        field_simp


lemma oeA_norm_le {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j N : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (hζ : ζ ∈ Metric.ball 0 O.formalRadius) (hw : w ∈ room) (s : ℂ) {R : ℝ} (hs : ‖s‖ = R)
    (hN : (N : ℝ) * (O.gevrey * R) ≤ 1 / 2) :
    ‖((j.factorial : ℂ))⁻¹ * oeDer c (fun i => oePhi O N ζ w s i) j‖ ≤
      Real.exp (oeL c O.gevrey) * (2 * O.gevrey * ((j : ℝ) + 1)) ^ j := by
  have hG1 : 1 ≤ O.gevrey := O.one_le_gevrey
  have hG0 : 0 < O.gevrey := by linarith
  set G := O.gevrey with hGdef
  set ρt : ℝ := 1 / (2 * G * ((j : ℝ) + 1)) with hρtdef
  have hρt : 0 < ρt := by positivity
  have hNt : ((j + 1 : ℕ) : ℝ) * (G * ρt) ≤ 1 / 2 := by
    rw [hρtdef]; push_cast; field_simp; linarith
  have hL : ∀ t : ℂ, ‖t‖ = ρt → ‖oePoly c (fun i => oePhi O N ζ w s i) (j + 1) t‖ ≤ oeL c G := by
    intro t ht
    have h1 := norm_oePoly_le' c (fun i => oePhi O N ζ w s i)
      (fun i => 2 * G ^ (i + 1) * (i.factorial : ℝ)) (j + 1)
      (fun i _ => norm_oePhi_le O N ζ w hζ hw i s hs hN) t
    rw [ht] at h1
    have h2 := sum_gevrey_pow_le hG0.le hρt.le (j + 1) hNt
    have h4 : ∑ i ∈ Finset.range (j + 1), (2 * G ^ (i + 1) * (i.factorial : ℝ)) * ρt ^ i ≤ 4 * G := by
      have : ∑ i ∈ Finset.range (j + 1), (2 * G ^ (i + 1) * (i.factorial : ℝ)) * ρt ^ i =
          2 * ∑ i ∈ Finset.range (j + 1), G ^ (i + 1) * (i.factorial : ℝ) * ρt ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; linarith
    have h5 : ‖c‖ * ∑ i ∈ Finset.range (j + 1), (2 * G ^ (i + 1) * (i.factorial : ℝ)) * ρt ^ i ≤
        ‖c‖ * (4 * G) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    unfold oeL
    linarith
  have hD := norm_oeDer_le c (fun i => oePhi O N ζ w s i) (j + 1) j (Nat.lt_succ_self j) hρt hL
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (j.factorial : ℝ)⁻¹ * ‖oeDer c (fun i => oePhi O N ζ w s i) j‖
      ≤ (j.factorial : ℝ)⁻¹ * ((j.factorial : ℝ) * Real.exp (oeL c G) / ρt ^ j) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ = Real.exp (oeL c G) / ρt ^ j := by field_simp
    _ = Real.exp (oeL c G) * (2 * G * ((j : ℝ) + 1)) ^ j := by
        rw [hρtdef, one_div_pow]; field_simp

lemma oePhi_outer_sub_le {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j N : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (K d : ℝ) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hζ : ζ ∈ Metric.ball 0 (2 * r)) (hw : w ∈ room) (hK0 : 0 ≤ K)
    (hK : ∀ i ∈ Finset.range (j + 1), ‖O.outer i q ζ w - oePhi O N ζ w q⁻¹ i‖ ≤
      K * O.gevrey ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d * ‖q‖)))
    {ρt : ℝ} (hρdef : ρt = 1 / (2 * O.gevrey * ((j : ℝ) + 1)))
    (hρt : 0 < ρt) (hNt : ((j + 1 : ℕ) : ℝ) * (O.gevrey * ρt) ≤ 1 / 2)
    (hphi : ∀ t : ℂ, ‖t‖ = ρt → ‖oePoly c (fun i => oePhi O N ζ w q⁻¹ i) (j + 1) t‖ ≤ oeL c O.gevrey)
    (ho : ∀ t : ℂ, ‖t‖ = ρt → ‖oePoly c (fun i => O.outer i q ζ w) (j + 1) t‖ ≤ oeL c O.gevrey) :
    ‖oeOuter O c j q ζ w - ((j.factorial : ℂ))⁻¹ * oeDer c (fun i => oePhi O N ζ w q⁻¹ i) j‖ ≤
      Real.exp (3 * oeL c O.gevrey) * (‖c‖ * (K * Real.exp (-(d * ‖q‖)) * (2 * O.gevrey))) *
        (2 * O.gevrey * ((j : ℝ) + 1)) ^ j := by
  have hG1 : 1 ≤ O.gevrey := O.one_le_gevrey
  have hG0 : 0 ≤ O.gevrey := by linarith
  set G := O.gevrey with hGdef
  set ε : ℝ := ‖c‖ * (K * Real.exp (-(d * ‖q‖)) * (2 * G)) with hεdef
  have hdiff : ∀ t : ℂ, ‖t‖ = ρt → ‖oePoly c (fun i => O.outer i q ζ w) (j + 1) t -
      oePoly c (fun i => oePhi O N ζ w q⁻¹ i) (j + 1) t‖ ≤ ε := by
    intro t ht
    rw [oePoly_sub]
    have h1 := norm_oePoly_le' c (fun i => O.outer i q ζ w - oePhi O N ζ w q⁻¹ i)
      (fun i => K * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d * ‖q‖))) (j + 1)
      (fun i hi => by
        have := hK i hi
        calc ‖O.outer i q ζ w - oePhi O N ζ w q⁻¹ i‖ ≤ K * G ^ (i + 1) * (i.factorial : ℝ) *
              Real.exp (-(d * ‖q‖)) := this
          _ = K * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := rfl) t
    rw [ht] at h1
    have h2 := sum_gevrey_pow_le hG0 hρt.le (j + 1) hNt
    have h3 : ∑ i ∈ Finset.range (j + 1), (K * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d * ‖q‖))) *
        ρt ^ i ≤ K * Real.exp (-(d * ‖q‖)) * (2 * G) := by
      have : ∑ i ∈ Finset.range (j + 1), (K * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d * ‖q‖))) *
          ρt ^ i = K * Real.exp (-(d * ‖q‖)) * ∑ i ∈ Finset.range (j + 1),
            G ^ (i + 1) * (i.factorial : ℝ) * ρt ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    refine h1.trans ?_
    calc ‖c‖ * ∑ i ∈ Finset.range (j + 1), (K * G ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(d * ‖q‖))) *
          ρt ^ i ≤ ‖c‖ * (K * Real.exp (-(d * ‖q‖)) * (2 * G)) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ε := rfl
  have hD := norm_oeDer_sub_le c (fun i => O.outer i q ζ w) (fun i => oePhi O N ζ w q⁻¹ i) (j + 1) j
    (Nat.lt_succ_self j) hρt ho hphi hdiff
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  unfold oeOuter
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  calc (j.factorial : ℝ)⁻¹ * ‖oeDer c (fun i => O.outer i q ζ w) (j + 0) -
        oeDer c (fun i => oePhi O N ζ w q⁻¹ i) j‖
      ≤ (j.factorial : ℝ)⁻¹ * ((j.factorial : ℝ) * (Real.exp (3 * oeL c G) * ε) / ρt ^ j) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ = Real.exp (3 * oeL c G) * ε / ρt ^ j := by field_simp
    _ = Real.exp (3 * oeL c G) * ε * (2 * G * ((j : ℝ) + 1)) ^ j := by
        rw [hρdef, one_div_pow]; field_simp
    _ = Real.exp (3 * oeL c G) * (‖c‖ * (K * Real.exp (-(d * ‖q‖)) * (2 * G))) *
        (2 * G * ((j : ℝ) + 1)) ^ j := rfl


lemma oePhi_eq {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (N : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (s : ℂ) (i : ℕ) : oePhi O N ζ w s i = ∑ k ∈ Finset.range N, O.outerFormal i k ζ w * s ^ k := by
  unfold oePhi oePoly
  simp

lemma oePoly_outer_le {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ)
    (w : ComplexSpace a) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ : ζ ∈ Metric.ball 0 (2 * r))
    (hw : w ∈ room) {ρ : ℝ} (hρ : 0 < ρ) (hN : ((j + 1 : ℕ) : ℝ) * (O.gevrey * ρ) ≤ 1 / 2) :
    ∀ t : ℂ, ‖t‖ = ρ → ‖oePoly c (fun i => O.outer i q ζ w) (j + 1) t‖ ≤ oeL c O.gevrey := by
  intro t ht
  have hG0 : 0 ≤ O.gevrey := by linarith [O.one_le_gevrey]
  have h1 := norm_oePoly_le' c (fun i => O.outer i q ζ w) (fun i => O.gevrey ^ (i + 1) * (i.factorial : ℝ))
    (j + 1) (fun i _ => O.outer_bound i q ζ w hq hζ hw) t
  rw [ht] at h1
  have h2 := sum_gevrey_pow_le hG0 hρ.le (j + 1) hN
  have h5 : ‖c‖ * ∑ i ∈ Finset.range (j + 1), O.gevrey ^ (i + 1) * (i.factorial : ℝ) * ρ ^ i ≤
      ‖c‖ * (2 * O.gevrey) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  unfold oeL
  have h6 : ∑ i ∈ Finset.range (j + 1), (O.gevrey ^ (i + 1) * (i.factorial : ℝ)) * ρ ^ i =
      ∑ i ∈ Finset.range (j + 1), O.gevrey ^ (i + 1) * (i.factorial : ℝ) * ρ ^ i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h6] at h1
  nlinarith [norm_nonneg c]

lemma oePhi_poly_le {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j N : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (hζ : ζ ∈ Metric.ball 0 O.formalRadius) (hw : w ∈ room) (s : ℂ) {R : ℝ} (hs : ‖s‖ = R)
    (hN : (N : ℝ) * (O.gevrey * R) ≤ 1 / 2) {ρ : ℝ} (hρ : 0 < ρ)
    (hNt : ((j + 1 : ℕ) : ℝ) * (O.gevrey * ρ) ≤ 1 / 2) :
    ∀ t : ℂ, ‖t‖ = ρ → ‖oePoly c (fun i => oePhi O N ζ w s i) (j + 1) t‖ ≤ oeL c O.gevrey := by
  intro t ht
  have hG0 : 0 ≤ O.gevrey := by linarith [O.one_le_gevrey]
  have h1 := norm_oePoly_le' c (fun i => oePhi O N ζ w s i)
    (fun i => 2 * O.gevrey ^ (i + 1) * (i.factorial : ℝ)) (j + 1)
    (fun i _ => norm_oePhi_le O N ζ w hζ hw i s hs hN) t
  rw [ht] at h1
  have h2 := sum_gevrey_pow_le hG0 hρ.le (j + 1) hNt
  have h4 : ∑ i ∈ Finset.range (j + 1), (2 * O.gevrey ^ (i + 1) * (i.factorial : ℝ)) * ρ ^ i ≤
      4 * O.gevrey := by
    have : ∑ i ∈ Finset.range (j + 1), (2 * O.gevrey ^ (i + 1) * (i.factorial : ℝ)) * ρ ^ i =
        2 * ∑ i ∈ Finset.range (j + 1), O.gevrey ^ (i + 1) * (i.factorial : ℝ) * ρ ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; linarith
  have h5 : ‖c‖ * ∑ i ∈ Finset.range (j + 1), (2 * O.gevrey ^ (i + 1) * (i.factorial : ℝ)) * ρ ^ i ≤
      ‖c‖ * (4 * O.gevrey) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
  unfold oeL
  linarith

lemma oeL_nonneg (c : ℂ) (G : ℝ) (hG : 0 ≤ G) : 0 ≤ oeL c G := by
  unfold oeL
  exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg c)) hG

lemma exp_mul_exp2_le_oeGp (c : ℂ) (G : ℝ) (hG : 1 ≤ G) :
    Real.exp (oeL c G) * Real.exp 2 ≤ oeGp c G := by
  unfold oeGp
  have hL0 := oeL_nonneg c G (by linarith)
  have h1 : Real.exp (oeL c G) ≤ Real.exp (3 * oeL c G) :=
    Real.exp_le_exp.mpr (by linarith)
  have h0 : 0 < Real.exp 2 := Real.exp_pos 2
  have h2 := mul_le_mul_of_nonneg_right h1 h0.le
  nlinarith [Real.exp_pos (3 * oeL c G)]

lemma two_mul_pow_le_gp (c : ℂ) (G : ℝ) (hG1 : 1 ≤ G) (j : ℕ) :
    (2 * G * ((j : ℝ) + 1)) ^ j ≤ oeGp c G ^ (j + 1) * (j.factorial : ℝ) := by
  have hGp := oeGp_one_le c G hG1
  have h2 := pow_two_mul_succ_le G (by linarith) j
  have hL0 := oeL_nonneg c G (by linarith)
  have h1L : 1 ≤ Real.exp (oeL c G) := Real.one_le_exp hL0
  have he : Real.exp 1 ≤ oeGp c G := by
    calc Real.exp 1 = 1 * Real.exp 1 := (one_mul _).symm
      _ ≤ Real.exp (oeL c G) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right h1L (Real.exp_pos 1).le
      _ ≤ oeGp c G := exp_mul_exp1_le_oeGp c G hG1
  have h3 : Real.exp 1 * (2 * Real.exp 1 * G) ^ j ≤ oeGp c G ^ (j + 1) := by
    calc Real.exp 1 * (2 * Real.exp 1 * G) ^ j ≤ oeGp c G * oeGp c G ^ j :=
          mul_le_mul he (pow_le_pow_left₀ (by positivity) (two_mul_exp1_le_oeGp c G hG1) j)
            (by positivity) (zero_le_one.trans hGp)
      _ = oeGp c G ^ (j + 1) := by ring
  calc (2 * G * ((j : ℝ) + 1)) ^ j ≤ Real.exp 1 * (2 * Real.exp 1 * G) ^ j * (j.factorial : ℝ) := h2
    _ ≤ oeGp c G ^ (j + 1) * (j.factorial : ℝ) := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)

lemma oe_formal_bound {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) (j k : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (hζ : ζ ∈ Metric.ball 0 O.formalRadius) (hw : w ∈ room) :
    ‖oeFormal O c j k ζ w‖ ≤ oeGp c O.gevrey ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) := by
  have hG1 : 1 ≤ O.gevrey := O.one_le_gevrey
  have h := oeFormal_norm_le O c j k ζ w hζ hw
  have hA := pow_two_mul_succ_le O.gevrey (by linarith) j
  have hB := pow_two_mul_succ_le O.gevrey (by linarith) k
  have hGp := oeGp_one_le c O.gevrey hG1
  have hE : Real.exp (oeL c O.gevrey) * Real.exp 1 * Real.exp 1 ≤ oeGp c O.gevrey := by
    have h2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc Real.exp (oeL c O.gevrey) * Real.exp 1 * Real.exp 1
        = Real.exp (oeL c O.gevrey) * (Real.exp 1 * Real.exp 1) := by ring
      _ = Real.exp (oeL c O.gevrey) * Real.exp 2 := by rw [h2]
      _ ≤ oeGp c O.gevrey := exp_mul_exp2_le_oeGp c O.gevrey hG1
  have hT : 2 * Real.exp 1 * O.gevrey ≤ oeGp c O.gevrey := two_mul_exp1_le_oeGp c O.gevrey hG1
  calc ‖oeFormal O c j k ζ w‖
      ≤ Real.exp (oeL c O.gevrey) * (2 * O.gevrey * ((j : ℝ) + 1)) ^ j *
          (2 * O.gevrey * ((k : ℝ) + 1)) ^ k := h
    _ ≤ Real.exp (oeL c O.gevrey) * (Real.exp 1 * (2 * Real.exp 1 * O.gevrey) ^ j * (j.factorial : ℝ)) *
          (Real.exp 1 * (2 * Real.exp 1 * O.gevrey) ^ k * (k.factorial : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le) hB
          (by positivity) (by positivity)
    _ = (Real.exp (oeL c O.gevrey) * Real.exp 1 * Real.exp 1) * (2 * Real.exp 1 * O.gevrey) ^ (j + k) *
          ((j.factorial : ℝ) * (k.factorial : ℝ)) := by ring_nf
    _ ≤ (oeGp c O.gevrey * oeGp c O.gevrey ^ (j + k)) * ((j.factorial : ℝ) * (k.factorial : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul hE _ (by positivity) (zero_le_one.trans hGp)
        exact pow_le_pow_left₀ (by positivity) hT (j + k)
    _ = oeGp c O.gevrey ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) := by ring


lemma ball_two_subset_formal {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) {ζ : Fin 5 → ℂ} (h : ζ ∈ Metric.ball 0 (2 * r)) :
    ζ ∈ Metric.ball 0 O.formalRadius := by
  rw [Metric.mem_ball, dist_zero_right] at h ⊢
  have h0 := norm_nonneg ζ
  have hr : 0 < r := by linarith
  linarith [O.formalRadius_gt]


lemma half_pow_le_exp_neg (J : ℕ) (x : ℝ) (hx : x ≤ (J : ℝ)) (hx0 : 0 ≤ x) :
    (1 / 2 : ℝ) ^ J ≤ Real.exp (-(Real.log 2 * x)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 / 2 : ℝ) ^ J = Real.exp (-(Real.log 2) * J) := by
    rw [show -(Real.log 2) * (J : ℝ) = (J : ℝ) * (-(Real.log 2)) by ring, Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num [one_div]
  rw [h1]
  apply Real.exp_le_exp.mpr
  nlinarith

lemma oe_outer_formal {a : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuter r θ₀ α₀ room upper) (c : ℂ) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖oeOuter O c j q ζ w - ∑ k ∈ Finset.range J, oeFormal O c j k ζ w * q⁻¹ ^ k‖ ≤
            constant * oeGp c O.gevrey ^ (j + 1) * (j.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
  obtain ⟨p₀, hp₀, hO⟩ := O.outer_formal
  have hG1 : 1 ≤ O.gevrey := O.one_le_gevrey
  have hG0 : 0 < O.gevrey := by linarith
  refine ⟨min p₀ (1 / (8 * O.gevrey)), lt_min hp₀ (by positivity), fun p hp hpp => ?_⟩
  have hpp₀ : p ≤ p₀ := le_trans hpp (min_le_left _ _)
  have hp8 : p ≤ 1 / (8 * O.gevrey) := le_trans hpp (min_le_right _ _)
  obtain ⟨dO, KO, hdO, hKO, hK⟩ := hO p hp hpp₀
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set d' : ℝ := min dO (Real.log 2 * p / 2) with hd'
  have hd'pos : 0 < d' := lt_min hdO (by positivity)
  have hL0 := oeL_nonneg c O.gevrey (by linarith)
  set Cst : ℝ := Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) +
    2 * Real.exp (oeL c O.gevrey) + 1 with hCst
  have hC1 : 0 ≤ Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) := by
    have := (Real.exp_pos (3 * oeL c O.gevrey)).le
    have : 0 ≤ ‖c‖ * KO * (2 * O.gevrey) := by
      have := norm_nonneg c; have := hKO.le; positivity
    positivity
  have hCst1 : 1 ≤ Cst := by
    have := (Real.exp_pos (oeL c O.gevrey)).le
    linarith
  refine ⟨d', Cst, hd'pos, by linarith, ?_⟩
  intro j q ζ w hq hζ hw J hJ1 hJ2
  by_cases hq0 : q = 0
  · subst hq0
    have hJ0 : J = 0 := by
      have h0 : (J : ℝ) ≤ 0 := by simpa using hJ2
      exact Nat.cast_nonpos.mp h0
    subst hJ0
    have hb := oe_outer_bound O c j 0 ζ w hq hζ hw
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, norm_zero, mul_zero, neg_zero,
      Real.exp_zero, mul_one]
    have hpos : 0 ≤ oeGp c O.gevrey ^ (j + 1) * (j.factorial : ℝ) := by
      have := oeGp_one_le c O.gevrey (by linarith); positivity
    nlinarith
  · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hJpos : (0 : ℝ) < J := by
      have := mul_pos hp hqpos; linarith
    set s0 : ℂ := q⁻¹ with hs0
    have hs0norm : ‖s0‖ = ‖q‖⁻¹ := by rw [hs0, norm_inv]
    set ρt : ℝ := 1 / (2 * O.gevrey * ((j : ℝ) + 1)) with hρt
    have hρtpos : 0 < ρt := by positivity
    have hNt : ((j + 1 : ℕ) : ℝ) * (O.gevrey * ρt) ≤ 1 / 2 := by
      rw [hρt]; push_cast; field_simp; linarith
    have hJG : (J : ℝ) * (O.gevrey * ‖s0‖) ≤ 1 / 4 := by
      rw [hs0norm]
      have h1 : (J : ℝ) / ‖q‖ ≤ p := by rw [div_le_iff₀ hqpos]; linarith
      have h2 : (J : ℝ) * (O.gevrey * ‖q‖⁻¹) = O.gevrey * ((J : ℝ) / ‖q‖) := by ring
      rw [h2]
      have h3 : O.gevrey * p ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left hp8 hG0.le
        have h8 : O.gevrey * (1 / (8 * O.gevrey)) = 1 / 8 := by field_simp
        linarith
      nlinarith
    have hKi : ∀ i ∈ Finset.range (j + 1), ‖O.outer i q ζ w - oePhi O J ζ w s0 i‖ ≤
        KO * O.gevrey ^ (i + 1) * (i.factorial : ℝ) * Real.exp (-(dO * ‖q‖)) := by
      intro i _
      rw [oePhi_eq]
      exact hK i q ζ w hq hζ hw J hJ1 hJ2
    have hζ' := ball_two_subset_formal O hζ
    have hphi := oePhi_poly_le O c j J ζ w hζ' hw s0 rfl (by linarith [hJG]) hρtpos hNt
    have ho := oePoly_outer_le O c j q ζ w hq hζ hw hρtpos hNt
    have hT1 := oePhi_outer_sub_le O c j J q ζ w KO dO hq hζ hw hKO.le hKi rfl hρtpos hNt hphi ho
    have hFd : Differentiable ℂ (fun s : ℂ => ((j.factorial : ℂ))⁻¹ *
        oeDer c (fun i => oePhi O J ζ w s i) j) :=
      (differentiable_oeDer (fun i => differentiable_oePhi O J ζ w i) c j).const_mul _
    have hMF : ∀ s : ℂ, ‖s‖ = 2 * ‖s0‖ → ‖((j.factorial : ℂ))⁻¹ *
        oeDer c (fun i => oePhi O J ζ w s i) j‖ ≤ Real.exp (oeL c O.gevrey) *
          (2 * O.gevrey * ((j : ℝ) + 1)) ^ j := by
      intro s hs
      exact oeA_norm_le O c j J ζ w hζ' hw s hs (by nlinarith [hJG])
    have hTail := taylor_tail_le hFd (x := s0) (ρ := 2 * ‖s0‖)
      (M := Real.exp (oeL c O.gevrey) * (2 * O.gevrey * ((j : ℝ) + 1)) ^ j)
      (by have := inv_pos.mpr hqpos; rw [hs0norm]; linarith) (le_of_eq (by ring)) hMF J
    have hsum : ∑ k ∈ Finset.range J, ((k.factorial : ℂ))⁻¹ * iteratedDeriv k
        (fun s : ℂ => ((j.factorial : ℂ))⁻¹ * oeDer c (fun i => oePhi O J ζ w s i) j) 0 * s0 ^ k =
        ∑ k ∈ Finset.range J, oeFormal O c j k ζ w * s0 ^ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkJ : k + 1 ≤ J := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      unfold oeFormal
      rw [iteratedDeriv_oeA_eq O c j k J hkJ ζ w]
    rw [hsum] at hTail
    have hcomb := norm_sub_le_norm_sub_add_norm_sub (oeOuter O c j q ζ w)
      (((j.factorial : ℂ))⁻¹ * oeDer c (fun i => oePhi O J ζ w s0 i) j)
      (∑ k ∈ Finset.range J, oeFormal O c j k ζ w * q⁻¹ ^ k)
    have hterm2 : ‖((j.factorial : ℂ))⁻¹ * oeDer c (fun i => oePhi O J ζ w s0 i) j -
        ∑ k ∈ Finset.range J, oeFormal O c j k ζ w * s0 ^ k‖ ≤
        2 * (Real.exp (oeL c O.gevrey) * (2 * O.gevrey * ((j : ℝ) + 1)) ^ j) * (1 / 2) ^ J := hTail
    set D : ℝ := min dO (Real.log 2 * p / 2) with hD
    have hE1 : Real.exp (-(dO * ‖q‖)) ≤ Real.exp (-(D * ‖q‖)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left dO (Real.log 2 * p / 2), norm_nonneg q])
    have hH : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(D * ‖q‖)) := by
      refine (half_pow_le_exp_neg J (p / 2 * ‖q‖) (by linarith) (by positivity)).trans
        (Real.exp_le_exp.mpr ?_)
      nlinarith [min_le_right dO (Real.log 2 * p / 2), norm_nonneg q]
    have hX := two_mul_pow_le_gp c O.gevrey hG1 j
    have hX0 : 0 ≤ (2 * O.gevrey * ((j : ℝ) + 1)) ^ j := by positivity
    set E' : ℝ := Real.exp (-(D * ‖q‖)) with hE'
    have hE'0 : 0 ≤ E' := (Real.exp_pos _).le
    have hA0 : 0 ≤ Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) := by
      have := norm_nonneg c; have := hKO.le; have := (Real.exp_pos (3 * oeL c O.gevrey)).le
      have : 0 ≤ 2 * O.gevrey := by linarith
      positivity
    have hT1'' : Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) *
        (2 * O.gevrey * ((j : ℝ) + 1)) ^ j * (1 : ℝ) ≥ 0 := by positivity
    have hT1' : Real.exp (3 * oeL c O.gevrey) * (‖c‖ * (KO * Real.exp (-(dO * ‖q‖)) * (2 * O.gevrey))) *
        (2 * O.gevrey * ((j : ℝ) + 1)) ^ j ≤
        Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) *
          (2 * O.gevrey * ((j : ℝ) + 1)) ^ j * E' := by
      have hw0 : 0 ≤ Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) *
          (2 * O.gevrey * ((j : ℝ) + 1)) ^ j := by positivity
      calc Real.exp (3 * oeL c O.gevrey) * (‖c‖ * (KO * Real.exp (-(dO * ‖q‖)) * (2 * O.gevrey))) *
            (2 * O.gevrey * ((j : ℝ) + 1)) ^ j
          = (Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) *
            (2 * O.gevrey * ((j : ℝ) + 1)) ^ j) * Real.exp (-(dO * ‖q‖)) := by ring
        _ ≤ (Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) *
            (2 * O.gevrey * ((j : ℝ) + 1)) ^ j) * E' := mul_le_mul_of_nonneg_left hE1 hw0
        _ = _ := by ring
    have hTot : ‖oeOuter O c j q ζ w - ∑ k ∈ Finset.range J, oeFormal O c j k ζ w * q⁻¹ ^ k‖ ≤
        (Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) +
          2 * (Real.exp (oeL c O.gevrey))) * (2 * O.gevrey * ((j : ℝ) + 1)) ^ j * E' := by
      have hT2 : ‖((j.factorial : ℂ))⁻¹ * oeDer c (fun i => oePhi O J ζ w s0 i) j -
          ∑ k ∈ Finset.range J, oeFormal O c j k ζ w * s0 ^ k‖ ≤
          2 * (Real.exp (oeL c O.gevrey) * (2 * O.gevrey * ((j : ℝ) + 1)) ^ j) * E' :=
        hterm2.trans (mul_le_mul_of_nonneg_left hH (by positivity))
      have h3 := hcomb.trans (add_le_add (hT1.trans hT1') hT2)
      calc _ ≤ _ := h3
        _ = _ := by ring
    have hCst' : Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) +
        2 * Real.exp (oeL c O.gevrey) ≤ Cst := by linarith
    have hC0 : 0 ≤ Real.exp (3 * oeL c O.gevrey) * (‖c‖ * KO * (2 * O.gevrey)) +
        2 * Real.exp (oeL c O.gevrey) := by linarith
    have hGp1 := oeGp_one_le c O.gevrey hG1
    have hXG : (2 * O.gevrey * ((j : ℝ) + 1)) ^ j ≤ oeGp c O.gevrey ^ (j + 1) * (j.factorial : ℝ) := hX
    calc _ ≤ _ := hTot
      _ ≤ Cst * (oeGp c O.gevrey ^ (j + 1) * (j.factorial : ℝ)) * E' := by
          apply mul_le_mul_of_nonneg_right _ hE'0
          exact mul_le_mul hCst' hXG hX0 (by linarith)
      _ = Cst * oeGp c O.gevrey ^ (j + 1) * (j.factorial : ℝ) * E' := by ring


lemma oe_link {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper →
      chargeArguments d q Q ∈ Metric.ball 0 (2 * r))
    {O : SlowChargeOuter r θ₀ α₀ room upper} {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (h : SlowChargeOuterLink d s₀ O f) (c : ℂ)
    {O' : SlowChargeOuter r θ₀ α₀ room upper}
    (hO' : ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      O'.outer j q ζ w = oeOuter O c j q ζ w) :
    SlowChargeOuterLink d s₀ O' (fun R q Q w => Complex.exp (c * f R q Q w)) := by
  obtain ⟨p₀, hp₀, hL⟩ := h
  have hG1 : 1 ≤ O.gevrey := O.one_le_gevrey
  have hG0 : 0 < O.gevrey := by linarith
  refine ⟨min p₀ (1 / (8 * O.gevrey)), lt_min hp₀ (by positivity), fun p hp hpp => ?_⟩
  have hpp₀ : p ≤ p₀ := le_trans hpp (min_le_left _ _)
  have hp8 : p ≤ 1 / (8 * O.gevrey) := le_trans hpp (min_le_right _ _)
  obtain ⟨T₁, d₁, C₁, hd₁, hC₁, hf⟩ := hL p hp hpp₀
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Lf : ℝ := ‖c‖ * (2 * O.gevrey + C₁) with hLf
  have hLf0 : 0 ≤ Lf := by rw [hLf]; have := norm_nonneg c; positivity
  set E0 : ℝ := ‖c‖ * C₁ * Real.exp (3 * Lf) + 2 * Real.exp (oeL c O.gevrey) + 1 with hE0def
  have hE0pos : 0 < E0 := by
    have := (Real.exp_pos (3 * Lf)).le
    have := (Real.exp_pos (oeL c O.gevrey)).le
    have := norm_nonneg c
    have : 0 ≤ ‖c‖ * C₁ * Real.exp (3 * Lf) := by positivity
    linarith
  refine ⟨max T₁ 1, min d₁ (Real.log 2 * p / 2), E0, lt_min hd₁ (by positivity), hE0pos, ?_⟩
  intro q Q hqQ hT w hw R hR1 hR2 hqR J hJ1 hJ2
  have hQ1 : 1 < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
  have hT1 : T₁ < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
  have hq_in : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hqQ.1, hqQ.2.2.2.1⟩
  have hζ := hargs q Q hqQ
  have hQpos : 0 < ‖Q‖ := by linarith
  have hJpos : (0 : ℝ) < J := by
    have := mul_pos hp hQpos; linarith
  have hJ1' : 1 ≤ J := by
    have : 0 < J := by exact_mod_cast hJpos
    omega
  set ζ := chargeArguments d q Q with hζdef
  set S := ∑ j ∈ Finset.range J, O.outer j q ζ w * Q⁻¹ ^ j with hS
  have hfS := hf q Q hqQ hT1 w hw R hR1 hR2 hqR J hJ1 hJ2
  have hSb : ‖S‖ ≤ 2 * O.gevrey := by
    have hx : 0 ≤ O.gevrey / ‖Q‖ := by positivity
    have hN : (J : ℝ) * (O.gevrey / ‖Q‖) ≤ 1 / 2 := by
      have h1 : (J : ℝ) / ‖Q‖ ≤ p := by rw [div_le_iff₀ hQpos]; linarith
      have h3 : O.gevrey * p ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left hp8 hG0.le
        have h8 : O.gevrey * (1 / (8 * O.gevrey)) = 1 / 8 := by field_simp
        linarith
      have h4 : (J : ℝ) * (O.gevrey / ‖Q‖) = O.gevrey * ((J : ℝ) / ‖Q‖) := by ring
      rw [h4]; nlinarith
    have h2 := sum_fact_mul_pow_le hx J hN
    calc ‖S‖ ≤ ∑ j ∈ Finset.range J, ‖O.outer j q ζ w * Q⁻¹ ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J, O.gevrey * ((j.factorial : ℝ) * (O.gevrey / ‖Q‖) ^ j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_pow, norm_inv]
          have hbd := O.outer_bound j q ζ w hq_in hζ hw
          calc ‖O.outer j q ζ w‖ * (‖Q‖⁻¹) ^ j ≤ O.gevrey ^ (j + 1) * (j.factorial : ℝ) * (‖Q‖⁻¹) ^ j :=
                mul_le_mul_of_nonneg_right hbd (by positivity)
            _ = O.gevrey * ((j.factorial : ℝ) * (O.gevrey / ‖Q‖) ^ j) := by
                rw [div_pow, pow_succ]; ring
      _ = O.gevrey * ∑ j ∈ Finset.range J, (j.factorial : ℝ) * (O.gevrey / ‖Q‖) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ O.gevrey * 2 := mul_le_mul_of_nonneg_left h2 hG0.le
      _ = 2 * O.gevrey := by ring
  have hfbd : ‖f R q Q w - S‖ ≤ C₁ * Real.exp (-(d₁ * ‖Q‖)) := hfS
  have hexp1 : Real.exp (-(d₁ * ‖Q‖)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg Q])
  have hf1 : ‖f R q Q w‖ ≤ 2 * O.gevrey + C₁ := by
    have h1 : ‖f R q Q w‖ ≤ ‖S‖ + ‖f R q Q w - S‖ := by
      calc ‖f R q Q w‖ = ‖S + (f R q Q w - S)‖ := by ring_nf
        _ ≤ ‖S‖ + ‖f R q Q w - S‖ := norm_add_le _ _
    have h2 : ‖f R q Q w - S‖ ≤ C₁ := hfbd.trans (mul_le_of_le_one_right hC₁.le hexp1)
    linarith
  have hcf : ‖c * f R q Q w‖ ≤ Lf := by
    rw [norm_mul, hLf]; exact mul_le_mul_of_nonneg_left hf1 (norm_nonneg _)
  have hcS : ‖c * S‖ ≤ Lf := by
    rw [norm_mul, hLf]
    have : 2 * O.gevrey ≤ 2 * O.gevrey + C₁ := by linarith
    exact (mul_le_mul_of_nonneg_left hSb (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  have hdiff : ‖Complex.exp (c * f R q Q w) - Complex.exp (c * S)‖ ≤
      ‖c‖ * (C₁ * Real.exp (-(d₁ * ‖Q‖))) * Real.exp (3 * Lf) := by
    refine (norm_exp_sub_exp_le hcf hcS).trans ?_
    have hcs : ‖c * f R q Q w - c * S‖ = ‖c‖ * ‖f R q Q w - S‖ := by rw [← mul_sub, norm_mul]
    rw [hcs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfbd (norm_nonneg c))
      (Real.exp_pos _).le
  have hx : 2 * ‖Q⁻¹‖ ≤ 1 / (4 * O.gevrey * J) := by
    have h8p : 8 * O.gevrey * p ≤ 1 := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * O.gevrey)).mp hp8
      linarith [h]
    rw [norm_inv, show (2 : ℝ) * ‖Q‖⁻¹ = 2 / ‖Q‖ by ring, div_le_div_iff₀ hQpos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hJ2 (by positivity : (0 : ℝ) ≤ 8 * O.gevrey),
      mul_le_mul_of_nonneg_right h8p (norm_nonneg Q)]
  have htl := oe_exp_taylor_tail O c q ζ w hq_in hζ hw J Q⁻¹ hJ1' hx
  have hsum_eq : ∑ k ∈ Finset.range J, oeOuter O c k q ζ w * Q⁻¹ ^ k =
      ∑ k ∈ Finset.range J, oeOuter O c k q ζ w * Q⁻¹ ^ k := rfl
  have hfinal : ‖Complex.exp (c * f R q Q w) - ∑ j ∈ Finset.range J, O'.outer j q ζ w * Q⁻¹ ^ j‖ ≤
      ‖Complex.exp (c * f R q Q w) - Complex.exp (c * S)‖ +
        ‖Complex.exp (c * S) - ∑ k ∈ Finset.range J, oeOuter O c k q ζ w * Q⁻¹ ^ k‖ := by
    have hO2 : ∑ j ∈ Finset.range J, O'.outer j q ζ w * Q⁻¹ ^ j =
        ∑ k ∈ Finset.range J, oeOuter O c k q ζ w * Q⁻¹ ^ k :=
      Finset.sum_congr rfl fun j _ => by rw [hO']
    rw [hO2]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hH : (1 / 2 : ℝ) ^ J ≤ Real.exp (-((min d₁ (Real.log 2 * p / 2)) * ‖Q‖)) := by
    refine (half_pow_le_exp_neg J (p / 2 * ‖Q‖) (by linarith) (by positivity)).trans
      (Real.exp_le_exp.mpr ?_)
    nlinarith [min_le_right d₁ (Real.log 2 * p / 2), norm_nonneg Q]
  have hE1 : Real.exp (-(d₁ * ‖Q‖)) ≤ Real.exp (-((min d₁ (Real.log 2 * p / 2)) * ‖Q‖)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left d₁ (Real.log 2 * p / 2), norm_nonneg Q])
  have htl' : ‖Complex.exp (c * S) - ∑ k ∈ Finset.range J, oeOuter O c k q ζ w * Q⁻¹ ^ k‖ ≤
      2 * Real.exp (oeL c O.gevrey) * (1 / 2) ^ J := htl
  set E : ℝ := Real.exp (-((min d₁ (Real.log 2 * p / 2)) * ‖Q‖)) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hC2 : ‖c‖ * C₁ * Real.exp (3 * Lf) + 2 * Real.exp (oeL c O.gevrey) ≤ E0 := by
    rw [hE0def]; linarith
  have hfinal2 : ‖c‖ * (C₁ * Real.exp (-(d₁ * ‖Q‖))) * Real.exp (3 * Lf) ≤ ‖c‖ * C₁ * Real.exp (3 * Lf) * E := by
    have h := mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ ‖c‖ * C₁ * Real.exp (3 * Lf))
    calc ‖c‖ * (C₁ * Real.exp (-(d₁ * ‖Q‖))) * Real.exp (3 * Lf)
        = (‖c‖ * C₁ * Real.exp (3 * Lf)) * Real.exp (-(d₁ * ‖Q‖)) := by ring
      _ ≤ (‖c‖ * C₁ * Real.exp (3 * Lf)) * E := h
  have hfinal3 : 2 * Real.exp (oeL c O.gevrey) * (1 / 2) ^ J ≤ 2 * Real.exp (oeL c O.gevrey) * E :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  calc _ ≤ _ := hfinal
    _ ≤ (‖c‖ * C₁ * Real.exp (3 * Lf)) * E + 2 * Real.exp (oeL c O.gevrey) * E := by
        have := hdiff.trans hfinal2
        linarith
    _ = (‖c‖ * C₁ * Real.exp (3 * Lf) + 2 * Real.exp (oeL c O.gevrey)) * E := by ring
    _ ≤ E0 * E := mul_le_mul_of_nonneg_right hC2 hE0
    _ = E0 * Real.exp (-((min d₁ (Real.log 2 * p / 2)) * ‖Q‖)) := rfl

/-- The exponential of a multiple of an actual outer quantity with an outer series has an outer series.
Proof sketch: `f = o_0 + g`, `g = ∑_{j ≥ 1} Q^{-j} o_j`; `outer j := [Q^{-j}] exp (c ∑_{i ≤ j} Q^{-i} o_i)` (finite: the
coefficient of `t^j` of `exp (c ∑_{i ≤ j} t^i o_i)`, an `iteratedDeriv` at `t = 0`), `outerFormal j k` the same with the `q⁻¹`
Cauchy products of the `outerFormal`'s; Gevrey bounds by Cauchy in `t` on `|t| = 1/(2 g (j+1))` (`|c ∑ t^i o_i| ≤ |c| g (1 + 1)`),
`(j+1)^j ≤ e^{j+1} j!`; analyticity by `AnalyticAt.iteratedFDeriv` of the jointly analytic function of `(t, q, ζ, w)`.
Link: `exp (c f) - exp (c S_J) = O(e^{|c| |f| + |c| |S_J|} |c| |f - S_J|)` with `|S_J| ≤ 2 g` (`hargs`, `outer_bound`, `p ≤ 1/(2g)`),
and `exp (c S_J) - ∑_{j<J} Q^{-j} outer j` is the Taylor tail of `t ↦ exp (c ∑_{i<J} t^i o_i)` at `t = Q⁻¹` (Cauchy on
`|t| = 1/(4 g J)`, ratio `≤ 4 g p ≤ 1/2`). `outer_formal` as for `SlowChargeOuter.exists_mul_link`. Source: `06-additive.tex:1079–1089,1162–1196`
(exponential of the factored slow primitive, Gevrey operations). -/
theorem SlowChargeOuter.exists_exp_link {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper →
      chargeArguments d q Q ∈ Metric.ball 0 (2 * r))
    {O : SlowChargeOuter r θ₀ α₀ room upper} {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (h : SlowChargeOuterLink d s₀ O f) (c : ℂ) :
    ∃ O' : SlowChargeOuter r θ₀ α₀ room upper,
      SlowChargeOuterLink d s₀ O' (fun R q Q w => Complex.exp (c * f R q Q w)) := by
  let O' : SlowChargeOuter r θ₀ α₀ room upper :=
    { outer := oeOuter O c
      outerFormal := oeFormal O c
      formalRadius := O.formalRadius
      formalRadius_gt := O.formalRadius_gt
      gevrey := oeGp c O.gevrey
      one_le_gevrey := oeGp_one_le c O.gevrey O.one_le_gevrey
      outer_analytic := fun j => oe_outer_analytic O c j
      outer_bound := fun j q ζ w hq hζ hw => oe_outer_bound O c j q ζ w hq hζ hw
      outerFormal_analytic := fun j k => oe_formal_analytic O c j k
      outerFormal_bound := fun j k ζ w hζ hw => oe_formal_bound O c j k ζ w hζ hw
      outer_formal := oe_outer_formal O c }
  exact ⟨O', oe_link hargs h c (O' := O') (fun _ _ _ _ => rfl)⟩

end Hilbert16.AdditiveA
