import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
/-! # Interpolating a summable bound with a geometric exponentially small one -/

noncomputable section

namespace Hilbert16.AdditiveB

open scoped BigOperators

private theorem summable_multiindex_geometric (d : ℕ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) :
    Summable (fun ν : Fin d → ℕ => r ^ (∑ i, ν i)) := by
  induction d with
  | zero =>
      letI : Unique (Fin 0 → ℕ) :=
        { default := fun i => Fin.elim0 i
          uniq := fun ν => funext fun i => Fin.elim0 i }
      simpa using (hasSum_unique (fun _ : Fin 0 → ℕ => (1 : ℝ))).summable
  | succ d ih =>
      classical
      let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
        { toFun f := (f 0, fun i => f i.succ)
          invFun p := Fin.cases p.1 p.2
          left_inv f := by
            funext i
            cases i using Fin.cases <;> rfl
          right_inv p := by
            rcases p with ⟨n, f⟩
            apply Prod.ext
            · rfl
            · funext i
              rfl }
      have hprod : Summable (fun p : ℕ × (Fin d → ℕ) =>
          r ^ p.1 * r ^ (∑ i, p.2 i)) := by
        apply (summable_prod_of_nonneg (f := fun p : ℕ × (Fin d → ℕ) =>
          r ^ p.1 * r ^ (∑ i, p.2 i)) (fun p => mul_nonneg (pow_nonneg hr₀ _)
            (pow_nonneg hr₀ _))).2
        constructor
        · intro n
          exact ih.mul_left (r ^ n)
        · have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr₀ hr₁
          have hsum : Summable (fun n : ℕ => r ^ n * (∑' ν : Fin d → ℕ, r ^ (∑ i, ν i))) :=
            hg.mul_right (∑' ν : Fin d → ℕ, r ^ (∑ i, ν i))
          simpa only [tsum_mul_left] using hsum
      have hcomp := hprod.comp_injective e.injective
      refine hcomp.congr fun ν => ?_
      simp [e, Fin.sum_univ_succ, pow_add]

private lemma le_interpolated_rpow {x a b θ : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hxa : x ≤ a) (hxb : x ≤ b) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    x ≤ Real.rpow a (1 - θ) * Real.rpow b θ := by
  rcases hx.eq_or_lt with rfl | hx
  · exact mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  have ha' : 0 < a := lt_of_lt_of_le hx hxa
  have hb' : 0 < b := lt_of_lt_of_le hx hxb
  have hlog : Real.log x ≤ (1 - θ) * Real.log a + θ * Real.log b := by
    calc
      Real.log x = (1 - θ) * Real.log x + θ * Real.log x := by ring
      _ ≤ (1 - θ) * Real.log a + θ * Real.log b :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxa) (sub_nonneg.mpr hθ₁))
          (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxb) hθ₀)
  calc
    x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ Real.exp ((1 - θ) * Real.log a + θ * Real.log b) :=
      Real.exp_le_exp.mpr (by nlinarith [hlog])
    _ = Real.rpow a (1 - θ) * Real.rpow b θ := by
      have hpa : Real.rpow a (1 - θ) = Real.exp (Real.log a * (1 - θ)) :=
        Real.rpow_def_of_pos ha' _
      have hpb : Real.rpow b θ = Real.exp (Real.log b * θ) := Real.rpow_def_of_pos hb' _
      rw [Real.exp_add]
      rw [show Real.exp ((1 - θ) * Real.log a) = Real.rpow a (1 - θ) by
            calc
              _ = Real.exp (Real.log a * (1 - θ)) := by congr 1 <;> ring
              _ = _ := hpa.symm,
          show Real.exp (θ * Real.log b) = Real.rpow b θ by
            calc
              _ = Real.exp (Real.log b * θ) := by congr 1 <;> ring
              _ = _ := hpb.symm]

private lemma interpolated_term_factorization (A C f Λ θ : ℝ) (n : ℕ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hf : 0 < f) (hΛ : 0 < Λ) :
    Real.rpow A (1 - θ) * Real.rpow (C * Λ ^ n) θ * (f / 2) ^ n =
      Real.rpow (A * f ^ n) (1 - θ) * Real.rpow C θ *
        (Real.rpow (f * Λ) θ) ^ n * (1 / 2 : ℝ) ^ n := by
  have hf₀ := le_of_lt hf
  have hΛ₀ := le_of_lt hΛ
  have hpow_rpow (x : ℝ) (hx : 0 ≤ x) (z : ℝ) :
      Real.rpow (x ^ n) z = (Real.rpow x z) ^ n := by
    calc
      Real.rpow (x ^ n) z = Real.rpow x ((n : ℝ) * z) :=
        (Real.rpow_natCast_mul hx n z).symm
      _ = Real.rpow x (z * (n : ℝ)) := by congr 1 <;> ring
      _ = (Real.rpow x z) ^ n := Real.rpow_mul_natCast hx z n
  have hfpa : Real.rpow f (1 - θ) = Real.exp (Real.log f * (1 - θ)) := by
    simpa only [Real.rpow_eq_pow] using Real.rpow_def_of_pos hf _
  have hfpb : Real.rpow f θ = Real.exp (Real.log f * θ) := by
    simpa only [Real.rpow_eq_pow] using Real.rpow_def_of_pos hf _
  have hfsplit : Real.rpow f (1 - θ) * Real.rpow f θ = f := by
    calc
      _ = Real.exp (Real.log f * (1 - θ)) * Real.exp (Real.log f * θ) := by
        rw [hfpa, hfpb]
      _ = Real.exp (Real.log f) := by rw [← Real.exp_add]; congr 1 <;> ring
      _ = f := Real.exp_log hf
  have hfpow : (Real.rpow f (1 - θ)) ^ n * (Real.rpow f θ) ^ n = f ^ n := by
    rw [← mul_pow, hfsplit]
  have hdivpow : (f / 2) ^ n = f ^ n * (1 / 2 : ℝ) ^ n := by
    calc
      _ = (f * (2 : ℝ)⁻¹) ^ n := by congr 1 <;> norm_num [div_eq_mul_inv]
      _ = f ^ n * ((2 : ℝ)⁻¹) ^ n := mul_pow f (2 : ℝ)⁻¹ n
      _ = f ^ n * (1 / 2 : ℝ) ^ n := by congr 2 <;> norm_num
  have hq₀ : 0 ≤ f * Λ := mul_nonneg hf₀ hΛ₀
  have hmulA : Real.rpow (A * f ^ n) (1 - θ) =
      Real.rpow A (1 - θ) * Real.rpow (f ^ n) (1 - θ) :=
    Real.mul_rpow hA (pow_nonneg hf₀ _)
  have hmulQ : Real.rpow ((f * Λ) ^ n) θ =
      Real.rpow (f ^ n) θ * Real.rpow (Λ ^ n) θ := by
    rw [mul_pow]
    exact Real.mul_rpow (pow_nonneg hf₀ _) (pow_nonneg hΛ₀ _)
  have hmulC : Real.rpow (C * Λ ^ n) θ =
      Real.rpow C θ * Real.rpow (Λ ^ n) θ :=
    Real.mul_rpow hC (pow_nonneg hΛ₀ _)
  symm
  calc
    _ = Real.rpow A (1 - θ) * Real.rpow (f ^ n) (1 - θ) * Real.rpow C θ *
          Real.rpow (f ^ n) θ * Real.rpow (Λ ^ n) θ * (1 / 2 : ℝ) ^ n := by
        rw [hmulA, ← hpow_rpow (f * Λ) hq₀ θ, hmulQ]
        ring
    _ = Real.rpow A (1 - θ) * Real.rpow C θ * f ^ n *
          Real.rpow (Λ ^ n) θ * (1 / 2 : ℝ) ^ n := by
        rw [hpow_rpow f hf₀ (1 - θ), hpow_rpow f hf₀ θ]
        calc
          _ = Real.rpow A (1 - θ) * Real.rpow C θ *
                ((Real.rpow f (1 - θ)) ^ n * (Real.rpow f θ) ^ n) *
                Real.rpow (Λ ^ n) θ * (1 / 2 : ℝ) ^ n := by ring
          _ = _ := by rw [hfpow]
    _ = Real.rpow A (1 - θ) * Real.rpow C θ *
          Real.rpow (Λ ^ n) θ * (f / 2) ^ n := by
        calc
          _ = Real.rpow A (1 - θ) * Real.rpow C θ * Real.rpow (Λ ^ n) θ *
                (f ^ n * (1 / 2 : ℝ) ^ n) := by ring
          _ = _ := by rw [← hdivpow]
    _ = Real.rpow A (1 - θ) * Real.rpow (C * Λ ^ n) θ * (f / 2) ^ n := by
        calc
          _ = Real.rpow A (1 - θ) *
                (Real.rpow C θ * Real.rpow (Λ ^ n) θ) * (f / 2) ^ n := by ring
          _ = _ := by rw [← hmulC]

/- Proof sketch. Write `|ν| := Σ i, ν i` and `S₀ := Σ' ν, A ν f₀^{|ν|}`; each term is at most
`S₀`, so `A ν ≤ S₀ f₀^{-|ν|}`. Choose `θ ∈ (0, 1]` with `(f₀ Λ) ^ θ ≤ 3 / 2` (possible since
`x ^ θ → 1` as `θ → 0⁺`). Then `A ν ^ (1 - θ) (C Λ^{|ν|}) ^ θ (f₀ / 2)^{|ν|}
≤ S₀ ^ (1 - θ) C ^ θ ((f₀ Λ) ^ θ / 2) ^ {|ν|} ≤ S₀ ^ (1 - θ) C ^ θ (3/4) ^ {|ν|}`, and
`Σ_ν r ^ {|ν|} = (1 - r)⁻¹ ^ d` for `0 ≤ r < 1` (product of geometric series over `Fin d`); use
`Summable.of_nonneg_of_le`. For the bound: `X = X ^ (1 - θ) X ^ θ ≤ A ν ^ (1 - θ)
(C Λ^{|ν|} exp (-c x)) ^ θ` by monotonicity of `rpow` on nonnegative bases, and
`(exp (-c x)) ^ θ = exp (-(θ c) x)`. -/
/-- If a nonnegative family `A` is summable on the radius `f₀`, a quantity bounded both by `A ν`
and by `C Λ^{|ν|} exp (-c x)` is bounded by `A ν ^ (1 - θ) (C Λ^{|ν|}) ^ θ exp (-(θ c) x)` for a
fixed `θ ∈ (0, 1]`, and these bounds are summable on the radius `f₀ / 2`.
Source: `06-additive.tex:357–415,696–726`. -/
theorem exists_interpolated_majorant {d : ℕ} (A : (Fin d → ℕ) → ℝ) (hA : ∀ ν, 0 ≤ A ν)
    {f₀ : ℝ} (hf₀ : 0 < f₀) (hsum : Summable fun ν => A ν * f₀ ^ (∑ i, ν i))
    (C Λ c : ℝ) (hC : 0 ≤ C) (hΛ : 0 < Λ) (hc : 0 < c) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      Summable (fun ν : Fin d → ℕ => Real.rpow (A ν) (1 - θ) *
        Real.rpow (C * Λ ^ (∑ i, ν i)) θ * (f₀ / 2) ^ (∑ i, ν i)) ∧
      ∀ (ν : Fin d → ℕ) (x X : ℝ), 0 ≤ x → 0 ≤ X → X ≤ A ν →
        X ≤ C * Λ ^ (∑ i, ν i) * Real.exp (-(c * x)) →
        X ≤ Real.rpow (A ν) (1 - θ) * Real.rpow (C * Λ ^ (∑ i, ν i)) θ *
          Real.exp (-(θ * c * x)) := by
  let q := f₀ * Λ
  let L := Real.log (3 / 2)
  let θ := L / (1 + |Real.log q|)
  have hq : 0 < q := mul_pos hf₀ hΛ
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hLone : L < 1 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    calc
      (3 / 2 : ℝ) < 2 := by norm_num
      _ ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hden : 0 < 1 + |Real.log q| := by positivity
  have hden₁ : 1 ≤ 1 + |Real.log q| := le_add_of_nonneg_right (abs_nonneg _)
  have hθpos : 0 < θ := div_pos hL hden
  have hθle : θ ≤ 1 := by
    apply (div_le_iff₀ hden).2
    dsimp [θ, L]
    linarith [hLone, hden₁]
  have hlogqdiv : Real.log q / (1 + |Real.log q|) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    have habs : Real.log q ≤ |Real.log q| := le_abs_self _
    linarith
  have hθlogq : θ * Real.log q ≤ L := by
    calc
      θ * Real.log q = L * (Real.log q / (1 + |Real.log q|)) := by
        dsimp [θ, L]
        ring
      _ ≤ L := by
        dsimp [L]
        nlinarith [mul_le_mul_of_nonneg_left hlogqdiv hL.le]
  have hqpow : Real.rpow q θ ≤ 3 / 2 := by
    have hdef : Real.rpow q θ = Real.exp (Real.log q * θ) := by
      simpa only [Real.rpow_eq_pow] using Real.rpow_def_of_pos hq θ
    calc
      Real.rpow q θ = Real.exp (Real.log q * θ) := hdef
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith [hθlogq])
      _ = 3 / 2 := by simp [L, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
  refine ⟨θ, hθpos, hθle, ?_, ?_⟩
  · let S := ∑' ν : Fin d → ℕ, A ν * f₀ ^ (∑ i, ν i)
    have hcoeff_nonneg : ∀ ν : Fin d → ℕ, 0 ≤ A ν * f₀ ^ (∑ i, ν i) := by
      intro ν
      exact mul_nonneg (hA ν) (pow_nonneg hf₀.le _)
    have hS : 0 ≤ S := by
      dsimp [S]
      exact tsum_nonneg hcoeff_nonneg
    have hcoeff_le (ν : Fin d → ℕ) : A ν * f₀ ^ (∑ i, ν i) ≤ S := by
      have ht := hsum.sum_le_tsum ({ν} : Finset (Fin d → ℕ))
        (fun μ _ => hcoeff_nonneg μ)
      simpa [S] using ht
    have hterm (ν : Fin d → ℕ) :
        Real.rpow (A ν) (1 - θ) * Real.rpow (C * Λ ^ (∑ i, ν i)) θ *
            (f₀ / 2) ^ (∑ i, ν i) ≤
          Real.rpow S (1 - θ) * Real.rpow C θ * (3 / 4 : ℝ) ^ (∑ i, ν i) := by
      let n := ∑ i, ν i
      have hAterm : A ν * f₀ ^ n ≤ S := by simpa [n] using hcoeff_le ν
      have hApow : Real.rpow (A ν * f₀ ^ n) (1 - θ) ≤ Real.rpow S (1 - θ) :=
        Real.rpow_le_rpow (mul_nonneg (hA ν) (pow_nonneg hf₀.le _)) hAterm
          (sub_nonneg.mpr hθle)
      have hqpow_nat : (Real.rpow q θ) ^ n ≤ (3 / 2 : ℝ) ^ n := by
        exact pow_le_pow_left₀ (Real.rpow_nonneg hq.le θ) hqpow n
      have hCpow0 : 0 ≤ Real.rpow C θ := Real.rpow_nonneg hC θ
      have hqpow0 : 0 ≤ (Real.rpow q θ) ^ n :=
        pow_nonneg (Real.rpow_nonneg hq.le θ) n
      have hhalf0 : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
      have hfirst : Real.rpow (A ν * f₀ ^ n) (1 - θ) * Real.rpow C θ ≤
          Real.rpow S (1 - θ) * Real.rpow C θ :=
        mul_le_mul_of_nonneg_right hApow hCpow0
      have hsecond : (Real.rpow q θ) ^ n * (1 / 2 : ℝ) ^ n ≤
          (3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hqpow_nat hhalf0
      have hprod :
          (Real.rpow (A ν * f₀ ^ n) (1 - θ) * Real.rpow C θ) *
              ((Real.rpow q θ) ^ n * (1 / 2 : ℝ) ^ n) ≤
            (Real.rpow S (1 - θ) * Real.rpow C θ) *
              ((3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) :=
        mul_le_mul hfirst hsecond (mul_nonneg hqpow0 hhalf0)
          (mul_nonneg (Real.rpow_nonneg hS _) hCpow0)
      have hfactor := interpolated_term_factorization (A ν) C f₀ Λ θ n
        (hA ν) hC hf₀ hΛ
      calc
        _ = Real.rpow (A ν * f₀ ^ n) (1 - θ) * Real.rpow C θ *
              (Real.rpow q θ) ^ n * (1 / 2 : ℝ) ^ n := by
          simpa [n, q] using hfactor
        _ ≤ Real.rpow S (1 - θ) * Real.rpow C θ *
              (3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
          calc
            _ = (Real.rpow (A ν * f₀ ^ n) (1 - θ) * Real.rpow C θ) *
                  ((Real.rpow q θ) ^ n * (1 / 2 : ℝ) ^ n) := by ring
            _ ≤ _ := hprod
            _ = _ := by ring
        _ = Real.rpow S (1 - θ) * Real.rpow C θ * (3 / 4 : ℝ) ^ n := by
          have hp : (3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ n := by
            rw [← mul_pow]
            congr 1
            norm_num
          calc
            _ = (Real.rpow S (1 - θ) * Real.rpow C θ) *
                  ((3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by ring
            _ = _ := by rw [hp]
    have hgeom := summable_multiindex_geometric d (by norm_num : 0 ≤ (3 / 4 : ℝ))
      (by norm_num : (3 / 4 : ℝ) < 1)
    have hmajor : Summable (fun ν : Fin d → ℕ =>
        Real.rpow S (1 - θ) * Real.rpow C θ * (3 / 4 : ℝ) ^ (∑ i, ν i)) := by
      exact hgeom.mul_left (Real.rpow S (1 - θ) * Real.rpow C θ)
    exact hmajor.of_nonneg_of_le
      (fun ν => mul_nonneg (mul_nonneg (Real.rpow_nonneg (hA ν) _)
        (Real.rpow_nonneg (mul_nonneg hC (pow_nonneg hΛ.le _)) _))
        (pow_nonneg (div_nonneg hf₀.le (by norm_num)) _)) hterm
  · intro ν x X hx hX hXA hXB
    have hb : 0 ≤ C * Λ ^ (∑ i, ν i) * Real.exp (-(c * x)) := by positivity
    have hinterp := le_interpolated_rpow hX (hA ν) hb hXA hXB (le_of_lt hθpos) hθle
    have hbase : 0 ≤ C * Λ ^ (∑ i, ν i) := by positivity
    have hmul : Real.rpow (C * Λ ^ (∑ i, ν i) * Real.exp (-(c * x))) θ =
        Real.rpow (C * Λ ^ (∑ i, ν i)) θ *
          Real.rpow (Real.exp (-(c * x))) θ := Real.mul_rpow hbase (Real.exp_nonneg _)
    have hexp : Real.rpow (Real.exp (-(c * x))) θ = Real.exp (-(θ * c * x)) := by
      calc
        Real.rpow (Real.exp (-(c * x))) θ = Real.exp ((-(c * x)) * θ) := by
          simpa only [Real.rpow_eq_pow] using (Real.exp_mul (-(c * x)) θ).symm
        _ = Real.exp (-(θ * c * x)) := by congr 1 <;> ring
    calc
      X ≤ Real.rpow (A ν) (1 - θ) *
          Real.rpow (C * Λ ^ (∑ i, ν i) * Real.exp (-(c * x))) θ := hinterp
      _ = Real.rpow (A ν) (1 - θ) * Real.rpow (C * Λ ^ (∑ i, ν i)) θ *
            Real.exp (-(θ * c * x)) := by rw [hmul, hexp]; ring

end Hilbert16.AdditiveB
