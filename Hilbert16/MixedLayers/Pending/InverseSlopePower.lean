import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeNormal
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.InverseSlopeProduct
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/- Proof sketch. Induction on `ell`. `fastCoefficientPower f 0 μ` is the coefficient of `1`, i.e.
`if μ = 0 then 1 else 0`, constant in slope and point: normal with majorant the same indicator (`p = 0`) and
zero (`p > 0`). For the step, show `fastCoefficientPower f (ell + 1) μ =
mixedCoefficientProduct (fastCoefficientPower f ell) f μ` (coefficients of a product of truncated polynomials
at degree `additiveFastDegree μ` only see indices of smaller degree; `MvPolynomial.coeff_mul`, and
`finiteFastPolynomial` keeps every index of degree at most the truncation) and apply
`InverseSlopeNormal.coefficientProduct`. -/

/-! ## Coefficient algebra of truncated powers -/

/-- The coefficient of a finite fast polynomial at a multi-index below its degree cutoff. -/
private theorem coeff_finiteFastPolynomial_of_le {n N : ℕ} (c : (Fin n → ℕ) → ℂ)
    {m : Fin n →₀ ℕ} (hm : ∑ i, m i ≤ N) :
    (finiteFastPolynomial N c).coeff m = c (fun i => m i) := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hcoord (i : Fin n) : m i ≤ N := by
    calc
      m i ≤ ∑ j : Fin n, m j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
      _ ≤ N := hm
  let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hcoord i)⟩
  have hmem : μm ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [μm] using hm
  have hexp : e μm = m := by
    ext i
    simp [e, μm, Finsupp.equivFunOnFinite]
  have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
    funext i
    apply Fin.ext
    have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
    simpa [e, Finsupp.equivFunOnFinite, μm] using hi
  rw [Finset.sum_eq_single μm]
  · simp [hexp, μm]
  · intro μ hμ hne
    have hnot : e μ ≠ m := fun he => hne (huniq he)
    simp [hnot]
  · intro hnot
    exact (hnot hmem).elim

/-- The finite support of a fast polynomial has the entry of a finsupp as its function. -/
private theorem equivFunOnFinite_symm_apply_eq {n : ℕ} (m : Fin n →₀ ℕ) :
    Finsupp.equivFunOnFinite.symm (fun i => m i) = m := by
  ext i
  rfl

/-- The finite support of the zero function is zero. -/
private theorem equivFunOnFinite_symm_zero {n : ℕ} :
    (Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ)) = 0 := by
  ext i
  rfl

/-- At an index of total degree `m`, the powers of the truncation at any larger cutoff and of the
truncation at `m` agree: every index of a monomial of a product that can contribute to `m` has total
degree at most that of `m`. -/
private theorem coeff_pow_truncate {n : ℕ} (c : (Fin n → ℕ) → ℂ) (ell : ℕ) :
    ∀ (N : ℕ) {m : Fin n →₀ ℕ}, (∑ i, m i) ≤ N →
      ((finiteFastPolynomial N c) ^ ell).coeff m =
        ((finiteFastPolynomial (∑ i, m i) c) ^ ell).coeff m := by
  classical
  induction ell with
  | zero =>
      intro N m hm
      simp [MvPolynomial.coeff_one]
  | succ ell ih =>
      intro N m hm
      simp only [pow_succ, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hxdeg : ∀ i, x.1 i + x.2 i = m i := fun i => by
        rw [← Finsupp.add_apply, hx]
      have hx1 : ∑ i, x.1 i ≤ N :=
        calc
          ∑ i, x.1 i ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => by
            have := hxdeg i
            omega
          _ ≤ N := hm
      have hx1' : ∑ i, x.1 i ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => by
        have := hxdeg i
        omega
      have hx2 : ∑ i, x.2 i ≤ N :=
        calc
          ∑ i, x.2 i ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => by
            have := hxdeg i
            omega
          _ ≤ N := hm
      have hx2' : ∑ i, x.2 i ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => by
        have := hxdeg i
        omega
      rw [ih N hx1, ih (∑ i, m i) hx1', coeff_finiteFastPolynomial_of_le c hx2,
        coeff_finiteFastPolynomial_of_le c hx2']

/-- The truncated power at an index of its own total degree is the fast coefficient power. -/
private theorem coeff_pow_truncate_apply {S : MixedSpec} (c : MixedFastIndex S → ℂ) (ell : ℕ)
    (m : Fin (S.left.count + S.right.count) →₀ ℕ) :
    ((finiteFastPolynomial (∑ i, m i) c) ^ ell).coeff m =
      fastCoefficientPower c ell (fun i => m i) := by
  rw [fastCoefficientPower, equivFunOnFinite_symm_apply_eq]
  rfl

/-- The zeroth fast coefficient power is the indicator of the zero index. -/
private theorem fastCoefficientPower_zero {S : MixedSpec} (c : MixedFastIndex S → ℂ)
    (μ : MixedFastIndex S) :
    fastCoefficientPower c 0 μ = if μ = 0 then (1 : ℂ) else 0 := by
  classical
  have hiff : (Finsupp.equivFunOnFinite.symm μ = 0) ↔ (μ = 0) := by
    constructor
    · intro h
      funext i
      have := congrArg (fun z : Fin (S.left.count + S.right.count) →₀ ℕ => z i) h
      simpa using this
    · intro h
      subst h
      exact equivFunOnFinite_symm_zero
  rw [fastCoefficientPower, pow_zero, MvPolynomial.coeff_one]
  by_cases h : μ = 0
  · rw [ite_eq_left (hiff.2 h).symm, ite_eq_left h]
  · rw [ite_eq_right (fun hc => h (hiff.1 hc.symm)), ite_eq_right h]

/-- The successive fast coefficient power is the fast coefficient product of the previous power
with the original family. -/
private theorem fastCoefficientPower_succ {S : MixedSpec} (c : MixedFastIndex S → ℂ) (ell : ℕ)
    (μ : MixedFastIndex S) :
    fastCoefficientPower c (ell + 1) μ =
      mixedCoefficientProduct (fun ν => fastCoefficientPower c ell ν) c μ := by
  classical
  rw [fastCoefficientPower, mixedCoefficientProduct]
  set m : Fin (S.left.count + S.right.count) →₀ ℕ := Finsupp.equivFunOnFinite.symm μ with hm
  have hmi : ∀ i, m i = μ i := fun i => by
    rw [hm]
    rfl
  have hdeg : additiveFastDegree μ = ∑ i, m i := by
    simp only [additiveFastDegree, hmi]
  rw [hdeg]
  simp only [pow_succ, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hxdeg : ∀ i, x.1 i + x.2 i = m i := fun i => by
    rw [← Finsupp.add_apply, hx]
  have hx1 : ∑ i, x.1 i ≤ ∑ i, m i :=
    Finset.sum_le_sum fun i _ => by
      have := hxdeg i
      omega
  have hx2 : ∑ i, x.2 i ≤ ∑ i, m i :=
    Finset.sum_le_sum fun i _ => by
      have := hxdeg i
      omega
  rw [coeff_pow_truncate c ell (∑ i, m i) hx1,
    coeff_pow_truncate_apply c ell x.1,
    coeff_finiteFastPolynomial_of_le (fun ν => fastCoefficientPower c ell ν) hx1,
    coeff_finiteFastPolynomial_of_le c hx2]

/-! ## Normality of the indicator and transfer -/

/-- Inverse-slope normality depends only on the pointwise values of the family. -/
private theorem inverseSlopeNormal_congr {S : MixedSpec} {ι : Type} {d : ι → ℕ}
    {rE rv reta : ℝ} {f g : ι → ℂ → FastEndpointOrdinaryPoint S → ℂ}
    (h : ∀ i c y, f i c y = g i c y)
    (hf : InverseSlopeNormal S d rE rv reta f) : InverseSlopeNormal S d rE rv reta g := by
  obtain ⟨h1, h2⟩ := hf
  constructor
  · intro i
    obtain ⟨rho, hpos, G, hGan, hGeq⟩ := h1 i
    exact ⟨rho, hpos, G, hGan, fun a y ha ha0 hy => by
      rw [hGeq a y ha ha0 hy, h i a⁻¹ y]⟩
  · intro p
    obtain ⟨B, hBnn, hBsum, hBbound⟩ := h2 p
    refine ⟨B, hBnn, hBsum, fun i y hy => ?_⟩
    have hfun : (fun c => f i c y) = fun c => g i c y := funext fun c => h i c y
    rw [← hfun]
    exact hBbound i y hy

/-- A family that is constantly the indicator of the zero index is inverse-slope normal: its members
are constant, so all germs are constant and only the zero index carries a nonzero coefficient. -/
private theorem inverseSlopeNormal_indicator {S : MixedSpec} {rE rv reta : ℝ} :
    InverseSlopeNormal S additiveFastDegree rE rv reta
      (fun (μ : MixedFastIndex S) (_ : ℂ) (_ : FastEndpointOrdinaryPoint S) =>
        if μ = 0 then (1 : ℂ) else 0) := by
  classical
  constructor
  · intro μ
    refine ⟨1, one_pos, fun _ => (if μ = 0 then (1 : ℂ) else 0), analyticOnNhd_const, ?_⟩
    intro h y hh hh0 hy
    rfl
  · intro p
    refine ⟨fun μ => if μ = 0 then (1 : ℝ) else 0, ?_, ?_, ?_⟩
    · intro μ
      show (0 : ℝ) ≤ if μ = 0 then (1 : ℝ) else 0
      split_ifs <;> norm_num
    · refine summable_of_ne_finset_zero (s := {(0 : MixedFastIndex S)}) ?_
      intro μ hμ
      have hμ0 : μ ≠ 0 := by simpa using hμ
      simp [hμ0]
    · intro μ y hy
      have hconst : fastInfinityExtension (fun _ : ℂ => (if μ = 0 then (1 : ℂ) else 0))
          = fun _ => (if μ = 0 then (1 : ℂ) else 0) := by
        funext c
        rcases eq_or_ne c 0 with rfl | hc
        · rw [fastInfinityExtension, ite_eq_left rfl]
          exact Filter.Tendsto.limUnder_eq tendsto_const_nhds
        · rw [fastInfinityExtension, ite_eq_right hc]
      have hnorm : ∀ (p : ℕ) (a : ℂ) (x : ℂ), (a = 0 ∨ a = 1) →
          ‖iteratedDeriv p (fun _ : ℂ => a) x / (p.factorial : ℂ)‖ ≤ 1 := by
        intro p a x ha
        rw [iteratedDeriv_const]
        split_ifs with hp
        · rcases ha with h | h <;> subst h <;> simp [hp]
        · simp
      rw [hconst]
      show ‖iteratedDeriv p (fun _ : ℂ => (if μ = 0 then (1 : ℂ) else 0)) 0 /
          (p.factorial : ℂ)‖ ≤ if μ = 0 then (1 : ℝ) else 0
      by_cases h : μ = 0
      · rw [ite_eq_left h, ite_eq_left h]
        exact hnorm p 1 0 (Or.inr rfl)
      · rw [ite_eq_right h, ite_eq_right h]
        simp

/-- Inverse-slope normality is preserved by fast-coefficient powers.
Source: `08-mixed.tex:1094–1118,1130–1135`. -/
theorem InverseSlopeNormal.coefficientPower {S : MixedSpec} {rE rv reta : ℝ} (hE : 0 ≤ rE)
    {f : MixedFastIndex S → ℂ → FastEndpointOrdinaryPoint S → ℂ}
    (hf : InverseSlopeNormal S additiveFastDegree rE rv reta f) (ell : ℕ) :
    InverseSlopeNormal S additiveFastDegree rE rv reta
      (fun μ c y => fastCoefficientPower (fun ν => f ν c y) ell μ) := by
  classical
  induction ell with
  | zero =>
      refine inverseSlopeNormal_congr
        (f := fun (μ : MixedFastIndex S) (_ : ℂ) (_ : FastEndpointOrdinaryPoint S) =>
          if μ = 0 then (1 : ℂ) else 0) ?_ (inverseSlopeNormal_indicator (S := S))
      intro μ c y
      exact (fastCoefficientPower_zero (fun ν => f ν c y) μ).symm
  | succ ell ih =>
      show InverseSlopeNormal S additiveFastDegree rE rv reta
        (fun μ c y => fastCoefficientPower (fun ν => f ν c y) (ell + 1) μ)
      refine inverseSlopeNormal_congr
        (f := fun (μ : MixedFastIndex S) (c : ℂ) (y : FastEndpointOrdinaryPoint S) =>
          mixedCoefficientProduct
            (fun ν => fastCoefficientPower (fun ν => f ν c y) ell ν) (fun ν => f ν c y) μ) ?_
        (InverseSlopeNormal.coefficientProduct hE ih hf)
      intro μ c y
      exact (fastCoefficientPower_succ (fun ν => f ν c y) ell μ).symm

end Hilbert16.MixedLayers
