import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedOutsideCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.Pending.ConeConvolution
import Hilbert16.MixedLayers.Pending.ConvolutionClustered
import Hilbert16.MixedLayers.Pending.ConvolutionContour
import Hilbert16.MixedLayers.Pending.NormalizedCircle
/-!
# Pieces of the high-residue estimate
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The normalized integral of the convolution kernel `e^{sL} ∏ (s + a_j)⁻¹` over the circle of radius `ρ` about `c`:
the sum of its residues at the poles `-a_j` inside the circle. -/
def convolutionCircleAt {r : ℕ} (a : Fin (r + 1) → ℂ) (L c : ℂ) (ρ : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ s in C(c, ρ), Complex.exp (s * L) * ∏ j, (s + a j)⁻¹

/- Proof sketch. Substitute `s = -ν + z/L` (`z = (s + ν) L`): the circle `C(-ν, R/‖L‖)` is the image of `C(0, R)` under
`z ↦ -ν + z/L` up to the rotation `θ ↦ θ - arg L` of the parameter (`circleMap`, `Complex.exp_mul_I`; the circle integral is
invariant under a shift of the parameter by periodicity, `Function.Periodic.intervalIntegral_add_eq`), and `ds = dz / L`.
With `a_j = A_j + (W/L) B_j = ν_j + B_j H/L` (`W = c₀ L + H`, `ν_j = mixedMainCost`): `e^{sL} = e^{-νL} e^z`; for `j` in the
collision cluster `s + a_j = (z + B_j H)/L`; outside it `s + a_j = z/L + (ν_j - ν) + B_j (H/L)`. So the integrand is
`e^{-νL} L^{|J|} e^z mixedOutsideCluster (z/L) (H/L) / ∏_J (z + B_j H)` and the factor `1/L` from `ds` gives `L^{|J| - 1}`;
finally `normalizedCircleIntegral_eq`. The cluster is nonempty (`hν`): for an empty cluster the left side carries
`L^0` from the natural subtraction `|J| - 1` while the right side has `L^{-1}` (without this hypothesis the statement fails at `ν = 1`, `c₀ = 0`). -/
/-- A circle integral about `c` as an integral over the unit interval. -/
private lemma circleIntegral_eq_unit_interval (c : ℂ) (ρ : ℝ) (f : ℂ → ℂ) :
    circleIntegral f c ρ = (2 * (Real.pi : ℂ) * Complex.I) *
      ∫ t in (0 : ℝ)..1, ((ρ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) *
        f (c + (ρ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) := by
  have h_eq (θ : ℝ) : deriv (circleMap c ρ) θ • f (circleMap c ρ θ) =
      (circleMap 0 ρ θ * f (circleMap c ρ θ)) * Complex.I := by
    rw [deriv_circleMap, smul_eq_mul, mul_right_comm]
  have h_g (x : ℝ) : circleMap 0 ρ (2 * Real.pi * x) * f (circleMap c ρ (2 * Real.pi * x)) =
      ((ρ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) *
        f (c + (ρ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) := by
    have hE : Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
      congr 1
      push_cast
      ring
    simp only [circleMap, zero_add, hE]
  have h_sub := intervalIntegral.smul_integral_comp_mul_left (2 * Real.pi)
    (f := fun θ => circleMap 0 ρ θ * f (circleMap c ρ θ)) (a := 0) (b := 1)
  rw [mul_zero, mul_one, Complex.real_smul] at h_sub
  unfold circleIntegral
  simp_rw [h_eq]
  rw [intervalIntegral.integral_mul_const, ← h_sub]
  simp_rw [h_g]
  push_cast
  ring

/-- Rotating the parameter of a `1`-periodic integrand over the unit interval leaves its
integral unchanged. -/
private lemma unit_interval_rotate (g : ℂ → ℂ) (R c : ℝ) :
    (∫ t in (0 : ℝ)..1, ((R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t + c : ℝ) : ℂ))) *
        g ((R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t + c : ℝ) : ℂ)))) =
      ∫ t in (0 : ℝ)..1, ((R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) *
        g ((R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) := by
  let Ψ : ℝ → ℂ := fun x => ((R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) *
      g ((R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)))
  have hper : Function.Periodic Ψ 1 := by
    intro x
    have hE : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x + 1 : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by
            push_cast
            ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [Ψ, hE]
  have h1 := hper.intervalIntegral_add_eq c 0
  rw [zero_add] at h1
  show (∫ t in (0 : ℝ)..1, Ψ (t + c)) = ∫ t in (0 : ℝ)..1, Ψ t
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 c]
  exact h1

private lemma mem_mixedCollisionCluster_iff {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ)
    (j : Fin (r + 1)) : j ∈ mixedCollisionCluster cost c₀ ν ↔ mixedMainCost cost c₀ j = ν := by
  simp [mixedCollisionCluster]

/-- Pointwise identity behind the cluster formula, for a cluster with `k + 1` poles. -/
private lemma cluster_integrand_identity {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ)
    (L H u : ℂ) (hL : L ≠ 0) (k : ℕ) (hk : (mixedCollisionCluster cost c₀ ν).card = k + 1) :
    u * (Complex.exp ((-(ν : ℂ) + u) * L) *
      ∏ j, (-(ν : ℂ) + u + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j)⁻¹) =
    Complex.exp (-(ν : ℂ) * L) * L ^ k *
      ((L * u) * (Complex.exp (L * u) * mixedOutsideCluster cost c₀ ν (L * u / L) (H / L) /
        ∏ j ∈ mixedCollisionCluster cost c₀ ν, (L * u + ((cost j).2 : ℂ) * H))) := by
  rw [← Finset.prod_sdiff (Finset.subset_univ (mixedCollisionCluster cost c₀ ν))]
  have hout : ∏ j ∈ Finset.univ \ mixedCollisionCluster cost c₀ ν,
      (-(ν : ℂ) + u + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j)⁻¹ =
      mixedOutsideCluster cost c₀ ν u (H / L) := by
    unfold mixedOutsideCluster
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    unfold mixedExactCosts mixedMainCost
    push_cast
    field_simp
    ring
  have hin : ∏ j ∈ mixedCollisionCluster cost c₀ ν,
      (-(ν : ℂ) + u + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j)⁻¹ =
      L ^ (k + 1) * (∏ j ∈ mixedCollisionCluster cost c₀ ν,
        (L * u + ((cost j).2 : ℂ) * H))⁻¹ := by
    have hfac : ∀ j ∈ mixedCollisionCluster cost c₀ ν,
        (-(ν : ℂ) + u + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j)⁻¹ =
          L * (L * u + ((cost j).2 : ℂ) * H)⁻¹ := by
      intro j hj
      have hν_j : mixedMainCost cost c₀ j = ν := (mem_mixedCollisionCluster_iff cost c₀ ν j).mp hj
      have hνc : ((cost j).1 : ℂ) + (c₀ : ℂ) * ((cost j).2 : ℂ) = (ν : ℂ) := by
        unfold mixedMainCost at hν_j
        rw [← hν_j]
        push_cast
        ring
      have hdiv : L * (L * u + ((cost j).2 : ℂ) * H)⁻¹ =
          ((L * u + ((cost j).2 : ℂ) * H) / L)⁻¹ := by
        rw [inv_div, div_eq_mul_inv]
      rw [hdiv]
      unfold mixedExactCosts
      rw [← hνc]
      congr 1
      field_simp
      ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_inv_distrib, hk]
  rw [hout, hin, mul_div_cancel_left₀ u hL, show (-(ν : ℂ) + u) * L = -(ν : ℂ) * L + L * u by ring,
    Complex.exp_add]
  ring

/-- A cluster contribution is the normalized circle integral of the convolution kernel about the cluster's charge. -/
theorem mixedClusterContribution_eq_circleAt {r : ℕ} (cost : MixedCostList r) (c₀ ν R : ℝ) (hR : 0 < R)
    (hν : ν ∈ mixedMainCharges cost c₀) (L H : ℂ) (hL : L ≠ 0) :
    mixedClusterContribution cost c₀ ν R (L, H) =
      convolutionCircleAt (mixedExactCosts cost L ((c₀ : ℂ) * L + H)) L (-(ν : ℂ)) (R / ‖L‖) := by
  obtain ⟨j0, hj0⟩ : ∃ j, mixedMainCost cost c₀ j = ν := by
    simpa [mixedMainCharges] using hν
  obtain ⟨k, hk⟩ : ∃ k, (mixedCollisionCluster cost c₀ ν).card = k + 1 := by
    have hpos : 0 < (mixedCollisionCluster cost c₀ ν).card :=
      Finset.card_pos.mpr ⟨j0, (mem_mixedCollisionCluster_iff cost c₀ ν j0).mpr hj0⟩
    exact ⟨(mixedCollisionCluster cost c₀ ν).card - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Complex.arg L / (2 * Real.pi) := ⟨_, rfl⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hLn : ((‖L‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hL
  have hZ : ∀ t : ℝ, L * (((R / ‖L‖ : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) =
      (R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t + c : ℝ) : ℂ)) := by
    intro t
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t + c : ℝ) : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) *
          Complex.exp ((Complex.arg L : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hc]
      push_cast
      field_simp
    have hL_eq : L = ((‖L‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg L : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I L).symm
    rw [hexp]
    calc L * (((R / ‖L‖ : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)))
        = (((‖L‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg L : ℂ) * Complex.I)) *
            (((R / ‖L‖ : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) := by
          rw [← hL_eq]
      _ = (R : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) *
            Complex.exp ((Complex.arg L : ℂ) * Complex.I)) := by
          push_cast
          field_simp
  unfold mixedClusterContribution convolutionCircleAt
  dsimp only
  rw [circleIntegral_eq_unit_interval, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero, hk,
    Nat.add_sub_cancel]
  unfold normalizedCircleIntegral
  dsimp only
  have hrot := unit_interval_rotate (fun z : ℂ => Complex.exp z *
      mixedOutsideCluster cost c₀ ν (z / L) (H / L) /
        ∏ j ∈ mixedCollisionCluster cost c₀ ν, (z + ((cost j).2 : ℂ) * H)) R c
  rw [← hrot, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [← hZ t]
  exact (cluster_integrand_identity cost c₀ ν L H
    (((R / ‖L‖ : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) hL k hk).symm

/-! ### Tools for `exists_convolution_cone_high_bound`

The proof below avoids contour deformation. It runs the divided-difference (Newton) recursion of
`exists_convolution_cone_bound` on the difference `D(S)` between the big-circle integral over the poles of a subset
`S` and the small circles at the values `< N`, and closes it with the Hermite bound or with the residue identity of a
single cluster. -/

/-- One Duhamel step on a segment: `L ∫₀¹ exp(-a L t) F(L (1-t)) dt`. -/
private def hbStep (a : ℂ) (F : ℂ → ℂ) (L : ℂ) : ℂ :=
  L * ∫ t in (0 : ℝ)..1, Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))

private lemma hb_conv_one (a L : ℂ) :
    exponentialConvolution [a] L = Complex.exp (-a * L) := rfl

private lemma hb_conv_cons_cons (a b : ℂ) (tail : List ℂ) (L : ℂ) :
    exponentialConvolution (a :: b :: tail) L =
      hbStep a (exponentialConvolution (b :: tail)) L := rfl

private lemma hb_integral_one_sub_pow (r : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ r = 1 / ((r : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => t ^ r) (1 : ℝ)
  simp only [sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero r)] at h
  rw [h]

private lemma hbStep_norm_le (a : ℂ) (F : ℂ → ℂ) (L : ℂ) (r : ℕ) (μ : ℝ)
    (ha : μ ≤ (a * L).re)
    (hF : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖F (L * (1 - (t : ℂ)))‖ ≤ ‖L‖ ^ r * (1 - t) ^ r * Real.exp (-((1 - t) * μ)) / (r.factorial : ℝ)) :
    ‖hbStep a F L‖ ≤ ‖L‖ ^ (r + 1) * Real.exp (-μ) / ((r + 1).factorial : ℝ) := by
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))‖ ≤
        ‖L‖ ^ r * (1 - t) ^ r * Real.exp (-μ) / (r.factorial : ℝ) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have h1t : 0 ≤ 1 - t := by linarith
    have hre : (-a * (L * (t : ℂ))).re = -(t * (a * L).re) := by
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have hnorm : ‖Complex.exp (-a * (L * (t : ℂ)))‖ = Real.exp (-(t * (a * L).re)) := by
      rw [Complex.norm_exp, hre]
    have hF' := hF t ht0 ht1
    have hexp : Real.exp (-(t * (a * L).re)) * Real.exp (-((1 - t) * μ)) ≤ Real.exp (-μ) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ha)]
    calc ‖Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))‖
        = ‖Complex.exp (-a * (L * (t : ℂ)))‖ * ‖F (L * (1 - (t : ℂ)))‖ := norm_mul _ _
      _ ≤ Real.exp (-(t * (a * L).re)) *
            (‖L‖ ^ r * (1 - t) ^ r * Real.exp (-((1 - t) * μ)) / (r.factorial : ℝ)) := by
          rw [hnorm]
          exact mul_le_mul_of_nonneg_left hF' (Real.exp_pos _).le
      _ = (‖L‖ ^ r * (1 - t) ^ r / (r.factorial : ℝ)) *
            (Real.exp (-(t * (a * L).re)) * Real.exp (-((1 - t) * μ))) := by ring
      _ ≤ (‖L‖ ^ r * (1 - t) ^ r / (r.factorial : ℝ)) * Real.exp (-μ) := by
          apply mul_le_mul_of_nonneg_left hexp
          exact div_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg h1t _))
            (Nat.cast_nonneg _)
      _ = ‖L‖ ^ r * (1 - t) ^ r * Real.exp (-μ) / (r.factorial : ℝ) := by ring
  have hcont : Continuous (fun t : ℝ => (‖L‖ ^ r * Real.exp (-μ) / (r.factorial : ℝ)) * (1 - t) ^ r) := by
    fun_prop
  have hint : ‖∫ t in (0 : ℝ)..1, Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))‖ ≤
      ∫ t in (0 : ℝ)..1, (‖L‖ ^ r * Real.exp (-μ) / (r.factorial : ℝ)) * (1 - t) ^ r := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · exact MeasureTheory.ae_of_all _ (fun t ht => by
        have h := hpt t ht
        calc _ ≤ _ := h
          _ = _ := by ring)
    · exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, hb_integral_one_sub_pow] at hint
  have hfac : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  unfold hbStep
  rw [norm_mul, hfac]
  calc ‖L‖ * ‖∫ t in (0 : ℝ)..1, Complex.exp (-a * (L * (t : ℂ))) * F (L * (1 - (t : ℂ)))‖
      ≤ ‖L‖ * ((‖L‖ ^ r * Real.exp (-μ) / (r.factorial : ℝ)) * (1 / ((r : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = ‖L‖ ^ (r + 1) * Real.exp (-μ) / (((r : ℝ) + 1) * (r.factorial : ℝ)) := by
        have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
        have hr2 : (r.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        ring

/-- Hermite-type bound: if all `z * L` for the `r + 1` costs `z` have real part at least `μ`, then the convolution is
at most `|L|^r e^{-μ} / r!`. -/
private lemma hb_conv_norm_le (r : ℕ) :
    ∀ (c : List ℂ), c.length = r + 1 → ∀ (L : ℂ) (μ : ℝ), (∀ z ∈ c, μ ≤ (z * L).re) →
      ‖exponentialConvolution c L‖ ≤ ‖L‖ ^ r * Real.exp (-μ) / (r.factorial : ℝ) := by
  induction r with
  | zero =>
    intro c hc L μ hμ
    rcases c with _ | ⟨a, _ | ⟨b, tail⟩⟩
    · simp only [List.length_nil] at hc
      omega
    · rw [hb_conv_one, Complex.norm_exp]
      have ha := hμ a (by simp)
      have hre : (-a * L).re = -(a * L).re := by simp [Complex.mul_re]
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul]
      apply Real.exp_le_exp.mpr
      rw [hre]
      linarith
    · simp only [List.length_cons] at hc
      omega
  | succ n ih =>
    intro c hc L μ hμ
    rcases c with _ | ⟨a, _ | ⟨b, tail⟩⟩
    · simp only [List.length_nil] at hc
      omega
    · simp only [List.length_cons, List.length_nil] at hc
      omega
    · rw [hb_conv_cons_cons]
      apply hbStep_norm_le a _ L n μ (hμ a (by simp))
      intro t ht0 ht1
      have hlen : (b :: tail).length = n + 1 := by
        simp only [List.length_cons] at hc ⊢
        omega
      have hμt : ∀ z ∈ b :: tail, (1 - t) * μ ≤ (z * (L * (1 - (t : ℂ)))).re := by
        intro z hz
        have h1 : (z * (L * (1 - (t : ℂ)))).re = (1 - t) * (z * L).re := by
          have : z * (L * (1 - (t : ℂ))) = ((1 - t : ℝ) : ℂ) * (z * L) := by
            push_cast
            ring
          rw [this, Complex.re_ofReal_mul]
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hμ z (by simp [hz])) (by linarith)
      have hnorm : ‖L * (1 - (t : ℂ))‖ = ‖L‖ * (1 - t) := by
        rw [norm_mul]
        have : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h := ih (b :: tail) hlen (L * (1 - (t : ℂ))) ((1 - t) * μ) hμt
      rw [hnorm, mul_pow] at h
      exact h

/-- Shifting every cost by `c` multiplies the convolution by `e^{-cL}`. -/
private lemma hb_conv_map_add : ∀ (l : List ℂ) (c L : ℂ),
    exponentialConvolution (l.map (· + c)) L = Complex.exp (-c * L) * exponentialConvolution l L
  | [], c, L => by simp [exponentialConvolution]
  | [x], c, L => by
      simp only [List.map_cons, List.map_nil, hb_conv_one]
      rw [← Complex.exp_add]
      congr 1
      ring
  | x :: y :: t, c, L => by
      have ih := hb_conv_map_add (y :: t) c
      simp only [List.map_cons] at ih ⊢
      rw [hb_conv_cons_cons, hb_conv_cons_cons]
      unfold hbStep
      simp_rw [ih]
      rw [← mul_assoc, mul_comm (Complex.exp (-c * L)) L, mul_assoc,
        ← intervalIntegral.integral_const_mul (Complex.exp (-c * L))]
      congr 1
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      have hexp : Complex.exp (-(x + c) * (L * (u : ℂ))) * Complex.exp (-c * (L * (1 - (u : ℂ)))) =
          Complex.exp (-c * L) * Complex.exp (-x * (L * (u : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
      calc Complex.exp (-(x + c) * (L * (u : ℂ))) *
            (Complex.exp (-c * (L * (1 - (u : ℂ)))) * exponentialConvolution (y :: t) (L * (1 - (u : ℂ))))
          = (Complex.exp (-(x + c) * (L * (u : ℂ))) * Complex.exp (-c * (L * (1 - (u : ℂ))))) *
              exponentialConvolution (y :: t) (L * (1 - (u : ℂ))) := by ring
        _ = _ := by rw [hexp]; ring

/-- The kernel product over a subset of the poles. -/
private def hbP {r : ℕ} (A : Fin (r + 1) → ℂ) (S : Finset (Fin (r + 1))) (s : ℂ) : ℂ :=
  ∏ j ∈ S, (s + A j)⁻¹

/-- The normalized circle integral of the kernel over a subset of the poles. -/
private def hbI {r : ℕ} (A : Fin (r + 1) → ℂ) (L c : ℂ) (R : ℝ) (S : Finset (Fin (r + 1))) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ s in C(c, R), Complex.exp (s * L) * hbP A S s

private lemma hb_diffAt {r : ℕ} (A : Fin (r + 1) → ℂ) (L : ℂ) (S : Finset (Fin (r + 1))) {s : ℂ}
    (h : ∀ j ∈ S, s + A j ≠ 0) :
    DifferentiableAt ℂ (fun s => Complex.exp (s * L) * hbP A S s) s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (s * L)) s := by fun_prop
  have h2 : DifferentiableAt ℂ (fun s => ∏ j ∈ S, (s + A j)⁻¹) s :=
    DifferentiableAt.fun_finsetProd (fun j hj =>
      ((differentiableAt_id.add_const (A j)).inv (h j hj)))
  exact h1.mul h2

/-- Newton's identity for the circle integrals: removing either of two poles. -/
private lemma hbI_newton {r : ℕ} (A : Fin (r + 1) → ℂ) (L c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ s ∈ Metric.sphere c R, ∀ j, s + A j ≠ 0) (S : Finset (Fin (r + 1))) {p q : Fin (r + 1)}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    (A p - A q) * hbI A L c R S = hbI A L c R (S.erase p) - hbI A L c R (S.erase q) := by
  have hcont : ∀ T : Finset (Fin (r + 1)),
      CircleIntegrable (fun s => Complex.exp (s * L) * hbP A T s) c R := by
    intro T
    apply ContinuousOn.circleIntegrable hR
    intro s hs
    exact (hb_diffAt A L T (fun j _ => h s hs j)).continuousAt.continuousWithinAt
  have hpt : Set.EqOn (fun s => (A p - A q) * (Complex.exp (s * L) * hbP A S s))
      (fun s => Complex.exp (s * L) * hbP A (S.erase p) s -
        Complex.exp (s * L) * hbP A (S.erase q) s) (Metric.sphere c R) := by
    intro s hs
    have hp0 := h s hs p
    have hq0 := h s hs q
    have hqp : q ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩
    have hpq' : p ∈ S.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
    simp only [hbP]
    rw [← Finset.mul_prod_erase S _ hp, ← Finset.mul_prod_erase (S.erase p) _ hqp,
      ← Finset.mul_prod_erase (S.erase q) _ hpq', Finset.erase_right_comm]
    have e : A p - A q = (s + A p) - (s + A q) := by ring
    rw [e]
    field_simp
  unfold hbI
  rw [mul_left_comm, ← circleIntegral.integral_const_mul, circleIntegral.integral_congr hR hpt,
    circleIntegral.integral_sub (hcont _) (hcont _), mul_sub]

/-- A circle with no pole of `S` in its closed disc carries no integral. -/
private lemma hbI_eq_zero {r : ℕ} (A : Fin (r + 1) → ℂ) (L c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (S : Finset (Fin (r + 1))) (h : ∀ j ∈ S, R < ‖A j + c‖) : hbI A L c R S = 0 := by
  have hne : ∀ s ∈ Metric.closedBall c R, ∀ j ∈ S, s + A j ≠ 0 := by
    intro s hs j hj hsj
    have hs' : ‖s - c‖ ≤ R := by simpa [dist_eq_norm] using hs
    have : s - c = -(A j + c) := by linear_combination hsj
    rw [this, norm_neg] at hs'
    linarith [h j hj]
  have hd : ∀ s ∈ Metric.closedBall c R, DifferentiableAt ℂ (fun s => Complex.exp (s * L) * hbP A S s) s :=
    fun s hs => hb_diffAt A L S (hne s hs)
  unfold hbI
  rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR Set.countable_empty
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Metric.ball_subset_closedBall hs.1)), mul_zero]

/-- Reindexing a subset of `k + 1` poles by `Fin (k + 1)`. -/
private lemma hbP_reindex {r : ℕ} (A : Fin (r + 1) → ℂ) (S : Finset (Fin (r + 1))) {k : ℕ}
    (hS : S.card = k + 1) :
    ∃ b : Fin (k + 1) → ℂ, (∀ i, ∃ j ∈ S, b i = A j) ∧ ∀ s, hbP A S s = ∏ i, (s + b i)⁻¹ := by
  let e := S.orderIsoOfFin hS
  refine ⟨fun i => A (e i), fun i => ⟨e i, (e i).2, rfl⟩, fun s => ?_⟩
  unfold hbP
  rw [← Finset.prod_coe_sort S]
  exact (Equiv.prod_comp e.toEquiv (fun x : S => (s + A x)⁻¹)).symm

/-- On a big circle about `0`, the integral over a subset is the convolution of its costs. -/
private lemma hbI_zero_eq_conv {r : ℕ} (A : Fin (r + 1) → ℂ) (L : ℂ) {R : ℝ}
    (S : Finset (Fin (r + 1))) {k : ℕ} (b : Fin (k + 1) → ℂ) (hbR : ∀ i, ‖b i‖ < R)
    (hP : ∀ s, hbP A S s = ∏ i, (s + b i)⁻¹) :
    hbI A L 0 R S = exponentialConvolution (List.ofFn b) L := by
  rw [exponentialConvolution_eq_circleIntegral k b L R hbR, normalizedCircleIntegral_eq]
  unfold hbI
  simp_rw [hP]

/-- Moving the centre of a circle integral to `0`. -/
private lemma hb_circleIntegral_center (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    (∮ z in C(c, R), f z) = ∮ z in C(0, R), f (c + z) := by
  unfold circleIntegral
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  simp [deriv_circleMap, circleMap]

/-- A circle about `w` that encloses every pole of `S` carries the whole convolution. -/
private lemma hbI_cluster {r : ℕ} (A : Fin (r + 1) → ℂ) (L w : ℂ) {ρ R : ℝ}
    (hA : ∀ j, ‖A j‖ < R) (S : Finset (Fin (r + 1))) {k : ℕ} (hS : S.card = k + 1)
    (hin : ∀ j ∈ S, ‖A j - w‖ < ρ) :
    hbI A L (-w) ρ S = hbI A L 0 R S := by
  obtain ⟨b, hb, hP⟩ := hbP_reindex A S hS
  have hbR : ∀ i, ‖b i‖ < R := fun i => by
    obtain ⟨j, -, hj⟩ := hb i
    rw [hj]
    exact hA j
  have hbρ : ∀ i, ‖b i + -w‖ < ρ := fun i => by
    obtain ⟨j, hjS, hj⟩ := hb i
    rw [hj, ← sub_eq_add_neg]
    exact hin j hjS
  rw [hbI_zero_eq_conv A L S b hbR hP]
  have hE : exponentialConvolution (List.ofFn (fun i => b i + -w)) L =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, ρ), Complex.exp (z * L) * ∏ i, (z + (b i + -w))⁻¹ := by
    rw [exponentialConvolution_eq_circleIntegral k _ L ρ hbρ, normalizedCircleIntegral_eq]
  have hlist : List.ofFn (fun i => b i + -w) = (List.ofFn b).map (· + -w) := by
    rw [List.map_ofFn]
    rfl
  rw [hlist, hb_conv_map_add] at hE
  unfold hbI
  rw [hb_circleIntegral_center]
  have hpt : ∀ z : ℂ, Complex.exp ((-w + z) * L) * hbP A S (-w + z) =
      Complex.exp (-w * L) * (Complex.exp (z * L) * ∏ i, (z + (b i + -w))⁻¹) := by
    intro z
    rw [hP, ← mul_assoc, ← Complex.exp_add]
    congr 1
    · congr 1
      ring
    · exact Finset.prod_congr rfl fun i _ => by rw [show -w + z + b i = z + (b i + -w) by ring]
  simp_rw [hpt]
  rw [circleIntegral.integral_const_mul, mul_left_comm, ← hE, ← mul_assoc, ← Complex.exp_add]
  simp

/-- The difference between the big circle and the small circles at the values in `V`, over a subset of the poles. -/
private def hbD {r : ℕ} (A : Fin (r + 1) → ℂ) (L : ℂ) (R : ℝ) (V : Finset ℝ) (ρ : ℝ → ℝ)
    (S : Finset (Fin (r + 1))) : ℂ :=
  hbI A L 0 R S - ∑ v ∈ V, hbI A L (-(v : ℂ)) (ρ v) S

private lemma hbD_newton {r : ℕ} (A : Fin (r + 1) → ℂ) (L : ℂ) {R : ℝ} (hR : 0 ≤ R) (V : Finset ℝ)
    (ρ : ℝ → ℝ) (hρ0 : ∀ v ∈ V, 0 ≤ ρ v) (h0 : ∀ s ∈ Metric.sphere (0 : ℂ) R, ∀ j, s + A j ≠ 0)
    (hv : ∀ v ∈ V, ∀ s ∈ Metric.sphere (-(v : ℂ)) (ρ v), ∀ j, s + A j ≠ 0)
    (S : Finset (Fin (r + 1))) {p q : Fin (r + 1)} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    (A p - A q) * hbD A L R V ρ S = hbD A L R V ρ (S.erase p) - hbD A L R V ρ (S.erase q) := by
  unfold hbD
  rw [mul_sub, Finset.mul_sum, hbI_newton A L 0 hR h0 S hp hq hpq,
    Finset.sum_congr rfl (fun (v : ℝ) hv' => hbI_newton A L (-(v : ℂ)) (hρ0 v hv') (hv v hv') S hp hq hpq),
    Finset.sum_sub_distrib]
  ring

private lemma hb_newton_bound {d D X Y : ℂ} {δ B : ℝ} (hδ : 0 < δ) (hd : δ ≤ ‖d‖)
    (h : d * D = X - Y) (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) : ‖D‖ ≤ 2 * B / δ := by
  rw [le_div_iff₀ hδ]
  calc ‖D‖ * δ ≤ ‖D‖ * ‖d‖ := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = ‖d * D‖ := by rw [norm_mul, mul_comm]
    _ = ‖X - Y‖ := by rw [h]
    _ ≤ ‖X‖ + ‖Y‖ := norm_sub_le _ _
    _ ≤ 2 * B := by linarith

private lemma hb_beta_norm {θ ν ρ : ℝ} {β : ℂ} (hθ : 0 ≤ θ) (hν : 0 ≤ ν) (hρ1 : ρ ≤ 1)
    (h : |β.im| ≤ θ * ν * ρ ∧ |β.re| ≤ θ * ν) : ‖β‖ ≤ 2 * θ * ν := by
  have h1 := Complex.norm_le_abs_re_add_abs_im β
  have h2 : θ * ν * ρ ≤ θ * ν := mul_le_of_le_one_right (mul_nonneg hθ hν) hρ1
  linarith [h.1, h.2]

private lemma hb_re_lower {θ ν : ℝ} {β L : ℂ} (hθ : 0 ≤ θ) (hν : 0 ≤ ν) (hL : 0 < L.re)
    (h : |β.im| ≤ θ * ν * (L.re / ‖L‖) ∧ |β.re| ≤ θ * ν) :
    (1 - 2 * θ) * ν * L.re ≤ (((ν : ℂ) + β) * L).re := by
  have hLn : 0 < ‖L‖ := lt_of_lt_of_le hL (le_trans (le_abs_self _) (Complex.abs_re_le_norm L))
  have hre : (((ν : ℂ) + β) * L).re = ν * L.re + β.re * L.re - β.im * L.im := by
    simp [Complex.mul_re]
    ring
  have h1 : |β.re * L.re| ≤ θ * ν * L.re := by
    rw [abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_right h.2 hL.le
  have h2 : |β.im * L.im| ≤ θ * ν * L.re := by
    rw [abs_mul]
    have hIm : |L.im| ≤ ‖L‖ := Complex.abs_im_le_norm L
    calc |β.im| * |L.im| ≤ (θ * ν * (L.re / ‖L‖)) * ‖L‖ :=
          mul_le_mul h.1 hIm (abs_nonneg _) (by positivity)
      _ = θ * ν * L.re := by field_simp
  have h3 := neg_abs_le (β.re * L.re)
  have h4 := le_abs_self (β.im * L.im)
  rw [hre]
  linarith

private lemma hb_dist {θ νp νq : ℝ} {βp βq : ℂ} (hp : ‖βp‖ ≤ 2 * θ * νp) (hq : ‖βq‖ ≤ 2 * θ * νq) :
    |νp - νq| - 2 * θ * νp - 2 * θ * νq ≤ ‖((νp : ℂ) + βp) - ((νq : ℂ) + βq)‖ := by
  have e : ((νp : ℂ) + βp) - ((νq : ℂ) + βq) = ((νp - νq : ℝ) : ℂ) + (βp - βq) := by
    push_cast
    ring
  rw [e]
  have h1 : ‖((νp - νq : ℝ) : ℂ)‖ = |νp - νq| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖((νp - νq : ℝ) : ℂ)‖ ≤ ‖((νp - νq : ℝ) : ℂ) + (βp - βq)‖ + ‖βp - βq‖ := by
    have := norm_sub_le (((νp - νq : ℝ) : ℂ) + (βp - βq)) (βp - βq)
    rwa [add_sub_cancel_right] at this
  have h3 := norm_sub_le βp βq
  linarith

/-- Among `n + 1` indices, two lie at least `n` apart. -/
private lemma hb_spread {r : ℕ} (S : Finset (Fin (r + 1))) {n : ℕ} (hS : S.card = n + 1) :
    ∃ i ∈ S, ∃ j ∈ S, (i : ℕ) + n ≤ j := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨S.min' hne, S.min'_mem hne, S.max' hne, S.max'_mem hne, ?_⟩
  have hsub : S.image Fin.val ⊆ Finset.Icc ((S.min' hne : ℕ)) ((S.max' hne : ℕ)) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨Fin.le_iff_val_le_val.mp (S.min'_le x hx),
      Fin.le_iff_val_le_val.mp (S.le_max' x hx)⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, hS, Nat.card_Icc] at hc
  omega

/-- A power of `x` is eventually below `e^{δ x}`. -/
private lemma hb_pow_le_exp (σ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₁ : ℝ, ∀ x : ℝ, L₁ ≤ x → x ^ σ ≤ Real.exp (δ * x) := by
  set C : ℝ := (2 / δ) ^ σ * (σ.factorial : ℝ) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨max 0 (2 * Real.log C / δ), fun x hx => ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
  have hxl : 2 * Real.log C / δ ≤ x := le_trans (le_max_right _ _) hx
  have hlog : Real.log C ≤ δ * x / 2 := by
    rw [div_le_iff₀ hδ] at hxl
    linarith
  have h1 := Real.pow_div_factorial_le_exp (δ * x / 2) (by positivity) σ
  have hf : (σ.factorial : ℝ) ≠ 0 := by positivity
  have h2 : x ^ σ = C * ((δ * x / 2) ^ σ / (σ.factorial : ℝ)) := by
    rw [hC, mul_assoc, mul_div_cancel₀ _ hf, ← mul_pow]
    congr 1
    field_simp
  calc x ^ σ = C * ((δ * x / 2) ^ σ / (σ.factorial : ℝ)) := h2
    _ ≤ C * Real.exp (δ * x / 2) := mul_le_mul_of_nonneg_left h1 hC0.le
    _ = Real.exp (Real.log C + δ * x / 2) := by rw [Real.exp_add, Real.exp_log hC0]
    _ ≤ Real.exp (δ * x) := Real.exp_le_exp.mpr (by linarith)

/-- The recursion with explicit constants. -/
private theorem hb_core (a N ε g θ δ' : ℝ) (n₀ : ℕ) (ha : 0 < a) (hε : 0 < ε) (hg : 0 < g)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 12) (hθε : 2 * θ * (|N| + 1) ≤ ε / 2)
    (hθg : 4 * θ * (|N| + 1) ≤ g / 2) (hθ3 : 4 * θ * (|N| + 1) ≤ 1 / 4)
    (hδ0 : 0 ≤ δ') (hδa : δ' ≤ a / 12) (hδε : (n₀ : ℝ) * δ' ≤ ε / 2) (hn₀ : |N| + 1 ≤ a * n₀ / 8)
    (r : ℕ) (ν : Fin (r + 1) → ℝ) (β : Fin (r + 1) → ℂ) (L : ℂ) (ρ : ℝ → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (hpair : ∀ j j' : Fin (r + 1), a * |(j : ℝ) - (j' : ℝ)| ≤ ν j + ν j')
    (hsep : ∀ j j' : Fin (r + 1), ν j ≤ N + 1 → ν j' ≤ N + 1 → ν j ≠ ν j' → g ≤ |ν j - ν j'|)
    (hβ : ∀ j, |(β j).im| ≤ θ * ν j * (L.re / ‖L‖) ∧ |(β j).re| ≤ θ * ν j)
    (hL : 1 ≤ L.re) (hLe : ‖L‖ ≤ Real.exp (δ' * L.re))
    (hρ : ∀ v ∈ Finset.univ.image ν, v < N → 0 < ρ v ∧ ∀ j, (ν j = v → ‖β j‖ < ρ v) ∧
          (ν j ≠ v → ρ v < ‖((ν j - v : ℝ) : ℂ) + β j‖)) :
    ‖exponentialConvolution (List.ofFn fun j => (ν j : ℂ) + β j) L -
        ∑ v ∈ (Finset.univ.image ν).filter (· < N),
          convolutionCircleAt (fun j => (ν j : ℂ) + β j) L (-(v : ℂ)) (ρ v)‖ ≤
      ((1 + 2 / (min g 1 / 2)) ^ n₀ * (n₀.factorial : ℝ)) *
        ((1 + 16 / a) ^ (r + 1) / (r.factorial : ℝ)) * Real.exp (-((N - ε) * L.re)) := by
  set A : Fin (r + 1) → ℂ := fun j => (ν j : ℂ) + β j with hAdef
  set R : ℝ := 1 + ∑ j, ‖A j‖ with hRdef
  set V : Finset ℝ := (Finset.univ.image ν).filter (· < N) with hVdef
  set δ₀ : ℝ := min g 1 / 2 with hδ₀def
  set K : ℝ := 1 + 16 / a with hKdef
  set e : ℝ := Real.exp (-((N - ε) * L.re)) with hedef
  have he0 : 0 < e := Real.exp_pos _
  have hLre : 0 < L.re := by linarith
  have hLn : 0 < ‖L‖ := lt_of_lt_of_le hLre (le_trans (le_abs_self _) (Complex.abs_re_le_norm L))
  have hρL1 : L.re / ‖L‖ ≤ 1 :=
    (div_le_one hLn).mpr (le_trans (le_abs_self _) (Complex.abs_re_le_norm L))
  have hmin : 0 < min g 1 := lt_min hg one_pos
  have hδ₀ : 0 < δ₀ := by rw [hδ₀def]; linarith
  have hδ₀g : δ₀ ≤ g / 2 := by have := min_le_left g 1; rw [hδ₀def]; linarith
  have hδ₀1 : δ₀ ≤ 1 / 2 := by have := min_le_right g 1; rw [hδ₀def]; linarith
  have hβn : ∀ j, ‖β j‖ ≤ 2 * θ * ν j := fun j => hb_beta_norm hθ0 (hν j) hρL1 (hβ j)
  have hdist : ∀ p q, |ν p - ν q| - 2 * θ * ν p - 2 * θ * ν q ≤ ‖A p - A q‖ :=
    fun p q => hb_dist (hβn p) (hβn q)
  have hreA : ∀ j, (1 - 2 * θ) * ν j * L.re ≤ (A j * L).re :=
    fun j => hb_re_lower hθ0 (hν j) hLre (hβ j)
  have hA : ∀ j, ‖A j‖ < R := fun j => by
    have := Finset.single_le_sum (f := fun j => ‖A j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)
    rw [hRdef]
    linarith
  have hR0 : 0 ≤ R := by linarith [hA 0, norm_nonneg (A 0)]
  have hAv : ∀ j (v : ℝ), A j + -(v : ℂ) = ((ν j - v : ℝ) : ℂ) + β j := fun j v => by
    simp only [hAdef]
    push_cast
    ring
  have hV : ∀ v ∈ V, v < N ∧ 0 < ρ v ∧ ∀ j, (ν j = v → ‖β j‖ < ρ v) ∧
      (ν j ≠ v → ρ v < ‖((ν j - v : ℝ) : ℂ) + β j‖) := by
    intro v hv
    rw [hVdef, Finset.mem_filter] at hv
    exact ⟨hv.2, hρ v hv.1 hv.2⟩
  have h0 : ∀ s ∈ Metric.sphere (0 : ℂ) R, ∀ j, s + A j ≠ 0 := by
    intro s hs j hsj
    have hs' : ‖s‖ = R := by simpa using hs
    have : s = -A j := by linear_combination hsj
    rw [this, norm_neg] at hs'
    linarith [hA j]
  have hvs : ∀ v ∈ V, ∀ s ∈ Metric.sphere (-(v : ℂ)) (ρ v), ∀ j, s + A j ≠ 0 := by
    intro v hv s hs j hsj
    have hs' : ‖s - -(v : ℂ)‖ = ρ v := by simpa [dist_eq_norm] using hs
    have : s - -(v : ℂ) = -(A j + -(v : ℂ)) := by linear_combination hsj
    rw [this, norm_neg, hAv] at hs'
    obtain ⟨-, -, hj⟩ := hV v hv
    by_cases hjv : ν j = v
    · have h1 := (hj j).1 hjv
      rw [hjv, sub_self, Complex.ofReal_zero, zero_add] at hs'
      linarith
    · have h1 := (hj j).2 hjv
      linarith
  have hzero : ∀ v ∈ V, ∀ S : Finset (Fin (r + 1)), (∀ j ∈ S, ν j ≠ v) →
      hbI A L (-(v : ℂ)) (ρ v) S = 0 := by
    intro v hv S hS
    obtain ⟨-, hρv, hj⟩ := hV v hv
    exact hbI_eq_zero A L _ hρv.le S (fun j hjS => by rw [hAv]; exact (hj j).2 (hS j hjS))
  have hclus : ∀ v ∈ V, ∀ (S : Finset (Fin (r + 1))) (k : ℕ), S.card = k + 1 →
      (∀ j ∈ S, ν j = v) → hbI A L (-(v : ℂ)) (ρ v) S = hbI A L 0 R S := by
    intro v hv S k hS hSv
    obtain ⟨-, -, hj⟩ := hV v hv
    exact hbI_cluster A L (v : ℂ) hA S hS (fun j hjS => by
      have h1 : A j - (v : ℂ) = β j := by
        simp only [hAdef]
        rw [hSv j hjS]
        ring
      rw [h1]
      exact (hj j).1 (hSv j hjS))
  have hherm : ∀ (S : Finset (Fin (r + 1))) (k : ℕ), S.card = k + 1 → ∀ μ : ℝ,
      (∀ j ∈ S, μ ≤ (A j * L).re) →
        ‖hbI A L 0 R S‖ ≤ Real.exp (k * δ' * L.re - μ) / (k.factorial : ℝ) := by
    intro S k hS μ hμ
    obtain ⟨b, hb, hP⟩ := hbP_reindex A S hS
    have hbR : ∀ i, ‖b i‖ < R := fun i => by
      obtain ⟨j, -, hj⟩ := hb i
      rw [hj]
      exact hA j
    rw [hbI_zero_eq_conv A L S b hbR hP]
    have h1 := hb_conv_norm_le k (List.ofFn b) List.length_ofFn L μ (by
      intro z hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      obtain ⟨j, hjS, hj⟩ := hb i
      rw [hj]
      exact hμ j hjS)
    have h2 : ‖L‖ ^ k ≤ Real.exp (k * δ' * L.re) := by
      calc ‖L‖ ^ k ≤ Real.exp (δ' * L.re) ^ k := pow_le_pow_left₀ (norm_nonneg _) hLe k
        _ = Real.exp (k * δ' * L.re) := by rw [← Real.exp_nat_mul]; ring_nf
    calc _ ≤ ‖L‖ ^ k * Real.exp (-μ) / (k.factorial : ℝ) := h1
      _ ≤ Real.exp (k * δ' * L.re) * Real.exp (-μ) / (k.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (k * δ' * L.re - μ) / (k.factorial : ℝ) := by
          rw [← Real.exp_add]
          ring_nf
  have hDnewton : ∀ (S : Finset (Fin (r + 1))) (p q : Fin (r + 1)), p ∈ S → q ∈ S → p ≠ q →
      (A p - A q) * hbD A L R V ρ S = hbD A L R V ρ (S.erase p) - hbD A L R V ρ (S.erase q) :=
    fun S p q hp hq hpq => hbD_newton A L hR0 V ρ (fun v hv => (hV v hv).2.1.le) h0 hvs S hp hq hpq
  have hDhigh : ∀ S : Finset (Fin (r + 1)), (∀ j ∈ S, N ≤ ν j) → hbD A L R V ρ S = hbI A L 0 R S := by
    intro S hS
    unfold hbD
    rw [Finset.sum_eq_zero (fun v hv => hzero v hv S (fun j hj hjv => by
      have h1 := (hV v hv).1
      have h2 := hS j hj
      linarith)), sub_zero]
  -- terminal lists: all poles within `δ₀`
  have hterm : ∀ k : ℕ, k ≤ n₀ → ∀ S : Finset (Fin (r + 1)), S.card = k + 1 →
      (∀ p ∈ S, ∀ q ∈ S, ‖A p - A q‖ < δ₀) → ‖hbD A L R V ρ S‖ ≤ e := by
    intro k hk S hS hT
    by_cases hlow : ∃ p ∈ S, ν p < N
    · obtain ⟨p, hpS, hpN⟩ := hlow
      have hall : ∀ q ∈ S, ν q = ν p := by
        intro q hqS
        by_contra hne
        have hT' := hT p hpS q hqS
        have hd := hdist p q
        have hpN1 : ν p ≤ |N| + 1 := by have := le_abs_self N; linarith
        have e1 : 2 * θ * ν p ≤ 2 * θ * (|N| + 1) := mul_le_mul_of_nonneg_left hpN1 (by linarith)
        by_cases hq1 : ν q ≤ N + 1
        · have hg' := hsep p q (by linarith) hq1 (Ne.symm hne)
          have hq1' : ν q ≤ |N| + 1 := by have := le_abs_self N; linarith
          have e2 : 2 * θ * ν q ≤ 2 * θ * (|N| + 1) := mul_le_mul_of_nonneg_left hq1' (by linarith)
          linarith
        · push Not at hq1
          have habs : |ν p - ν q| = ν q - ν p := by
            rw [abs_sub_comm]
            exact abs_of_nonneg (by linarith)
          have e3 : (1 - 2 * θ) * (ν p + 1) ≤ (1 - 2 * θ) * ν q :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have e4 : 4 * θ * ν p ≤ 4 * θ * (|N| + 1) := mul_le_mul_of_nonneg_left hpN1 (by linarith)
          linarith
      have hv : ν p ∈ V := by
        rw [hVdef]
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ν (Finset.mem_univ p), hpN⟩
      have hDS : hbD A L R V ρ S = 0 := by
        unfold hbD
        rw [Finset.sum_eq_single_of_mem (ν p) hv (fun v' hv' hne => hzero v' hv' S
            (fun j hj hjv => hne (hjv.symm.trans (hall j hj)))),
          hclus (ν p) hv S k hS hall, sub_self]
      rw [hDS, norm_zero]
      exact he0.le
    · push Not at hlow
      rw [hDhigh S hlow]
      set M := max N 0 with hM
      have hμ : ∀ j ∈ S, (1 - 2 * θ) * M * L.re ≤ (A j * L).re := by
        intro j hj
        have hMj : M ≤ ν j := max_le (hlow j hj) (hν j)
        calc (1 - 2 * θ) * M * L.re ≤ (1 - 2 * θ) * ν j * L.re := by
              apply mul_le_mul_of_nonneg_right _ hLre.le
              exact mul_le_mul_of_nonneg_left hMj (by linarith)
          _ ≤ _ := hreA j
      have hk' : (k : ℝ) * δ' ≤ ε / 2 :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ0) hδε
      have hM1 : M ≤ |N| + 1 := max_le (by linarith [le_abs_self N]) (by positivity)
      have hMN : N ≤ M := le_max_left _ _
      have h2θM : 2 * θ * M ≤ 2 * θ * (|N| + 1) := mul_le_mul_of_nonneg_left hM1 (by linarith)
      have key : (k : ℝ) * δ' - (1 - 2 * θ) * M ≤ -(N - ε) := by linarith
      have key' := mul_le_mul_of_nonneg_right key hLre.le
      have hf : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
      calc ‖hbI A L 0 R S‖ ≤ Real.exp (k * δ' * L.re - (1 - 2 * θ) * M * L.re) / (k.factorial : ℝ) :=
            hherm S k hS _ hμ
        _ ≤ Real.exp (k * δ' * L.re - (1 - 2 * θ) * M * L.re) := div_le_self (Real.exp_pos _).le hf
        _ ≤ e := by
            rw [hedef]
            apply Real.exp_le_exp.mpr
            linarith
  -- bounded sizes
  have hb1 : (1 : ℝ) ≤ 1 + 2 / δ₀ := by
    have : 0 ≤ 2 / δ₀ := by positivity
    linarith
  have hQ : ∀ k : ℕ, k ≤ n₀ → ∀ S : Finset (Fin (r + 1)), S.card = k + 1 →
      ‖hbD A L R V ρ S‖ ≤ (1 + 2 / δ₀) ^ k * e := by
    intro k
    induction k with
    | zero =>
      intro _ S hS
      have hT : ∀ p ∈ S, ∀ q ∈ S, ‖A p - A q‖ < δ₀ := by
        intro p hp q hq
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS
        rw [Finset.mem_singleton] at hp hq
        rw [hp, hq, sub_self, norm_zero]
        exact hδ₀
      rw [pow_zero, one_mul]
      exact hterm 0 (Nat.zero_le _) S hS hT
    | succ m ih =>
      intro hk S hS
      by_cases hP : ∃ p ∈ S, ∃ q ∈ S, δ₀ ≤ ‖A p - A q‖
      · obtain ⟨p, hp, q, hq, hpq⟩ := hP
        have hne : p ≠ q := by
          rintro rfl
          rw [sub_self, norm_zero] at hpq
          linarith
        have hcp : (S.erase p).card = m + 1 := by simp [Finset.card_erase_of_mem hp, hS]
        have hcq : (S.erase q).card = m + 1 := by simp [Finset.card_erase_of_mem hq, hS]
        have hb := hb_newton_bound hδ₀ hpq (hDnewton S p q hp hq hne)
          (ih (by omega) _ hcp) (ih (by omega) _ hcq)
        refine hb.trans ?_
        have hx : 0 ≤ (1 + 2 / δ₀) ^ m * e := by positivity
        calc 2 * ((1 + 2 / δ₀) ^ m * e) / δ₀ = ((1 + 2 / δ₀) ^ m * e) * (2 / δ₀) := by ring
          _ ≤ ((1 + 2 / δ₀) ^ m * e) * (1 + 2 / δ₀) := mul_le_mul_of_nonneg_left (by linarith) hx
          _ = (1 + 2 / δ₀) ^ (m + 1) * e := by ring
      · push Not at hP
        have h1 : (1 : ℝ) ≤ (1 + 2 / δ₀) ^ (m + 1) := one_le_pow₀ hb1
        calc ‖hbD A L R V ρ S‖ ≤ e := hterm (m + 1) hk S hS hP
          _ ≤ (1 + 2 / δ₀) ^ (m + 1) * e := le_mul_of_one_le_left he0.le h1
  -- all sizes
  set KN : ℝ := (1 + 2 / δ₀) ^ n₀ * (n₀.factorial : ℝ) with hKNdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 16 / a := by positivity
    rw [hKdef]
    linarith
  have hK0 : 0 < K := by linarith
  have hKN1 : 1 ≤ KN := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hKN0 : 0 ≤ KN := by linarith
  have hsmall : ∀ n : ℕ, n ≤ n₀ → ∀ S : Finset (Fin (r + 1)), S.card = n + 1 →
      ‖hbD A L R V ρ S‖ ≤ KN * (K ^ (n + 1) / (n.factorial : ℝ)) * e := by
    intro n hn S hS
    refine (hQ n hn S hS).trans ?_
    apply mul_le_mul_of_nonneg_right _ he0.le
    have h1 : (1 + 2 / δ₀) ^ n ≤ (1 + 2 / δ₀) ^ n₀ := pow_le_pow_right₀ hb1 hn
    have h2 : (1 : ℝ) ≤ (n₀.factorial : ℝ) * (K ^ (n + 1) / (n.factorial : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
      calc (n.factorial : ℝ) ≤ n₀.factorial := by exact_mod_cast Nat.factorial_le hn
        _ = n₀.factorial * 1 := (mul_one _).symm
        _ ≤ n₀.factorial * K ^ (n + 1) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) (by positivity)
    calc (1 + 2 / δ₀) ^ n ≤ (1 + 2 / δ₀) ^ n₀ := h1
      _ = (1 + 2 / δ₀) ^ n₀ * 1 := (mul_one _).symm
      _ ≤ (1 + 2 / δ₀) ^ n₀ * ((n₀.factorial : ℝ) * (K ^ (n + 1) / (n.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = KN * (K ^ (n + 1) / (n.factorial : ℝ)) := by rw [hKNdef]; ring
  have hP : ∀ n : ℕ, ∀ S : Finset (Fin (r + 1)), S.card = n + 1 →
      ‖hbD A L R V ρ S‖ ≤ KN * (K ^ (n + 1) / (n.factorial : ℝ)) * e := by
    intro n
    induction n with
    | zero => exact hsmall 0 (Nat.zero_le _)
    | succ m ih =>
      intro S hS
      by_cases hmn : m + 1 ≤ n₀
      · exact hsmall (m + 1) hmn S hS
      push Not at hmn
      have hx : 0 < a * ((m : ℝ) + 1) := by positivity
      have hn₀x : (n₀ : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hmn.le
      have hax : |N| + 1 ≤ a * ((m : ℝ) + 1) / 8 := by
        have := mul_le_mul_of_nonneg_left hn₀x ha.le
        linarith
      by_cases hB : ∀ j ∈ S, a * ((m : ℝ) + 1) / 4 ≤ ν j
      · have hhigh : ∀ j ∈ S, N ≤ ν j := fun j hj => by
          have := hB j hj
          have := le_abs_self N
          linarith
        rw [hDhigh S hhigh]
        have hμ : ∀ j ∈ S, (1 - 2 * θ) * (a * ((m : ℝ) + 1) / 4) * L.re ≤ (A j * L).re := by
          intro j hj
          calc _ ≤ (1 - 2 * θ) * ν j * L.re := by
                apply mul_le_mul_of_nonneg_right _ hLre.le
                exact mul_le_mul_of_nonneg_left (hB j hj) (by linarith)
            _ ≤ _ := hreA j
        refine (hherm S (m + 1) hS _ hμ).trans ?_
        have h1 : ((m : ℝ) + 1) * δ' ≤ ((m : ℝ) + 1) * (a / 12) :=
          mul_le_mul_of_nonneg_left hδa (by positivity)
        have h2 : 2 * θ * (a * ((m : ℝ) + 1) / 4) ≤ (1 / 6) * (a * ((m : ℝ) + 1) / 4) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have key : ((m : ℝ) + 1) * δ' - (1 - 2 * θ) * (a * ((m : ℝ) + 1) / 4) ≤ -(N - ε) := by
          linarith [le_abs_self N]
        have key' := mul_le_mul_of_nonneg_right key hLre.le
        have hexp : Real.exp (((m + 1 : ℕ) : ℝ) * δ' * L.re -
            (1 - 2 * θ) * (a * ((m : ℝ) + 1) / 4) * L.re) ≤ e := by
          rw [hedef]
          apply Real.exp_le_exp.mpr
          push_cast
          linarith
        calc _ ≤ e / ((m + 1).factorial : ℝ) := div_le_div_of_nonneg_right hexp (Nat.cast_nonneg _)
          _ = 1 * (e / ((m + 1).factorial : ℝ)) := (one_mul _).symm
          _ ≤ (KN * K ^ (m + 1 + 1)) * (e / ((m + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hKN1 (one_le_pow₀ hK1))
                (by positivity)
          _ = KN * (K ^ (m + 1 + 1) / ((m + 1).factorial : ℝ)) * e := by ring
      · push Not at hB
        obtain ⟨p, hpS, hpν⟩ := hB
        obtain ⟨i, hiS, j, hjS, hij⟩ := hb_spread S hS
        have hdij : (m : ℝ) + 1 ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
          have h' : ((i : ℕ) : ℝ) + ((m : ℝ) + 1) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        have hsum : a * ((m : ℝ) + 1) ≤ ν i + ν j :=
          le_trans (mul_le_mul_of_nonneg_left hdij ha.le) (hpair i j)
        obtain ⟨q, hqS, hqν⟩ : ∃ q ∈ S, a * ((m : ℝ) + 1) / 2 ≤ ν q := by
          rcases le_total (ν j) (ν i) with h | h
          · exact ⟨i, hiS, by linarith⟩
          · exact ⟨j, hjS, by linarith⟩
        have hqp : q ≠ p := by
          rintro rfl
          linarith
        have hsepqp : a * ((m : ℝ) + 1) / 8 ≤ ‖A q - A p‖ := by
          have hd := hdist q p
          have habs : ν q - ν p ≤ |ν q - ν p| := le_abs_self _
          have e1 : (1 - 2 * θ) * (a * ((m : ℝ) + 1) / 2) ≤ (1 - 2 * θ) * ν q :=
            mul_le_mul_of_nonneg_left hqν (by linarith)
          have e2 : (1 + 2 * θ) * ν p ≤ (1 + 2 * θ) * (a * ((m : ℝ) + 1) / 4) :=
            mul_le_mul_of_nonneg_left hpν.le (by linarith)
          have e3 : θ * (a * ((m : ℝ) + 1)) ≤ (1 / 12) * (a * ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hθ1 hx.le
          linarith
        have hcp : (S.erase p).card = m + 1 := by simp [Finset.card_erase_of_mem hpS, hS]
        have hcq : (S.erase q).card = m + 1 := by simp [Finset.card_erase_of_mem hqS, hS]
        have hb := hb_newton_bound (by positivity : 0 < a * ((m : ℝ) + 1) / 8) hsepqp
          (hDnewton S q p hqS hpS hqp) (ih _ hcq) (ih _ hcp)
        refine hb.trans ?_
        set B : ℝ := KN * (K ^ (m + 1) / (m.factorial : ℝ)) * e with hBdef
        have hB0 : 0 ≤ B := by positivity
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hid : KN * (K ^ (m + 1 + 1) / ((m + 1).factorial : ℝ)) * e = B * (K / ((m : ℝ) + 1)) := by
          rw [hBdef, Nat.factorial_succ]
          push_cast
          field_simp
          ring
        have hid2 : 2 * B / (a * ((m : ℝ) + 1) / 8) = B * ((16 / a) / ((m : ℝ) + 1)) := by
          field_simp
          ring
        rw [hid, hid2]
        apply mul_le_mul_of_nonneg_left _ hB0
        apply div_le_div_of_nonneg_right _ hm1.le
        rw [hKdef]
        linarith
  have hfinal : exponentialConvolution (List.ofFn A) L -
      ∑ v ∈ V, convolutionCircleAt A L (-(v : ℂ)) (ρ v) = hbD A L R V ρ Finset.univ := by
    unfold hbD
    congr 1
    · rw [exponentialConvolution_eq_circleIntegral r A L R hA, normalizedCircleIntegral_eq]
      try rfl
  rw [hfinal]
  exact hP r Finset.univ (by rw [Finset.card_univ, Fintype.card_fin])

/- Proof sketch (larger; `lem:mixed-tree`, `08-mixed.tex:358–369,384–408`; extends `exists_convolution_cone_bound`, same `K`,
`s`). Write `a_j := ν_j + β_j`, `ρ_L := Re L/‖L‖`; the poles `-a_j` lie in the cone `|arg(-s)| ≤ θ ρ_L` (`‖β_j‖ ≤ θ ν_j ρ_L`).
The circle about `-v` encloses exactly the poles of value `v`, so the subtracted sum is the sum of the residues at the poles of
value `< N` (`exponentialConvolution_eq_circleIntegral`) and the difference is the sum of the residues at the poles of value
`≥ N`. Enclose these by a cap `Re (-s) = N_c` and the two rays `arg(-s) = ±κρ_L` beyond it, closed at infinity. Put
`g' := min g (ε/4)`; the values `≤ N + 1` are `g`-separated, so take `N_c ∈ [N - g'/2, N + g'/2]` strictly between the largest
value below `N` and the smallest value at least `N` (`N_c := v₀ + g'/2` if a value `v₀ ∈ [N - g'/2, N)` exists, else
`N_c := N - g'/4`), at distance `≥ g'/4` from every value `≤ N + 1`. Choose `κ ≤ ε/(16 (N + 2))`, `θ ≤ κ/4` and `θ (N + 2) ≤ g'/8`. On the cap
`|e^{sL}| ≤ e^{-N_c Re L} e^{|Im s| |Im L|} ≤ e^{-(1 - κ) N_c Re L}` (`|Im s| ≤ κ ρ_L |s|`), every distance is `≥ g'/8` for the
values `≤ N + 1` and a fixed multiple of the sorted index above (`K_N K^{r+1}/r!` with the cap length `O(κ N)`). On the rays at
modulus `x ≥ N_c`, `Re(sL) ≤ -(1 - 2κ) x Re L`, and at most `K (x + 1)` sorted indices need the angular distance bound
`(κ/2) ρ_L x`, so `r! ∏|s + a_j|^{-1} ≤ K^{r+1} (2K/(κ ρ_L))^{K (x + 1)}`. Here the power premise is used:
`1/ρ_L = ‖L‖/Re L ≤ (Re L)^σ`, so this factor is `e^{K (x + 1) (log (2K/κ) + σ log Re L)}`, absorbed by `e^{-κ x Re L}` once
`Re L ≥ L₁(N, ε, g, σ)`; the remaining decay `e^{-(1 - 3κ) x Re L}` with `x ≥ N_c` gives `e^{-(N - ε) Re L}`.
Both premises are needed. (1) `r = 1`, `ν ≡ a/2`, `β = 0`, `N = a/2`;
the difference is the whole convolution `L e^{-(a/2) L}`, and on the logarithmic sector alone `‖L‖` may be `e^{Re L/s}`, which no
`e^{ε Re L}` absorbs when `ε s < 1`: a cluster of value `v ∈ [N, N + ε)` contributes `‖L‖^{|J| - 1} e^{-v Re L}`. (2) Without
separation: `r = 1`, `β = 0`, `ν = (N - η, N + η)`, `ρ (N - η) = η`, `L` real; the difference is `-e^{-(N + η) L}/(2η)`, unbounded
as `η → 0` for fixed `L`. The source claims only `K_N K_*^{r+1}/r! e^{-bN Re L}` above a gap threshold `N' ∈ [2N, 3N]`
(`08-mixed.tex:358–369`), whose slack absorbs the `ρ_L` powers on the logarithmic sector; the form below, cut at `N` with slack `ε`,
needs `‖L‖` polynomial in `Re L`, which holds at the leading fringe (`AngularGeometry.side_buffer` with `retained_buffer` and
`angular_real`, FlagGeometry.lean: `|Z_j| ≤ C Re Z_j (log Re Z_j)^{sidePower + 1}` there). -/
/-- Exponential convolutions with nearly real costs, minus the residues at the values below `N`, decay like
`e^{-(N - ε) Re L}` with the sorted bound `K^{r+1}/r!`, when the values up to `N + 1` are `g`-separated and `‖L‖` is at most a
power of `Re L`. Source: `08-mixed.tex:358–369,384–408`. -/
theorem exists_convolution_cone_high_bound (a : ℝ) (ha : 0 < a) :
    ∃ K s : ℝ, 1 ≤ K ∧ 0 < s ∧ ∀ (N ε g : ℝ) (σ : ℕ), 0 < ε → 0 < g → ∃ θ L₁ KN : ℝ, 0 < θ ∧ 0 ≤ KN ∧
      ∀ (r : ℕ) (ν : Fin (r + 1) → ℝ) (β : Fin (r + 1) → ℂ) (L : ℂ) (ρ : ℝ → ℝ),
        (∀ j, 0 ≤ ν j) → (∀ j j' : Fin (r + 1), a * |(j : ℝ) - (j' : ℝ)| ≤ ν j + ν j') →
        (∀ j j' : Fin (r + 1), ν j ≤ N + 1 → ν j' ≤ N + 1 → ν j ≠ ν j' → g ≤ |ν j - ν j'|) →
        (∀ j, |(β j).im| ≤ θ * ν j * (L.re / ‖L‖) ∧ |(β j).re| ≤ θ * ν j) →
        L₁ ≤ L.re → s * Real.log ‖L‖ < L.re → ‖L‖ ≤ L.re ^ σ →
        (∀ v ∈ Finset.univ.image ν, v < N → 0 < ρ v ∧ ∀ j, (ν j = v → ‖β j‖ < ρ v) ∧
          (ν j ≠ v → ρ v < ‖((ν j - v : ℝ) : ℂ) + β j‖)) →
        ‖exponentialConvolution (List.ofFn fun j => (ν j : ℂ) + β j) L -
            ∑ v ∈ (Finset.univ.image ν).filter (· < N),
              convolutionCircleAt (fun j => (ν j : ℂ) + β j) L (-(v : ℂ)) (ρ v)‖ ≤
          KN * (K ^ (r + 1) / (r.factorial : ℝ)) * Real.exp (-((N - ε) * L.re)) := by
  refine ⟨1 + 16 / a, 1, ?_, one_pos, ?_⟩
  · have : 0 ≤ 16 / a := by positivity
    linarith
  intro N ε g σ hε hg
  set n₀ : ℕ := ⌈8 * (|N| + 1) / a⌉₊ with hn₀def
  have hn₀ : |N| + 1 ≤ a * (n₀ : ℝ) / 8 := by
    have h := Nat.le_ceil (8 * (|N| + 1) / a)
    rw [← hn₀def, div_le_iff₀ ha] at h
    linarith
  set δ' : ℝ := min (a / 12) (ε / (2 * ((n₀ : ℝ) + 1))) with hδ'def
  have hδ'pos : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδa : δ' ≤ a / 12 := min_le_left _ _
  have hδε : (n₀ : ℝ) * δ' ≤ ε / 2 := by
    have h1 : δ' ≤ ε / (2 * ((n₀ : ℝ) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set m : ℝ := min (min ε g) 1 with hmdef
  have hm0 : 0 < m := lt_min (lt_min hε hg) one_pos
  set θ : ℝ := min (1 / 12) (m / (16 * (|N| + 1))) with hθdef
  have hθpos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 12 := min_le_left _ _
  have hθm : θ * (16 * (|N| + 1)) ≤ m := by
    have h := min_le_right (1 / 12 : ℝ) (m / (16 * (|N| + 1)))
    rw [← hθdef, le_div_iff₀ (by positivity)] at h
    exact h
  have hmε : m ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmg : m ≤ g := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm1 : m ≤ 1 := min_le_right _ _
  obtain ⟨L₁', hL₁'⟩ := hb_pow_le_exp σ hδ'pos
  refine ⟨θ, max 1 L₁', (1 + 2 / (min g 1 / 2)) ^ n₀ * (n₀.factorial : ℝ), hθpos, ?_, ?_⟩
  · have h1 : 0 ≤ 2 / (min g 1 / 2) :=
      div_nonneg (by norm_num) (by have := lt_min hg one_pos; linarith)
    exact mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  intro r ν β L ρ hν hpair hsep hβ hL₁ _ hpow hρ
  have hL : 1 ≤ L.re := le_trans (le_max_left _ _) hL₁
  have hLe : ‖L‖ ≤ Real.exp (δ' * L.re) :=
    hpow.trans (hL₁' _ (le_trans (le_max_right _ _) hL₁))
  exact hb_core a N ε g θ δ' n₀ ha hε hg hθpos.le hθ1 (by linarith) (by linarith) (by linarith)
    hδ'pos.le hδa hδε hn₀ r ν β L ρ hν hpair hsep hβ hL hLe hρ

end Hilbert16.MixedLayers
