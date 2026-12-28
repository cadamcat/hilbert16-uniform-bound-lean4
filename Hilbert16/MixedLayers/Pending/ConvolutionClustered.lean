import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionMultiplicity
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterDomain
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedOutsideCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.MixedLayers.Pending.CircleAffine
import Hilbert16.MixedLayers.Pending.CircleExpInvPow
import Hilbert16.MixedLayers.Pending.CircleExpInvPowOut
import Hilbert16.MixedLayers.Pending.ConvolutionContour
import Hilbert16.MixedLayers.Pending.NormalizedCircle
import Hilbert16.MixedLayers.Pending.PartialFractions
/-!
# The whole-cluster formula
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- Proof sketch. Let `a := mixedExactCosts cost L (c₀ L + H)`; `L ≠ 0` from the domain of any
main charge (`mixedMainCharges` is nonempty), so `a j = ν_j + (H / L) * B_j` with
`ν_j := mixedMainCost cost c₀ j`, `B_j := (cost j).2`. Fix `c` by `exists_partialFractions`, and
let `G s := exp (s L) * ∏ (s + a j)⁻¹`.
(1) As in the separated formula, `conv = ∑ v ∈ values a, ∑ k ∈ Icc 1 m_v, c v k * Res v k` with
`Res v k := L ^ (k-1) * exp (-v L) / (k-1)!` (contour on a large circle, `circleIntegral_exp_mul_inv_pow`).
(2) For a main charge `ν` with radius `ρ := radius ν`: by `normalizedCircleIntegral_eq` and
`circleIntegral_affine` with center `-ν`, `w := L⁻¹`, the cluster contribution equals
`(2πi)⁻¹ ∮ s in C(-ν, ‖L⁻¹‖ * ρ), G s`. Algebra: `G (-ν + z / L) / L = exp (-ν L) * L ^ (card - 1) *
(exp z * outside (z/L) (H/L) / ∏ cluster (z + B_j H))`, since for `j` in the cluster
`-ν + z/L + a j = (z + B_j H) / L` and otherwise it is the outside factor.
(3) On `C(-ν, ‖L⁻¹‖ ρ)` no `s + a j` vanishes (the domain inequalities scaled by `‖L‖`); insert the
partial fractions and evaluate with `circleIntegral_exp_mul_inv_pow` / `_outside`: the pole
`-a j` is inside iff `‖L (ν_j - ν) + B_j H‖ < ρ`, i.e. iff `j` is in the cluster. So the cluster
contribution is the part of the sum (1) over values `v` attained in the cluster.
(4) Each value `v ∈ values a` is attained only in one cluster: if `a j = a j'` with
`ν_j ≠ ν_j'`, the domain inequality for `j'` in the cluster of `ν_j` reads
`ρ < ‖B_j H‖`, contradicting `‖B_j H‖ < ρ`. Sum over main charges with
`Finset.sum_fiberwise_of_maps_to` (fibre map `v ↦` the main cost of any index attaining `v`). -/
private lemma mixedExactCosts_eq_main_add (r : ℕ) (cost : MixedCostList r) (c₀ : ℝ)
    (L H : ℂ) (hL : L ≠ 0) (j : Fin (r + 1)) :
    mixedExactCosts cost L ((c₀ : ℂ) * L + H) j =
      (mixedMainCost cost c₀ j : ℂ) + (H / L) * ((cost j).2 : ℂ) := by
  simp only [mixedExactCosts, mixedMainCost]
  push_cast
  field_simp [hL]
  ring

private theorem exponentialConvolution_residueSum (r : ℕ) (a : Fin (r + 1) → ℂ) (L : ℂ)
    (c : ℂ → ℕ → ℂ)
    (hc : ∀ s : ℂ, (∀ j, s + a j ≠ 0) →
      ∏ j, (s + a j)⁻¹ = ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), c v k * ((s + v) ^ k)⁻¹) :
    exponentialConvolution (List.ofFn a) L =
      ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          c v k * (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ)) := by
  classical
  let R : ℝ := 1 + ∑ j : Fin (r + 1), ‖a j‖
  have hR : 0 < R := by
    dsimp [R]
    have hs : 0 ≤ ∑ j : Fin (r + 1), ‖a j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hRad (j : Fin (r + 1)) : ‖a j‖ < R := by
    dsimp [R]
    have hs := Finset.single_le_sum (f := fun i : Fin (r + 1) => ‖a i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    linarith
  have hvRad (v : ℂ) (hv : v ∈ convolutionCostValues a) : ‖v‖ < R := by
    have hv' : v ∈ Finset.univ.image a := by simpa [convolutionCostValues] using hv
    rcases Finset.mem_image.mp hv' with ⟨j, -, rfl⟩
    exact hRad j
  have hNozero (s : ℂ) (hs : s ∈ Metric.sphere 0 R) (j : Fin (r + 1)) : s + a j ≠ 0 := by
    intro hzero
    have hsNorm : ‖s‖ = R := by simpa using (Metric.mem_sphere.mp hs)
    have hnorm : ‖a j‖ = R := by
      have heq : s = -a j := eq_neg_of_add_eq_zero_left hzero
      rw [heq, norm_neg] at hsNorm
      exact hsNorm
    exact (ne_of_lt (hRad j)) hnorm
  have htermCont (v : ℂ) (hv : v ∈ convolutionCostValues a) (k : ℕ) :
      ContinuousOn (fun s : ℂ => c v k *
        (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) (Metric.sphere 0 R) := by
    have hv' : v ∈ Finset.univ.image a := by simpa [convolutionCostValues] using hv
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hv'
    have hden (s : ℂ) (hs : s ∈ Metric.sphere 0 R) : s + v ≠ 0 := by
      rw [← hj]
      exact hNozero s hs j
    have he : Continuous (fun s : ℂ => Complex.exp (s * L)) := by fun_prop
    have hp : Continuous (fun s : ℂ => (s + v) ^ k) := by fun_prop
    have hi : ContinuousOn (fun s : ℂ => ((s + v) ^ k)⁻¹) (Metric.sphere 0 R) :=
      hp.continuousOn.inv₀ fun s hs => pow_ne_zero _ (hden s hs)
    exact continuousOn_const.mul (he.continuousOn.mul hi)
  have hinnerCont (v : ℂ) (hv : v ∈ convolutionCostValues a) :
      ContinuousOn
        (fun s : ℂ => ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          c v k * (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) (Metric.sphere 0 R) := by
    exact continuousOn_finsetSum _ (fun k hk => htermCont v hv k)
  have houterCont : ContinuousOn
      (fun s : ℂ => ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          c v k * (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) (Metric.sphere 0 R) := by
    exact continuousOn_finsetSum _ (fun v hv => hinnerCont v hv)
  have hPFsum :
      (∮ s in C(0, R), Complex.exp (s * L) *
        (∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * ((s + v) ^ k)⁻¹)) =
        ∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * (∮ s in C(0, R), Complex.exp (s * L) * ((s + v) ^ k)⁻¹) := by
    calc
      _ = ∮ s in C(0, R),
          (∑ v ∈ convolutionCostValues a,
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) := by
        apply circleIntegral.integral_congr hR.le
        intro s hs
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        rw [circleIntegral.integral_fun_sum (fun v hv =>
          (hinnerCont v hv).circleIntegrable hR.le)]
        apply Finset.sum_congr rfl
        intro v hv
        rw [circleIntegral.integral_fun_sum (fun k hk =>
          (htermCont v hv k).circleIntegrable hR.le)]
        apply Finset.sum_congr rfl
        intro k hk
        rw [circleIntegral.integral_const_mul]
  have hInt (v : ℂ) (hv : v ∈ convolutionCostValues a) (k : ℕ)
      (hk : k ∈ Finset.Icc 1 (convolutionMultiplicity a v)) :
      (∮ s in C(0, R), Complex.exp (s * L) * ((s + v) ^ k)⁻¹) =
        2 * Real.pi * I *
          (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ)) := by
    apply circleIntegral_exp_mul_inv_pow L 0 v k (Finset.mem_Icc.mp hk).1
    simpa using hvRad v hv
  have hPFEval :
      (∮ s in C(0, R), Complex.exp (s * L) *
        (∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * ((s + v) ^ k)⁻¹)) =
        ∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * (2 * Real.pi * I) *
              (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ)) := by
    rw [hPFsum]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro k hk
    rw [hInt v hv k hk]
    ring
  have hContour :
      exponentialConvolution (List.ofFn a) L =
        (2 * Real.pi * I)⁻¹ *
          (∮ s in C(0, R), Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) := by
    calc
      _ = normalizedCircleIntegral R (fun s =>
          Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) :=
        exponentialConvolution_eq_circleIntegral r a L R hRad
      _ = _ := normalizedCircleIntegral_eq R _
  have hP : (2 * Real.pi * I : ℂ) ≠ 0 := by simp
  calc
    exponentialConvolution (List.ofFn a) L =
        (2 * Real.pi * I)⁻¹ *
          (∮ s in C(0, R), Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) := hContour
    _ = (2 * Real.pi * I)⁻¹ *
          (∮ s in C(0, R), Complex.exp (s * L) *
            (∑ v ∈ convolutionCostValues a,
              ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
                c v k * ((s + v) ^ k)⁻¹)) := by
      congr 1
      apply circleIntegral.integral_congr hR.le
      intro s hs
      change Complex.exp (s * L) * ∏ j, (s + a j)⁻¹ =
        Complex.exp (s * L) *
          (∑ v ∈ convolutionCostValues a,
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), c v k * ((s + v) ^ k)⁻¹)
      rw [hc s (fun j => hNozero s hs j)]
    _ = (2 * Real.pi * I)⁻¹ *
          (∑ v ∈ convolutionCostValues a,
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * (2 * Real.pi * I) *
                (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ))) := by
      rw [hPFEval]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro k hk
      field_simp [hP]

private theorem mixedClusterContribution_shiftedCircle (r : ℕ) (cost : MixedCostList r)
    (c₀ ν ρ : ℝ) (L H : ℂ) (hν : ν ∈ mixedMainCharges cost c₀)
    (hρ : 0 < ρ) (hL : L ≠ 0) :
    mixedClusterContribution cost c₀ ν ρ (L, H) =
      (2 * Real.pi * I)⁻¹ *
        (∮ s in C(-(ν : ℂ), ‖L⁻¹‖ * ρ),
          Complex.exp (s * L) *
            ∏ j, (s + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j)⁻¹) := by
  classical
  let C : Finset (Fin (r + 1)) := mixedCollisionCluster cost c₀ ν
  let O : Finset (Fin (r + 1)) := Finset.univ \ C
  let m : ℕ := C.card
  let b (j : Fin (r + 1)) (z : ℂ) : ℂ :=
    z + (((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L) +
      ((cost j).2 : ℂ) * H
  let G : ℂ → ℂ := fun s => Complex.exp (s * L) *
    ∏ j, (s + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j)⁻¹
  let K : ℂ → ℂ := fun z => Complex.exp z *
    mixedOutsideCluster cost c₀ ν (z / L) (H / L) /
      (∏ j ∈ C, (z + ((cost j).2 : ℂ) * H))
  let S : ℝ := ‖L⁻¹‖ * ρ
  have hcost (j : Fin (r + 1)) := mixedExactCosts_eq_main_add r cost c₀ L H hL j
  have hmemp : C.Nonempty := by
    have hν' : ν ∈ Finset.univ.image (mixedMainCost cost c₀) := by
      simpa [mixedMainCharges] using hν
    rcases Finset.mem_image.mp hν' with ⟨j, hj, hmain⟩
    refine ⟨j, ?_⟩
    simp [C, mixedCollisionCluster, hmain]
  have hm : 1 ≤ m := by
    have hp := Finset.card_pos.mpr hmemp
    dsimp [m]
    omega
  have hCdef : C = Finset.univ.filter (fun j : Fin (r + 1) =>
      mixedMainCost cost c₀ j = ν) := by
    simp [C, mixedCollisionCluster]
  have hBCluster (z : ℂ) (j : Fin (r + 1)) (hj : j ∈ C) :
      b j z = z + ((cost j).2 : ℂ) * H := by
    have hj' : j ∈ Finset.univ.filter (fun i : Fin (r + 1) =>
        mixedMainCost cost c₀ i = ν) := by simpa [hCdef] using hj
    have hmain := (Finset.mem_filter.mp hj').2
    simp [b, hmain]
  have hClusterProd (z : ℂ) :
      (∏ j ∈ C, (b j z)⁻¹) =
        (∏ j ∈ C, (z + ((cost j).2 : ℂ) * H)⁻¹) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hBCluster z j hj]
  have hOdef : O = Finset.univ.filter (fun j : Fin (r + 1) =>
      mixedMainCost cost c₀ j ≠ ν) := by
    ext j
    simp [O, C, mixedCollisionCluster]
  have hcard : O.card + m = r + 1 := by
    have ht := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    simpa [O, m, Finset.card_univ] using ht
  have hshift (j : Fin (r + 1)) (z : ℂ) :
      -(ν : ℂ) + z / L + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j = b j z / L := by
    dsimp [b]
    rw [hcost j]
    push_cast
    field_simp [hL]
    ring
  have hfactor (j : Fin (r + 1)) (z : ℂ) :
      (-(ν : ℂ) + z / L + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j)⁻¹ =
        L * (b j z)⁻¹ := by
    rw [hshift j z, inv_div, div_eq_mul_inv]
  have hprod (z : ℂ) :
      (∏ j, (-(ν : ℂ) + z / L + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j)⁻¹) =
        L ^ (r + 1) * ∏ j, (b j z)⁻¹ := by
    calc
      _ = ∏ j, L * (b j z)⁻¹ := by
        apply Finset.prod_congr rfl
        intro j hj
        exact hfactor j z
      _ = (∏ j : Fin (r + 1), L) * ∏ j, (b j z)⁻¹ := Finset.prod_mul_distrib
      _ = _ := by simp
  have hsplit (z : ℂ) :
      (∏ j ∈ O, (b j z)⁻¹) * (∏ j ∈ C, (b j z)⁻¹) =
        ∏ j, (b j z)⁻¹ := by
    have ht := Finset.prod_filter_mul_prod_filter_not
      (s := (Finset.univ : Finset (Fin (r + 1))))
      (p := fun j => mixedMainCost cost c₀ j = ν) (fun j => (b j z)⁻¹)
    have ht' :
        (∏ j ∈ C, (b j z)⁻¹) * (∏ j ∈ O, (b j z)⁻¹) =
          ∏ j, (b j z)⁻¹ := by
      simpa only [hCdef, hOdef] using ht
    calc
      _ = (∏ j ∈ C, (b j z)⁻¹) * (∏ j ∈ O, (b j z)⁻¹) := by ac_rfl
      _ = _ := ht'
  have hOutside (z : ℂ) :
      mixedOutsideCluster cost c₀ ν (z / L) (H / L) =
        L ^ O.card * ∏ j ∈ O, (b j z)⁻¹ := by
    unfold mixedOutsideCluster
    change (∏ j ∈ O,
        (z / L + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) +
          ((cost j).2 : ℂ) * (H / L))⁻¹) = _
    calc
      _ = ∏ j ∈ O, L * (b j z)⁻¹ := by
        apply Finset.prod_congr rfl
        intro j hj
        have hb : z / L + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) +
            ((cost j).2 : ℂ) * (H / L) = b j z / L := by
          dsimp [b]
          push_cast
          field_simp [hL]
          <;> ring
        rw [hb, inv_div, div_eq_mul_inv]
      _ = _ := by simp [Finset.prod_mul_distrib]
  have hclusterInv (z : ℂ) :
      (∏ j ∈ C, (z + ((cost j).2 : ℂ) * H)⁻¹) =
        (∏ j ∈ C, (z + ((cost j).2 : ℂ) * H))⁻¹ := by
    rw [Finset.prod_inv_distrib]
  have hPowLeft : L ^ (r + 1) * L⁻¹ = L ^ r := by
    rw [pow_succ]
    simp [hL]
  have hexpPow : m - 1 + O.card = r := by omega
  have hPowRight : L ^ (m - 1) * L ^ O.card = L ^ r := by
    rw [← pow_add]
    rw [hexpPow]
  have hKernel (z : ℂ) :
      Complex.exp (((-(ν : ℂ) + z / L) * L)) *
          (∏ j, (-(ν : ℂ) + z / L + mixedExactCosts cost L ((c₀ : ℂ) * L + H) j)⁻¹) * L⁻¹ =
        Complex.exp (-(ν : ℂ) * L) * L ^ (m - 1) * K z := by
    have hexp : Complex.exp ((-(ν : ℂ) + z / L) * L) =
        Complex.exp (-(ν : ℂ) * L) * Complex.exp z := by
      rw [show (-(ν : ℂ) + z / L) * L = -(ν : ℂ) * L + z by
        field_simp [hL]
        <;> ring]
      rw [Complex.exp_add]
    calc
      _ = Complex.exp (-(ν : ℂ) * L) * Complex.exp z *
          (L ^ (r + 1) * ∏ j, (b j z)⁻¹) * L⁻¹ := by rw [hexp, hprod]
      _ = Complex.exp (-(ν : ℂ) * L) * L ^ (r + 1) * L⁻¹ *
          (Complex.exp z * ∏ j, (b j z)⁻¹) := by ring
      _ = Complex.exp (-(ν : ℂ) * L) * (L ^ (r + 1) * L⁻¹) *
          (Complex.exp z * ∏ j, (b j z)⁻¹) := by ring
      _ = Complex.exp (-(ν : ℂ) * L) * L ^ r *
          (Complex.exp z * ∏ j, (b j z)⁻¹) := by rw [hPowLeft]
      _ = Complex.exp (-(ν : ℂ) * L) * L ^ r *
          (Complex.exp z * ((∏ j ∈ O, (b j z)⁻¹) * (∏ j ∈ C, (b j z)⁻¹))) := by
        rw [← hsplit]
      _ = Complex.exp (-(ν : ℂ) * L) * L ^ r *
          ((Complex.exp z * (∏ j ∈ O, (b j z)⁻¹)) * (∏ j ∈ C, (b j z)⁻¹)) := by ring
      _ = Complex.exp (-(ν : ℂ) * L) * L ^ (m - 1) *
          (Complex.exp z * (L ^ O.card * ∏ j ∈ O, (b j z)⁻¹) *
            (∏ j ∈ C, (z + ((cost j).2 : ℂ) * H))⁻¹) := by
        rw [← hPowRight, hClusterProd z, hclusterInv]
        ring
      _ = Complex.exp (-(ν : ℂ) * L) * L ^ (m - 1) *
          (Complex.exp z * mixedOutsideCluster cost c₀ ν (z / L) (H / L) *
            (∏ j ∈ C, (z + ((cost j).2 : ℂ) * H))⁻¹) := by
        rw [← hOutside]
      _ = Complex.exp (-(ν : ℂ) * L) * L ^ (m - 1) * K z := by
        simp [K, div_eq_mul_inv] <;> ring
  have hAffine :
      (∮ s in C(-(ν : ℂ), S), G s) =
        (∮ z in C(0, ρ), G (-(ν : ℂ) + L⁻¹ * z) * L⁻¹) := by
    simpa [S] using
      (circleIntegral_affine (-(ν : ℂ)) L⁻¹ (inv_ne_zero hL) ρ G)
  have hKernel' (z : ℂ) : G (-(ν : ℂ) + L⁻¹ * z) * L⁻¹ =
      Complex.exp (-(ν : ℂ) * L) * L ^ (m - 1) * K z := by
    simpa [G, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hKernel z
  have hAffineEval :
      (∮ s in C(-(ν : ℂ), S), G s) =
        Complex.exp (-(ν : ℂ) * L) * L ^ (m - 1) * (∮ z in C(0, ρ), K z) := by
    rw [hAffine]
    calc
      _ = ∮ z in C(0, ρ), Complex.exp (-(ν : ℂ) * L) * L ^ (m - 1) * K z := by
        apply circleIntegral.integral_congr hρ.le
        intro z hz
        exact hKernel' z
      _ = _ := by rw [circleIntegral.integral_const_mul]
  unfold mixedClusterContribution
  rw [normalizedCircleIntegral_eq ρ K, hAffineEval]
  ring

private theorem partialFraction_circleResidueSum (r : ℕ) (a : Fin (r + 1) → ℂ)
    (L : ℂ) (c : ℂ → ℕ → ℂ)
    (hc : ∀ s : ℂ, (∀ j, s + a j ≠ 0) →
      ∏ j, (s + a j)⁻¹ = ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), c v k * ((s + v) ^ k)⁻¹)
    (center : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hNozero : ∀ s ∈ Metric.sphere center R, ∀ j, s + a j ≠ 0)
    (hClass : ∀ v ∈ convolutionCostValues a,
      ‖center + v‖ < R ∨ R < ‖center + v‖) :
    (2 * Real.pi * I)⁻¹ *
        (∮ s in C(center, R), Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) =
      ∑ v ∈ convolutionCostValues a,
        if ‖center + v‖ < R then
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ))
        else 0 := by
  classical
  have hvNozero (v : ℂ) (hv : v ∈ convolutionCostValues a)
      (s : ℂ) (hs : s ∈ Metric.sphere center R) : s + v ≠ 0 := by
    have hv' : v ∈ Finset.univ.image a := by simpa [convolutionCostValues] using hv
    rcases Finset.mem_image.mp hv' with ⟨j, -, hj⟩
    rw [← hj]
    exact hNozero s hs j
  have htermCont (v : ℂ) (hv : v ∈ convolutionCostValues a) (k : ℕ) :
      ContinuousOn (fun s : ℂ => c v k *
        (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) (Metric.sphere center R) := by
    have he : Continuous (fun s : ℂ => Complex.exp (s * L)) := by fun_prop
    have hp : Continuous (fun s : ℂ => (s + v) ^ k) := by fun_prop
    have hi : ContinuousOn (fun s : ℂ => ((s + v) ^ k)⁻¹) (Metric.sphere center R) :=
      hp.continuousOn.inv₀ fun s hs => pow_ne_zero _ (hvNozero v hv s hs)
    exact continuousOn_const.mul (he.continuousOn.mul hi)
  have hinnerCont (v : ℂ) (hv : v ∈ convolutionCostValues a) :
      ContinuousOn
        (fun s : ℂ => ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          c v k * (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) (Metric.sphere center R) :=
    continuousOn_finsetSum _ (fun k hk => htermCont v hv k)
  have houterCont : ContinuousOn
      (fun s : ℂ => ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          c v k * (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) (Metric.sphere center R) :=
    continuousOn_finsetSum _ (fun v hv => hinnerCont v hv)
  have hPFsum :
      (∮ s in C(center, R), Complex.exp (s * L) *
        (∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * ((s + v) ^ k)⁻¹)) =
        ∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * (∮ s in C(center, R), Complex.exp (s * L) * ((s + v) ^ k)⁻¹) := by
    calc
      _ = ∮ s in C(center, R),
          (∑ v ∈ convolutionCostValues a,
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) := by
        apply circleIntegral.integral_congr hR
        intro s hs
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        rw [circleIntegral.integral_fun_sum (fun v hv =>
          (hinnerCont v hv).circleIntegrable hR)]
        apply Finset.sum_congr rfl
        intro v hv
        rw [circleIntegral.integral_fun_sum (fun k hk =>
          (htermCont v hv k).circleIntegrable hR)]
        apply Finset.sum_congr rfl
        intro k hk
        rw [circleIntegral.integral_const_mul]
  have hInt (v : ℂ) (hv : v ∈ convolutionCostValues a) (k : ℕ)
      (hk : k ∈ Finset.Icc 1 (convolutionMultiplicity a v)) :
      (∮ s in C(center, R), Complex.exp (s * L) * ((s + v) ^ k)⁻¹) =
        if ‖center + v‖ < R then
          2 * Real.pi * I *
            (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ))
        else 0 := by
    rcases hClass v hv with hin | hout
    · simp [hin, circleIntegral_exp_mul_inv_pow L center v k
        (Finset.mem_Icc.mp hk).1 hin]
    · simp [not_lt_of_gt hout,
        circleIntegral_exp_mul_inv_pow_outside L center v hR k hout]
  have hPFEval :
      (∮ s in C(center, R), Complex.exp (s * L) *
        (∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * ((s + v) ^ k)⁻¹)) =
        ∑ v ∈ convolutionCostValues a,
          if ‖center + v‖ < R then
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * (2 * Real.pi * I) *
                (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ))
          else 0 := by
    rw [hPFsum]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hin : ‖center + v‖ < R
    · simp only [if_pos hin]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hInt v hv k hk]
      simp [hin] <;> ring
    · simp only [if_neg hin]
      apply Finset.sum_eq_zero
      intro k hk
      rw [hInt v hv k hk]
      simp [hin]
  have hP : (2 * Real.pi * I : ℂ) ≠ 0 := by simp
  have hProduct :
      (∮ s in C(center, R), Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) =
        ∮ s in C(center, R), Complex.exp (s * L) *
          (∑ v ∈ convolutionCostValues a,
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * ((s + v) ^ k)⁻¹) := by
    apply circleIntegral.integral_congr hR
    intro s hs
    change Complex.exp (s * L) * ∏ j, (s + a j)⁻¹ =
      Complex.exp (s * L) *
        (∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), c v k * ((s + v) ^ k)⁻¹)
    rw [hc s (hNozero s hs)]
  calc
    _ = (2 * Real.pi * I)⁻¹ *
        (∮ s in C(center, R), Complex.exp (s * L) *
          (∑ v ∈ convolutionCostValues a,
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * ((s + v) ^ k)⁻¹)) := by rw [hProduct]
    _ = ∑ v ∈ convolutionCostValues a,
          if ‖center + v‖ < R then
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * (L ^ (k - 1) * Complex.exp (-v * L) /
                ((k - 1).factorial : ℂ))
          else 0 := by
      rw [hPFEval]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hin : ‖center + v‖ < R
      · simp only [if_pos hin]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        field_simp [hP]
        <;> ring
      · simp [hin]

/-- Whole-cluster formula: with exact costs `A_j + ((c₀ L + H) / L) B_j`, the
convolution is the sum over main charges of the normalized cluster contour
integrals, provided each cluster circle encloses exactly its own poles.
Source: `08-mixed.tex:453–479`. -/
theorem exponentialConvolution_clustered (r : ℕ) (cost : MixedCostList r) (c₀ : ℝ)
    (radius : ℝ → ℝ) (L H : ℂ)
    (h : ∀ ν ∈ mixedMainCharges cost c₀, (L, H) ∈ mixedClusterDomain cost c₀ ν (radius ν)) :
    exponentialConvolution (List.ofFn (mixedExactCosts cost L ((c₀ : ℂ) * L + H))) L =
      ∑ ν ∈ mixedMainCharges cost c₀, mixedClusterContribution cost c₀ ν (radius ν) (L, H) := by
  classical
  let a : Fin (r + 1) → ℂ := mixedExactCosts cost L ((c₀ : ℂ) * L + H)
  let vals : Finset ℂ := convolutionCostValues a
  let ν₀ := mixedMainCost cost c₀ (0 : Fin (r + 1))
  have hν₀ : ν₀ ∈ mixedMainCharges cost c₀ := by simp [ν₀, mixedMainCharges]
  have hDomain (ν : ℝ) (hν : ν ∈ mixedMainCharges cost c₀) :
      L ≠ 0 ∧ 0 < radius ν ∧ ∀ j,
        if mixedMainCost cost c₀ j = ν then
          ‖((cost j).2 : ℂ) * H‖ < radius ν
        else radius ν <
          ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L + ((cost j).2 : ℂ) * H‖ := by
    change L ≠ 0 ∧ 0 < radius ν ∧ ∀ j,
      if mixedMainCost cost c₀ j = ν then
        ‖((cost j).2 : ℂ) * H‖ < radius ν
      else radius ν <
        ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L + ((cost j).2 : ℂ) * H‖
    exact h ν hν
  have hL : L ≠ 0 := (hDomain ν₀ hν₀).1
  have hcost (j : Fin (r + 1)) :=
    mixedExactCosts_eq_main_add r cost c₀ L H hL j
  have hshift (j : Fin (r + 1)) (ν : ℝ) :
      L * (a j - (ν : ℂ)) =
        ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L + ((cost j).2 : ℂ) * H := by
    dsimp [a]
    rw [hcost j]
    push_cast
    field_simp [hL]
    <;> ring
  have hLnorm : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hscale (ρ : ℝ) : ‖L‖ * (‖L⁻¹‖ * ρ) = ρ := by
    rw [norm_inv]
    field_simp [ne_of_gt hLnorm]
    <;> ring
  obtain ⟨c, hc⟩ := exists_partialFractions r a
  let E : ℂ → ℂ := fun v =>
    ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
      c v k * (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ))
  have hGlobal : exponentialConvolution (List.ofFn a) L =
      ∑ v ∈ vals, E v := by
    simpa [vals, E] using exponentialConvolution_residueSum r a L c hc
  have hExists (v : ℂ) (hv : v ∈ vals) : ∃ j : Fin (r + 1), a j = v := by
    have hv' : v ∈ Finset.univ.image a := by simpa [vals, convolutionCostValues] using hv
    rcases Finset.mem_image.mp hv' with ⟨j, -, hj⟩
    exact ⟨j, hj⟩
  let idx : (v : ℂ) → v ∈ vals → Fin (r + 1) := fun v hv => Classical.choose (hExists v hv)
  have hidx (v : ℂ) (hv : v ∈ vals) : a (idx v hv) = v :=
    Classical.choose_spec (hExists v hv)
  let label : ℂ → ℝ := fun v =>
    if hv : v ∈ vals then mixedMainCost cost c₀ (idx v hv) else 0
  have hlabel (v : ℂ) (hv : v ∈ vals) :
      label v = mixedMainCost cost c₀ (idx v hv) := by simp [label, hv]
  have hlabelMem (v : ℂ) (hv : v ∈ vals) : label v ∈ mixedMainCharges cost c₀ := by
    simpa [label, hv, mixedMainCharges] using
      (Finset.mem_image_of_mem (mixedMainCost cost c₀)
        (Finset.mem_univ (idx v hv)))
  have hPoleClass (ν : ℝ) (hν : ν ∈ mixedMainCharges cost c₀)
      (v : ℂ) (hv : v ∈ vals) :
      (label v = ν ∧ ‖-(ν : ℂ) + v‖ < ‖L⁻¹‖ * radius ν) ∨
        (label v ≠ ν ∧ ‖L⁻¹‖ * radius ν < ‖-(ν : ℂ) + v‖) := by
    let j := idx v hv
    have hjval : a j = v := hidx v hv
    have hjlabel : mixedMainCost cost c₀ j = label v := by
      simpa [j] using (hlabel v hv).symm
    have hIneq := (hDomain ν hν).2.2 j
    have hshiftv : L * (v - (ν : ℂ)) =
        ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L + ((cost j).2 : ℂ) * H := by
      calc
        _ = L * (a j - (ν : ℂ)) := by rw [hjval]
        _ = _ := hshift j ν
    by_cases heq : label v = ν
    · have hmain : mixedMainCost cost c₀ j = ν := hjlabel.trans heq
      have hbound : ‖((cost j).2 : ℂ) * H‖ < radius ν := by
        have hh := hIneq
        rw [if_pos hmain] at hh
        exact hh
      have hnorm : ‖L‖ * ‖v - (ν : ℂ)‖ = ‖((cost j).2 : ℂ) * H‖ := by
        calc
          _ = ‖L * (v - (ν : ℂ))‖ := by rw [norm_mul]
          _ = ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L +
                ((cost j).2 : ℂ) * H‖ := congrArg norm hshiftv
          _ = _ := by simp [hmain]
      have hmul : ‖L‖ * ‖v - (ν : ℂ)‖ < ‖L‖ * (‖L⁻¹‖ * radius ν) := by
        rw [hnorm]
        calc
          _ < radius ν := hbound
          _ = ‖L‖ * (‖L⁻¹‖ * radius ν) := (hscale (radius ν)).symm
      have hdist : ‖v - (ν : ℂ)‖ < ‖L⁻¹‖ * radius ν := by
        by_contra hn
        have hle : ‖L⁻¹‖ * radius ν ≤ ‖v - (ν : ℂ)‖ := le_of_not_gt hn
        have hmul' := mul_le_mul_of_nonneg_left hle hLnorm.le
        linarith
      have hcenter : -(ν : ℂ) + v = v - (ν : ℂ) := by ring
      exact Or.inl ⟨heq, by simpa [hcenter] using hdist⟩
    · have hmain : mixedMainCost cost c₀ j ≠ ν := by
        intro hmain
        exact heq (hjlabel.symm.trans hmain)
      have hbound : radius ν <
          ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L + ((cost j).2 : ℂ) * H‖ := by
        have hh := hIneq
        rw [if_neg hmain] at hh
        exact hh
      have hnorm : ‖L‖ * ‖v - (ν : ℂ)‖ =
          ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L + ((cost j).2 : ℂ) * H‖ := by
        calc
          _ = ‖L * (v - (ν : ℂ))‖ := by rw [norm_mul]
          _ = _ := congrArg norm hshiftv
      have hmul : ‖L‖ * (‖L⁻¹‖ * radius ν) < ‖L‖ * ‖v - (ν : ℂ)‖ := by
        calc
          _ = radius ν := hscale (radius ν)
          _ < _ := hbound
          _ = _ := hnorm.symm
      have hdist : ‖L⁻¹‖ * radius ν < ‖v - (ν : ℂ)‖ := by
        by_contra hn
        have hle : ‖v - (ν : ℂ)‖ ≤ ‖L⁻¹‖ * radius ν := le_of_not_gt hn
        have hmul' := mul_le_mul_of_nonneg_left hle hLnorm.le
        linarith
      have hcenter : -(ν : ℂ) + v = v - (ν : ℂ) := by ring
      exact Or.inr ⟨heq, by simpa [hcenter] using hdist⟩
  have hNozeroCircle (ν : ℝ) (hν : ν ∈ mixedMainCharges cost c₀) :
      ∀ s ∈ Metric.sphere (-(ν : ℂ)) (‖L⁻¹‖ * radius ν),
        ∀ j : Fin (r + 1), s + a j ≠ 0 := by
    intro s hs j hzero
    have hρ := (hDomain ν hν).2.1
    have hsNorm : ‖s + (ν : ℂ)‖ = ‖L⁻¹‖ * radius ν := by
      have hs' := Metric.mem_sphere.mp hs
      simpa [dist_eq_norm] using hs'
    have hCircle : ‖L * (s + (ν : ℂ))‖ = radius ν := by
      calc
        _ = ‖L‖ * ‖s + (ν : ℂ)‖ := by rw [norm_mul]
        _ = ‖L‖ * (‖L⁻¹‖ * radius ν) := by rw [hsNorm]
        _ = radius ν := hscale (radius ν)
    have hrel : a j - (ν : ℂ) = -(s + (ν : ℂ)) := by
      have hsEq : s = -a j := eq_neg_of_add_eq_zero_left hzero
      rw [hsEq]
      ring
    have hPole : ‖L * (a j - (ν : ℂ))‖ = radius ν := by
      calc
        _ = ‖L * (-(s + (ν : ℂ)))‖ := by rw [hrel]
        _ = ‖L * (s + (ν : ℂ))‖ := by rw [mul_neg, norm_neg]
        _ = _ := hCircle
    have hIneq := (hDomain ν hν).2.2 j
    by_cases hmain : mixedMainCost cost c₀ j = ν
    · have hbound : ‖((cost j).2 : ℂ) * H‖ < radius ν := by
        rw [if_pos hmain] at hIneq
        exact hIneq
      have hform : ‖L * (a j - (ν : ℂ))‖ = ‖((cost j).2 : ℂ) * H‖ := by
        rw [hshift j ν, hmain]
        simp
      rw [hform] at hPole
      linarith
    · have hbound : radius ν <
          ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L + ((cost j).2 : ℂ) * H‖ := by
        rw [if_neg hmain] at hIneq
        exact hIneq
      have hform : ‖L * (a j - (ν : ℂ))‖ =
          ‖((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) * L + ((cost j).2 : ℂ) * H‖ :=
        congrArg norm (hshift j ν)
      rw [hform] at hPole
      linarith
  have hNearIff (ν : ℝ) (hν : ν ∈ mixedMainCharges cost c₀)
      (v : ℂ) (hv : v ∈ vals) :
      (‖-(ν : ℂ) + v‖ < ‖L⁻¹‖ * radius ν) ↔ label v = ν := by
    constructor
    · intro hin
      rcases hPoleClass ν hν v hv with ⟨heq, hinside⟩ | ⟨hne, hout⟩
      · exact heq
      · exact False.elim (by linarith)
    · intro heq
      rcases hPoleClass ν hν v hv with ⟨hlabelEq, hinside⟩ | ⟨hlabelNe, hout⟩
      · exact hinside
      · exact False.elim (hlabelNe heq)
  have hLocal (ν : ℝ) (hν : ν ∈ mixedMainCharges cost c₀) :
      mixedClusterContribution cost c₀ ν (radius ν) (L, H) =
        ∑ v ∈ vals, if label v = ν then E v else 0 := by
    have hρ := (hDomain ν hν).2.1
    have hClass : ∀ v ∈ vals,
        ‖-(ν : ℂ) + v‖ < ‖L⁻¹‖ * radius ν ∨
          ‖L⁻¹‖ * radius ν < ‖-(ν : ℂ) + v‖ := by
      intro v hv
      rcases hPoleClass ν hν v hv with ⟨_, hi⟩ | ⟨_, ho⟩
      · exact Or.inl hi
      · exact Or.inr ho
    have hEval := partialFraction_circleResidueSum r a L c hc
      (-(ν : ℂ)) (‖L⁻¹‖ * radius ν)
      (mul_nonneg (norm_nonneg _) hρ.le)
      (hNozeroCircle ν hν) hClass
    calc
      mixedClusterContribution cost c₀ ν (radius ν) (L, H) =
          (2 * Real.pi * I)⁻¹ *
            (∮ s in C(-(ν : ℂ), ‖L⁻¹‖ * radius ν),
              Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) :=
        mixedClusterContribution_shiftedCircle r cost c₀ ν (radius ν) L H hν hρ hL
      _ = ∑ v ∈ vals,
          if ‖-(ν : ℂ) + v‖ < ‖L⁻¹‖ * radius ν then E v else 0 := by
        simpa [vals, E] using hEval
      _ = ∑ v ∈ vals, if label v = ν then E v else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hin : ‖-(ν : ℂ) + v‖ < ‖L⁻¹‖ * radius ν
        · have hlabelEq := (hNearIff ν hν v hv).mp hin
          rw [if_pos hin, if_pos hlabelEq]
        · have hlabelNe : label v ≠ ν := by
            intro hEq
            exact hin ((hNearIff ν hν v hv).mpr hEq)
          rw [if_neg hin, if_neg hlabelNe]
  have hMap : ∀ v ∈ vals, label v ∈ mixedMainCharges cost c₀ := hlabelMem
  change exponentialConvolution (List.ofFn a) L =
    ∑ ν ∈ mixedMainCharges cost c₀, mixedClusterContribution cost c₀ ν (radius ν) (L, H)
  calc
    _ = ∑ v ∈ vals, E v := hGlobal
    _ = ∑ ν ∈ mixedMainCharges cost c₀,
        ∑ v ∈ vals with label v = ν, E v :=
      (Finset.sum_fiberwise_of_maps_to hMap E).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ν hν
      calc
        _ = ∑ v ∈ vals, if label v = ν then E v else 0 :=
          Finset.sum_filter (fun v => label v = ν) E
        _ = mixedClusterContribution cost c₀ ν (radius ν) (L, H) := (hLocal ν hν).symm

end Hilbert16.MixedLayers
