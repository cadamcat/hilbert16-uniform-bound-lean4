import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionMultiplicity
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionOutsideProduct
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionResiduePolynomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.MixedLayers.Pending.ReciprocalJetDerivative
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma normalized_iteratedDeriv_mul_at_zero {f g : ℂ → ℂ} {q : ℕ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    iteratedDeriv q (f * g) 0 / (q.factorial : ℂ) =
      ∑ k ∈ Finset.range (q + 1),
        (iteratedDeriv k f 0 / (k.factorial : ℂ)) *
          (iteratedDeriv (q - k) g 0 / ((q - k).factorial : ℂ)) := by
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose :
      (q.choose k : ℂ) * (k.factorial : ℂ) * ((q - k).factorial : ℂ) =
        (q.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkq
  have hcoef : (q.choose k : ℂ) / (q.factorial : ℂ) =
      1 / ((k.factorial : ℂ) * ((q - k).factorial : ℂ)) := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos q).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_pos (q - k)).ne']
    exact hchoose
  calc
    (q.choose k : ℂ) * iteratedDeriv k f 0 * iteratedDeriv (q - k) g 0 *
        (q.factorial : ℂ)⁻¹ =
        ((q.choose k : ℂ) / (q.factorial : ℂ)) *
          (iteratedDeriv k f 0 * iteratedDeriv (q - k) g 0) := by ring
    _ = (1 / ((k.factorial : ℂ) * ((q - k).factorial : ℂ))) *
          (iteratedDeriv k f 0 * iteratedDeriv (q - k) g 0) := by rw [hcoef]
    _ = (iteratedDeriv k f 0 / (k.factorial : ℂ)) *
          (iteratedDeriv (q - k) g 0 / ((q - k).factorial : ℂ)) := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne',
        Nat.cast_ne_zero.mpr (Nat.factorial_pos (q - k)).ne']

private lemma reciprocalProduct_analyticAt {I : Type*} [DecidableEq I]
    (J : Finset I) (d : I → ℂ) (hd : ∀ j ∈ J, d j ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ => ∏ j ∈ J, (w + d j)⁻¹) 0 := by
  classical
  have hdenProd : AnalyticAt ℂ (∏ j ∈ J, (fun w : ℂ => w + d j)) 0 :=
    J.analyticAt_prod (fun j hj => by
      exact analyticAt_id.add (analyticAt_const))
  have hdenEq : (∏ j ∈ J, (fun w : ℂ => w + d j)) =
      fun w => ∏ j ∈ J, (w + d j) := by
    funext w
    simp
  have hden : AnalyticAt ℂ (fun w : ℂ => ∏ j ∈ J, (w + d j)) 0 :=
    hdenEq ▸ hdenProd
  have hden0 : (∏ j ∈ J, d j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj => hd j hj)
  have hinv : AnalyticAt ℂ (fun w : ℂ => (∏ j ∈ J, (w + d j))⁻¹) 0 :=
    hden.inv (by simpa using hden0)
  simpa [Finset.prod_inv_distrib] using hinv

private lemma reciprocalProductJet_scale_local {I : Type*} [DecidableEq I]
    (J : Finset I) (d : I → ℂ) (q : ℕ) (h : ℂ) :
    reciprocalProductJet J (fun j => h * d j) q =
      (h⁻¹) ^ (J.card + q) * reciprocalProductJet J d q := by
  classical
  have hprod : (∏ j ∈ J, (h * d j)⁻¹) =
      (h⁻¹) ^ J.card * ∏ j ∈ J, (d j)⁻¹ := by
    calc
      (∏ j ∈ J, (h * d j)⁻¹) =
          ∏ j ∈ J, (d j)⁻¹ * h⁻¹ := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [mul_inv]
        ac_rfl
      _ = (∏ j ∈ J, (d j)⁻¹) * (∏ j ∈ J, h⁻¹) := Finset.prod_mul_distrib
      _ = (h⁻¹) ^ J.card * ∏ j ∈ J, (d j)⁻¹ := by simp [mul_comm]
  have hterm (u : I → ℕ) (hu : u ∈ Finset.piAntidiag J q) :
      (∏ j ∈ J, ((h * d j)⁻¹) ^ u j) =
        (h⁻¹) ^ q * ∏ j ∈ J, ((d j)⁻¹) ^ u j := by
    have huq : J.sum u = q := (Finset.mem_piAntidiag.mp hu).1
    calc
      (∏ j ∈ J, ((h * d j)⁻¹) ^ u j) =
          ∏ j ∈ J, ((d j)⁻¹) ^ u j * (h⁻¹) ^ u j := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [mul_inv, mul_pow]
        ring
      _ = (∏ j ∈ J, ((d j)⁻¹) ^ u j) *
          (∏ j ∈ J, (h⁻¹) ^ u j) := Finset.prod_mul_distrib
      _ = (∏ j ∈ J, ((d j)⁻¹) ^ u j) * (h⁻¹) ^ q := by
        rw [Finset.prod_pow_eq_pow_sum, huq]
      _ = (h⁻¹) ^ q * ∏ j ∈ J, ((d j)⁻¹) ^ u j := by ac_rfl
  have hsum :
      (∑ u ∈ Finset.piAntidiag J q, ∏ j ∈ J, ((h * d j)⁻¹) ^ u j) =
        (h⁻¹) ^ q * ∑ u ∈ Finset.piAntidiag J q,
          ∏ j ∈ J, ((d j)⁻¹) ^ u j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hterm u hu]
  unfold reciprocalProductJet
  rw [hprod, hsum]
  calc
    _ = ((h⁻¹) ^ J.card * (h⁻¹) ^ q) *
        (((-1 : ℂ) ^ q) * (∏ j ∈ J, (d j)⁻¹) *
          ∑ u ∈ Finset.piAntidiag J q, ∏ j ∈ J, ((d j)⁻¹) ^ u j) := by ring
    _ = _ := by rw [← pow_add]

 /-- The retained Laurent expression is the exact separated residue polynomial. Source: `08-mixed.tex:529–553`.

The indices with exact cost ν+B h are precisely the slope group: for an outside-main index use hroom; inside the main cluster use h≠0. Split the outside product into cluster-minus-group and outside-cluster lists. Normalize its derivative via ReciprocalJetDerivative, convolve jets via ReciprocalJetSplit, and scale the inner list via ReciprocalJetScale. Reindex the bounded derivative distribution; no infinite sum occurs. Constants: h nonzero and outside-main denominators nonzero; all multiplicities and derivative ranges remain those of the original cost list. -/
theorem mixedSmallRetainedCoefficient_residue {r : ℕ} (cost : MixedCostList r)
    (c₀ ν : ℝ) (B : ℚ) (h L : ℂ) (hh : h ≠ 0)
    (hroom : h ∈ mixedSmallPoleRoom cost c₀ ν B)
    (hgroup : (mixedSlopeGroup cost c₀ ν B).Nonempty) :
    convolutionResiduePolynomial
      (fun j => (mixedMainCost cost c₀ j : ℂ) + ((cost j).2 : ℂ) * h)
      ((ν : ℂ) + (B : ℂ) * h) L =
      ∑ l ∈ Finset.range (mixedSlopeGroup cost c₀ ν B).card,
        L ^ l * mixedSmallRetainedCoefficient cost c₀ ν B l h := by
  classical
  let C := mixedCollisionCluster cost c₀ ν
  let G := mixedSlopeGroup cost c₀ ν B
  let I := C \ G
  let O := Finset.univ \ C
  let s : Fin (r + 1) → ℂ := fun j => (((cost j).2 - B : ℚ) : ℂ)
  let d : Fin (r + 1) → ℂ := fun j =>
    ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + s j * h
  let a : Fin (r + 1) → ℂ := fun j =>
    (mixedMainCost cost c₀ j : ℂ) + ((cost j).2 : ℂ) * h
  let v : ℂ := (ν : ℂ) + (B : ℂ) * h
  let inner : ℂ → ℂ := fun w => ∏ j ∈ I, (w + h * s j)⁻¹
  let outer : ℂ → ℂ := fun w => ∏ j ∈ O, (w + d j)⁻¹
  have hCmem (j : Fin (r + 1)) : j ∈ C ↔ mixedMainCost cost c₀ j = ν := by
    simp [C, mixedCollisionCluster]
  have hGmem (j : Fin (r + 1)) :
      j ∈ G ↔ j ∈ C ∧ (cost j).2 = B := by
    change j ∈ (mixedCollisionCluster cost c₀ ν).filter (fun j => (cost j).2 = B) ↔ _
    simp only [Finset.mem_filter]
    rfl
  have hGsub : G ⊆ C := by
    intro j hj
    exact (hGmem j).mp hj |>.1
  have hlin (j : Fin (r + 1)) : a j - v = d j := by
    dsimp [a, v, d, s, mixedMainCost]
    push_cast
    ring
  have hav (j : Fin (r + 1)) : a j = v ↔ j ∈ G := by
    constructor
    · intro he
      by_cases hmain : mixedMainCost cost c₀ j = ν
      · have hzero : d j = 0 := by
          calc
            d j = a j - v := (hlin j).symm
            _ = 0 := sub_eq_zero.mpr he
        have hmul : s j * h = 0 := by simpa [d, s, hmain] using hzero
        have hs : s j = 0 := (mul_eq_zero.mp hmul).resolve_right hh
        dsimp [s] at hs
        have hslope : (cost j).2 = B := by
          have hq : (cost j).2 - B = 0 := by exact_mod_cast hs
          exact sub_eq_zero.mp hq
        exact (hGmem j).2 ⟨(hCmem j).2 hmain, hslope⟩
      · have hjnotC : j ∉ C := by
          intro hj
          exact hmain ((hCmem j).1 hj)
        have hzero : d j = 0 := by
          calc
            d j = a j - v := (hlin j).symm
            _ = 0 := sub_eq_zero.mpr he
        exact False.elim ((hroom j hjnotC) hzero)
    · intro hj
      have hjG := (hGmem j).1 hj
      have hmain := (hCmem j).1 hjG.1
      have hB := hjG.2
      simp [a, v, hmain, hB]
  have hExact : Finset.univ.filter (fun j : Fin (r + 1) => a j = v) = G := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hav j
  have hbaseD : ∀ j ∈ I, s j ≠ 0 := by
    intro j hj
    have hjI := Finset.mem_sdiff.mp hj
    have hjnotG : j ∉ G := hjI.2
    have hB : (cost j).2 ≠ B := by
      intro hB
      apply hjnotG
      exact (hGmem j).2 ⟨hjI.1, hB⟩
    dsimp [s]
    exact_mod_cast (sub_ne_zero.mpr hB)
  have hscaledD : ∀ j ∈ I, h * s j ≠ 0 := by
    intro j hj
    exact mul_ne_zero hh (hbaseD j hj)
  have houterD : ∀ j ∈ O, d j ≠ 0 := by
    intro j hj
    exact hroom j (Finset.mem_sdiff.mp hj).2
  have hinnerEval (t : ℂ) (j : Fin (r + 1)) (hj : j ∈ I) :
      t + a j - v = t + h * s j := by
    have hmain : mixedMainCost cost c₀ j = ν := (hCmem j).1 (Finset.mem_sdiff.mp hj).1
    calc
      t + a j - v = t + (a j - v) := by ring
      _ = t + d j := by rw [hlin]
      _ = t + h * s j := by simp [d, s, hmain]; ring
  have houterEval (t : ℂ) (j : Fin (r + 1)) :
      t + a j - v = t + d j := by
    calc
      t + a j - v = t + (a j - v) := by ring
      _ = t + d j := by rw [hlin]
  have hnotExact : (Finset.univ.filter fun j : Fin (r + 1) => a j ≠ v) =
      Finset.univ \ G := by
    ext j
    simp [hav]
  have hI_sub : I ⊆ Finset.univ \ G := by
    intro j hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp hj).2⟩
  have hdiff : (Finset.univ \ G) \ I = O := by
    ext j
    constructor
    · intro hj
      have hUG := (Finset.mem_sdiff.mp hj).1
      have hnotG := (Finset.mem_sdiff.mp hUG).2
      have hnotI := (Finset.mem_sdiff.mp hj).2
      apply Finset.mem_sdiff.mpr
      constructor
      · exact Finset.mem_univ j
      · intro hC
        apply hnotI
        exact Finset.mem_sdiff.mpr ⟨hC, hnotG⟩
    · intro hj
      have hnotC := (Finset.mem_sdiff.mp hj).2
      have hnotG : j ∉ G := fun hG => hnotC (hGsub hG)
      apply Finset.mem_sdiff.mpr
      constructor
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnotG⟩
      · intro hI
        exact hnotC (Finset.mem_sdiff.mp hI).1
  have hsplit : convolutionOutsideProduct a v = fun t => inner t * outer t := by
    funext t
    change (∏ j : Fin (r + 1), if a j = v then 1 else (t + a j - v)⁻¹) = _
    calc
      _ = ∏ j ∈ Finset.univ with a j ≠ v, (t + a j - v)⁻¹ := by
        calc
          _ = ∏ j : Fin (r + 1), if a j ≠ v then (t + a j - v)⁻¹ else 1 := by
            apply Finset.prod_congr rfl
            intro j hj
            by_cases heq : a j = v <;> simp [heq]
          _ = _ := by symm; exact Finset.prod_filter _ _
      _ = ∏ j ∈ Finset.univ \ G, (t + a j - v)⁻¹ := by rw [hnotExact]
      _ = (∏ j ∈ I, (t + a j - v)⁻¹) *
          ∏ j ∈ O, (t + a j - v)⁻¹ := by
        rw [← Finset.prod_sdiff hI_sub, hdiff]
        ac_rfl
      _ = inner t * outer t := by
        have hi : (∏ j ∈ I, (t + a j - v)⁻¹) = inner t := by
          apply Finset.prod_congr rfl
          intro j hj
          rw [hinnerEval t j hj]
        have ho : (∏ j ∈ O, (t + a j - v)⁻¹) = outer t := by
          apply Finset.prod_congr rfl
          intro j hj
          rw [houterEval t j]
        rw [hi, ho]
  have hinnerCoeff (k : ℕ) :
      iteratedDeriv k inner 0 / (k.factorial : ℂ) =
        (h⁻¹) ^ (I.card + k) *
          (iteratedDeriv k (mixedInnerFactor cost c₀ ν B) 0 / (k.factorial : ℂ)) := by
    change iteratedDeriv k (fun w => ∏ j ∈ I, (w + h * s j)⁻¹) 0 /
        (k.factorial : ℂ) = _
    rw [← reciprocalProductJet_eq_iteratedDeriv I (fun j => h * s j) hscaledD k]
    rw [reciprocalProductJet_scale_local I s k h]
    rw [reciprocalProductJet_eq_iteratedDeriv I s hbaseD k]
    rfl
  have houterCoeff (q : ℕ) :
      iteratedDeriv q outer 0 / (q.factorial : ℂ) = mixedSmallOuterJet cost c₀ ν B q h := by
    change iteratedDeriv q (fun w => ∏ j ∈ O, (w + d j)⁻¹) 0 /
        (q.factorial : ℂ) = _
    rw [← reciprocalProductJet_eq_iteratedDeriv O d houterD q]
    rfl
  have hjet (q : ℕ) :
      iteratedDeriv q (convolutionOutsideProduct a v) 0 / (q.factorial : ℂ) =
        ∑ k ∈ Finset.range (q + 1),
          (h⁻¹) ^ (I.card + k) *
            (iteratedDeriv k (mixedInnerFactor cost c₀ ν B) 0 /
              (k.factorial : ℂ)) * mixedSmallOuterJet cost c₀ ν B (q - k) h := by
    calc
      _ = iteratedDeriv q (inner * outer) 0 / (q.factorial : ℂ) := by
        apply congrArg (fun f : ℂ → ℂ => iteratedDeriv q f 0 / (q.factorial : ℂ))
        rw [hsplit]
        funext t
        rfl
      _ = ∑ k ∈ Finset.range (q + 1),
            (iteratedDeriv k inner 0 / (k.factorial : ℂ)) *
              (iteratedDeriv (q - k) outer 0 / ((q - k).factorial : ℂ)) :=
        normalized_iteratedDeriv_mul_at_zero
          (reciprocalProduct_analyticAt I (fun j => h * s j) hscaledD)
          (reciprocalProduct_analyticAt O d houterD)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hinnerCoeff k, houterCoeff (q - k)]
  have hmult : convolutionMultiplicity a v = G.card := by
    simp [convolutionMultiplicity, hExact]
  change convolutionResiduePolynomial a v L =
    ∑ l ∈ Finset.range G.card, L ^ l * mixedSmallRetainedCoefficient cost c₀ ν B l h
  simp only [convolutionResiduePolynomial, hmult]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < G.card := Finset.mem_range.mp hl
  rw [hjet (G.card - 1 - l)]
  have hrange : G.card - 1 - l + 1 = G.card - l := by omega
  rw [hrange]
  simp only [mixedSmallRetainedCoefficient, mixedSmallResidueComponent]
  rw [show G.card = (mixedSlopeGroup cost c₀ ν B).card by rfl]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

end Hilbert16.MixedLayers
