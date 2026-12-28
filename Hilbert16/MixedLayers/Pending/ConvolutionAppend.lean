import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.Pending.ConvolutionContour
/-!
# Peeling the last gap of an exponential convolution
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem exponentialConvolution_snoc_eq_cons {n : ℕ} (a : Fin n → ℂ)
    (b L : ℂ) (R : ℝ) (ha : ∀ j, ‖a j‖ < R) (hb : ‖b‖ < R) :
    exponentialConvolution
        (List.ofFn (@Fin.snoc n (fun _ : Fin (n + 1) => ℂ) a b)) L =
      exponentialConvolution
        (List.ofFn (@Fin.cons n (fun _ : Fin (n + 1) => ℂ) b a)) L := by
  let snoc : Fin (n + 1) → ℂ := @Fin.snoc n (fun _ : Fin (n + 1) => ℂ) a b
  let cons : Fin (n + 1) → ℂ := @Fin.cons n (fun _ : Fin (n + 1) => ℂ) b a
  have hsnoc : ∀ j, ‖snoc j‖ < R := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [snoc] using hb
    · simpa [snoc] using ha i
  have hcons : ∀ j, ‖cons j‖ < R := by
    intro j
    cases j using Fin.cases with
    | zero => simpa [cons] using hb
    | succ i => simpa [cons] using ha i
  rw [exponentialConvolution_eq_circleIntegral n snoc L R hsnoc,
    exponentialConvolution_eq_circleIntegral n cons L R hcons]
  apply congrArg (normalizedCircleIntegral R)
  funext s
  congr 1
  have hprod (s : ℂ) :
      ∏ j : Fin (n + 1), (s + snoc j)⁻¹ =
        ∏ j : Fin (n + 1), (s + cons j)⁻¹ := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp only [snoc, cons, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero,
      Fin.cons_succ]
    ac_rfl
  exact hprod s

private theorem exponentialConvolution_cons_eq_time (a : ℂ) (tail : List ℂ)
    (htail : tail ≠ []) {M : ℝ} :
    exponentialConvolution (a :: tail) (M : ℂ) =
      ∫ s in (0 : ℝ)..M, Complex.exp (-a * (s : ℂ)) *
        exponentialConvolution tail ((M - s : ℝ) : ℂ) := by
  cases tail with
  | nil =>
      exact (htail rfl).elim
  | cons c tail =>
      let f : ℝ → ℂ := fun s => Complex.exp (-a * (s : ℂ)) *
        exponentialConvolution (c :: tail) ((M - s : ℝ) : ℂ)
      have hmul (t : ℝ) : ((M * t : ℝ) : ℂ) = (M : ℂ) * (t : ℂ) := by
        push_cast
        ring
      have hsub (t : ℝ) : ((M - M * t : ℝ) : ℂ) =
          (M : ℂ) * (1 - (t : ℂ)) := by
        push_cast
        ring
      have harg (t : ℝ) : f (M * t) =
          Complex.exp (-a * ((M : ℂ) * (t : ℂ))) *
            exponentialConvolution (c :: tail) ((M : ℂ) * (1 - (t : ℂ))) := by
        dsimp [f]
        rw [hmul, hsub]
      have hscale := intervalIntegral.smul_integral_comp_mul_left
        (f := f) (a := (0 : ℝ)) (b := 1) (c := M)
      rw [show exponentialConvolution (a :: c :: tail) (M : ℂ) =
          (M : ℂ) * ∫ t in (0 : ℝ)..1,
            Complex.exp (-a * ((M : ℂ) * (t : ℂ))) *
              exponentialConvolution (c :: tail) ((M : ℂ) * (1 - (t : ℂ))) from rfl]
      have hfunInt :
          (∫ t in (0 : ℝ)..1,
            Complex.exp (-a * ((M : ℂ) * (t : ℂ))) *
              exponentialConvolution (c :: tail) ((M : ℂ) * (1 - (t : ℂ)))) =
            ∫ t in (0 : ℝ)..1, f (M * t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact (harg t).symm
      rw [hfunInt, ← Complex.real_smul]
      simpa [f] using hscale

/- Proof sketch. Write `l = a :: tail` and represent it by a tuple. A sufficiently large circle
and `exponentialConvolution_eq_circleIntegral` identify the convolutions for `l ++ [b]` and
`b :: l`: their denominator products contain the same factors in a different order. Unfold the
recursive definition for `b :: l` and rescale the unit interval to `[0, M]`; then reflect the
integration variable by `s ↦ M - s` (`intervalIntegral.integral_comp_sub_left`) and commute the
two factors. -/
/-- The convolution with one more final cost is the time convolution of the
shorter convolution with the final exponential. -/
theorem exponentialConvolution_append_singleton (l : List ℂ) (hl : l ≠ []) (b : ℂ) {M : ℝ}
    (hM : 0 ≤ M) :
    exponentialConvolution (l ++ [b]) (M : ℂ) =
      ∫ σ in (0 : ℝ)..M, exponentialConvolution l (σ : ℂ) * Complex.exp (-b * ((M - σ : ℝ) : ℂ)) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a tail =>
      let c : Fin tail.length → ℂ := tail.get
      let u : Fin (tail.length + 1) → ℂ := Fin.cons a c
      have htail : List.ofFn c = tail := by
        simpa [c] using (List.ofFn_get tail)
      have huList : List.ofFn u = a :: tail := by
        rw [List.ofFn_succ]
        simp only [u, Fin.cons_zero, Fin.cons_succ]
        rw [htail]
      have happend :
          List.ofFn (@Fin.snoc (tail.length + 1)
            (fun _ : Fin (tail.length + 2) => ℂ) u b) = (a :: tail) ++ [b] := by
        rw [List.ofFn_succ']
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [huList, List.concat_eq_append]
      have hcons : List.ofFn (Fin.cons b u) = b :: a :: tail := by
        rw [List.ofFn_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [huList]
      let R : ℝ := 1 + (∑ j : Fin (tail.length + 1), ‖u j‖) + ‖b‖
      have hsum (j : Fin (tail.length + 1)) :
          ‖u j‖ ≤ ∑ i : Fin (tail.length + 1), ‖u i‖ := by
        simpa using (Finset.single_le_sum (s := Finset.univ)
          (f := fun i : Fin (tail.length + 1) => ‖u i‖)
          (fun i hi => norm_nonneg _) (Finset.mem_univ j))
      have hu (j : Fin (tail.length + 1)) : ‖u j‖ < R := by
        dsimp [R]
        nlinarith [hsum j, norm_nonneg b]
      have hb : ‖b‖ < R := by
        dsimp [R]
        have hsum_nonneg : 0 ≤ ∑ j : Fin (tail.length + 1), ‖u j‖ :=
          Finset.sum_nonneg fun j hj => norm_nonneg _
        linarith
      have horder :
          exponentialConvolution ((a :: tail) ++ [b]) (M : ℂ) =
            exponentialConvolution (b :: a :: tail) (M : ℂ) := by
        rw [← happend, ← hcons]
        exact exponentialConvolution_snoc_eq_cons u b (M : ℂ) R hu hb
      have htime := exponentialConvolution_cons_eq_time b (a :: tail) (by simp) (M := M)
      rw [horder, htime]
      have hchange :
          (∫ s in (0 : ℝ)..M, Complex.exp (-b * (s : ℂ)) *
            exponentialConvolution (a :: tail) ((M - s : ℝ) : ℂ)) =
          ∫ σ in (0 : ℝ)..M, Complex.exp (-b * ((M - σ : ℝ) : ℂ)) *
            exponentialConvolution (a :: tail)
              ((M - (M - σ) : ℝ) : ℂ) := by
        simpa only [sub_self, sub_zero] using
          (intervalIntegral.integral_comp_sub_left
            (f := fun s : ℝ => Complex.exp (-b * (s : ℂ)) *
              exponentialConvolution (a :: tail) ((M - s : ℝ) : ℂ))
            (a := (0 : ℝ)) (b := M) M).symm
      rw [hchange]
      apply intervalIntegral.integral_congr
      intro σ hσ
      dsimp
      have harg : ((M - (M - σ) : ℝ) : ℂ) = (σ : ℂ) := by
        push_cast
        ring
      rw [harg]
      ring

end Hilbert16.MixedLayers
