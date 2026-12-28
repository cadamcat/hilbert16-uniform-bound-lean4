import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
/-!
# Cauchy estimates on polydiscs with unequal radii

If an analytic function is bounded by `M` on the closed polydisc with center
`c` and radii `r i`, then its Taylor coefficient of multi-index `α` at `c`
(the coordinate jet along the word `0^α₀ 1^α₁ …` divided by `∏ α i!`) is
bounded by `M ∏ (r i)⁻¹ ^ α i`. The proof applies the one-variable Cauchy
estimate on circles, one coordinate block at a time.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

/-- Jets along concatenated words compose. -/
theorem complexProfileJet_append {m : ℕ} (a b : List (Fin m)) (f : ComplexSpace m → ℂ) :
    complexProfileJet (a ++ b) f = complexProfileJet a (complexProfileJet b f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
      funext X
      show fderiv ℂ (complexProfileJet (a ++ b) f) X (Pi.single i 1) =
        fderiv ℂ (complexProfileJet a (complexProfileJet b f)) X (Pi.single i 1)
      rw [ih]

private theorem polydisc_deriv_affine_comp {n : ℕ} {G : ComplexSpace n → ℂ}
    {x v : ComplexSpace n} {z : ℂ} (hG : DifferentiableAt ℂ G (x + z • v)) :
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = fderiv ℂ G (x + z • v) v := by
  let L : ℂ → ComplexSpace n := fun ζ => x + ζ • v
  have hL : HasDerivAt L v z := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id z).smul_const v).add_const x
  have hG' : HasFDerivAt G (fderiv ℂ G (x + z • v)) (L z) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := z) hG' hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = deriv (G ∘ L) z := rfl
    _ = fderiv ℂ G (x + z • v) v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem polydisc_replicate_line_deriv {n : ℕ}
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin n) (x : ComplexSpace n) {r : ℝ}
    (hline : ∀ z ∈ Metric.ball (0 : ℂ) r, x + z • Pi.single i (1 : ℂ) ∈ U) :
    ∀ k z, z ∈ Metric.ball (0 : ℂ) r →
      iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i (1 : ℂ))) z =
        complexProfileJet (List.replicate k i) f (x + z • Pi.single i (1 : ℂ)) := by
  intro k
  induction k with
  | zero =>
      intro z hz
      simp [complexProfileJet]
  | succ k ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have heq : (iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i 1))) =ᶠ[𝓝 z]
          (fun ζ : ℂ => complexProfileJet (List.replicate k i) f
            (x + ζ • Pi.single i 1)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
        exact ih ζ hζ
      rw [heq.deriv_eq]
      have hy : x + z • Pi.single i (1 : ℂ) ∈ U := hline z hz
      have hG : DifferentiableAt ℂ (complexProfileJet (List.replicate k i) f)
          (x + z • Pi.single i 1) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf (List.replicate k i)
          _ hy).differentiableAt
      simpa only [List.replicate_succ, Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv] using
        (polydisc_deriv_affine_comp
          (G := complexProfileJet (List.replicate k i) f)
          (x := x) (v := Pi.single i 1) (z := z) hG)

/-- Moving one coordinate along a circle stays in the polydisc. -/
private theorem polydisc_line_mem {n : ℕ} {c y : ComplexSpace n} {r : Fin n → ℝ}
    (hy : ∀ j, ‖y j - c j‖ ≤ r j) {i : Fin n} (hyi : y i = c i) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ r i) : ∀ j, ‖(y + ζ • (Pi.single i (1 : ℂ) : ComplexSpace n)) j - c j‖ ≤ r j := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa [Pi.single_apply, hyi] using hζ
  · simpa [Pi.single_apply, hj] using hy j

/-- Blockwise Cauchy estimate: differentiating in the coordinates of a list
without repetition, at a point whose listed coordinates are at the center. -/
theorem norm_complexProfileJet_blocks_le {n : ℕ} {f : ComplexSpace n → ℂ}
    {U : Set (ComplexSpace n)} (hf : AnalyticOnNhd ℂ f U) {c : ComplexSpace n}
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hU : ∀ y : ComplexSpace n, (∀ i, ‖y i - c i‖ ≤ r i) → y ∈ U) {M : ℝ}
    (hM : ∀ y : ComplexSpace n, (∀ i, ‖y i - c i‖ ≤ r i) → ‖f y‖ ≤ M) (α : Fin n → ℕ) :
    ∀ l : List (Fin n), l.Nodup → ∀ y : ComplexSpace n, (∀ i, ‖y i - c i‖ ≤ r i) →
      (∀ i ∈ l, y i = c i) →
      ‖complexProfileJet (l.flatMap fun i => List.replicate (α i) i) f y‖ ≤
        M * (l.map fun i => ((α i).factorial : ℝ) / r i ^ α i).prod := by
  intro l
  induction l with
  | nil =>
      intro _ y hy _
      simpa [complexProfileJet] using hM y hy
  | cons i l ih =>
      intro hnd y hy hyl
      rw [List.nodup_cons] at hnd
      obtain ⟨hil, hnd⟩ := hnd
      have hyi : y i = c i := hyl i List.mem_cons_self
      have hyl' : ∀ j ∈ l, y j = c j := fun j hj => hyl j (List.mem_cons_of_mem i hj)
      rw [List.flatMap_cons, complexProfileJet_append]
      set h := complexProfileJet (l.flatMap fun i => List.replicate (α i) i) f with hh
      have hhan : AnalyticOnNhd ℂ h U :=
        Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf _
      set v : ComplexSpace n := Pi.single i (1 : ℂ) with hv
      set g : ℂ → ℂ := fun ζ => h (y + ζ • v) with hg
      have hmem : ∀ ζ : ℂ, ‖ζ‖ ≤ r i → y + ζ • v ∈ U := fun ζ hζ =>
        hU _ (polydisc_line_mem hy hyi hζ)
      have hline : ∀ z ∈ Metric.ball (0 : ℂ) (r i), y + z • v ∈ U := by
        intro z hz
        apply hmem
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact hz.le
      have hiter := polydisc_replicate_line_deriv hhan i y hline (α i) 0
        (Metric.mem_ball_self (hr i))
      simp only [zero_smul, add_zero] at hiter
      rw [← hiter]
      have hdiff : DifferentiableOn ℂ g (closure (Metric.ball (0 : ℂ) (r i))) := by
        rw [closure_ball _ (hr i).ne']
        intro ζ hζ
        rw [Metric.mem_closedBall, dist_zero_right] at hζ
        have hat : DifferentiableAt ℂ h (y + ζ • v) := (hhan _ (hmem ζ hζ)).differentiableAt
        have hin : DifferentiableAt ℂ (fun ζ : ℂ => y + ζ • v) ζ :=
          (differentiableAt_id.smul_const v).const_add y
        exact (hat.comp ζ hin).differentiableWithinAt
      have hC : ∀ z ∈ Metric.sphere (0 : ℂ) (r i),
          ‖g z‖ ≤ M * (l.map fun i => ((α i).factorial : ℝ) / r i ^ α i).prod := by
        intro z hz
        rw [mem_sphere_zero_iff_norm] at hz
        apply ih hnd
        · exact polydisc_line_mem hy hyi hz.le
        · intro j hj
          have hji : j ≠ i := fun e => hil (e ▸ hj)
          simp [hv, Pi.single_apply, hji, hyl' j hj]
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (α i) (hr i)
        hdiff.diffContOnCl hC
      calc
        ‖iteratedDeriv (α i) g 0‖ ≤ (α i).factorial *
            (M * (l.map fun i => ((α i).factorial : ℝ) / r i ^ α i).prod) / r i ^ α i :=
          hcauchy
        _ = M * ((i :: l).map fun i => ((α i).factorial : ℝ) / r i ^ α i).prod := by
          rw [List.map_cons, List.prod_cons]
          ring

/-- Cauchy estimate for one Taylor coefficient on a polydisc with radii `r`. -/
theorem norm_complexProfileJet_div_factorial_le {n : ℕ} {f : ComplexSpace n → ℂ}
    {U : Set (ComplexSpace n)} (hf : AnalyticOnNhd ℂ f U) {c : ComplexSpace n}
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hU : ∀ y : ComplexSpace n, (∀ i, ‖y i - c i‖ ≤ r i) → y ∈ U) {M : ℝ}
    (hM : ∀ y : ComplexSpace n, (∀ i, ‖y i - c i‖ ≤ r i) → ‖f y‖ ≤ M) (α : Fin n → ℕ) :
    ‖complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (α i) i) f c /
        ∏ i, ((α i).factorial : ℂ)‖ ≤ M * ∏ i, (r i)⁻¹ ^ α i := by
  have hjet := norm_complexProfileJet_blocks_le hf hr hU hM α (List.finRange n)
    (List.nodup_finRange n) c (fun i => by simpa using (hr i).le) (fun _ _ => rfl)
  rw [← Fin.prod_univ_def] at hjet
  have hden : ‖∏ i, ((α i).factorial : ℂ)‖ = ∏ i, ((α i).factorial : ℝ) := by
    rw [norm_prod]
    simp
  have hpos : 0 < ∏ i, ((α i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by positivity
  have hsplit : ∏ i, ((α i).factorial : ℝ) / r i ^ α i =
      (∏ i, ((α i).factorial : ℝ)) * ∏ i, (r i)⁻¹ ^ α i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [inv_pow, div_eq_mul_inv]
  rw [norm_div, hden, div_le_iff₀ hpos]
  calc
    _ ≤ M * ∏ i, ((α i).factorial : ℝ) / r i ^ α i := hjet
    _ = M * (∏ i, (r i)⁻¹ ^ α i) * ∏ i, ((α i).factorial : ℝ) := by
      rw [hsplit]
      ring

end Hilbert16.MixedLayers
