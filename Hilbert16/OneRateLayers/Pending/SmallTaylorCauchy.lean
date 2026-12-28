import Mathlib.Analysis.Complex.Liouville
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Cauchy bounds of small Taylor coefficients on a slot polydisc -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {n : ℕ}

/-! ### Iterated coordinate derivatives along a word -/

/-- Iterated coordinate derivatives along a word; the head of the word is the outermost derivative. -/
private def smallCauchyJet {p : ℕ} : List (Fin p) → (ComplexSpace p → ℂ) → ComplexSpace p → ℂ
  | [], f => f
  | i :: rest, f => fun X => fderiv ℂ (smallCauchyJet rest f) X (Pi.single i 1)

private theorem smallCauchyJet_cons {p : ℕ} (i : Fin p) (rest : List (Fin p))
    (f : ComplexSpace p → ℂ) :
    smallCauchyJet (i :: rest) f = fun X => fderiv ℂ (smallCauchyJet rest f) X (Pi.single i 1) :=
  rfl

private theorem smallCauchyJet_append {p : ℕ} (a b : List (Fin p)) (f : ComplexSpace p → ℂ) :
    smallCauchyJet (a ++ b) f = smallCauchyJet a (smallCauchyJet b f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
      funext X
      show fderiv ℂ (smallCauchyJet (a ++ b) f) X (Pi.single i 1) =
        fderiv ℂ (smallCauchyJet a (smallCauchyJet b f)) X (Pi.single i 1)
      rw [ih]

private theorem smallCauchyJet_analyticOnNhd {p : ℕ} {U : Set (ComplexSpace p)}
    {f : ComplexSpace p → ℂ} (hf : AnalyticOnNhd ℂ f U) (word : List (Fin p)) :
    AnalyticOnNhd ℂ (smallCauchyJet word f) U := by
  induction word with
  | nil => exact hf
  | cons i word ih =>
      intro x hx
      rw [smallCauchyJet_cons]
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).analyticAt _).comp
        (ih.fderiv x hx)

/-! ### One-variable Cauchy estimates along coordinate lines -/

private theorem smallCauchy_deriv_affine_comp {p : ℕ} {G : ComplexSpace p → ℂ}
    {x v : ComplexSpace p} {z : ℂ} (hG : DifferentiableAt ℂ G (x + z • v)) :
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = fderiv ℂ G (x + z • v) v := by
  let L : ℂ → ComplexSpace p := fun ζ => x + ζ • v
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

private theorem smallCauchy_replicate_line_deriv {p : ℕ}
    {f : ComplexSpace p → ℂ} {U : Set (ComplexSpace p)}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin p) (x : ComplexSpace p) {r : ℝ}
    (hline : ∀ z ∈ Metric.ball (0 : ℂ) r, x + z • Pi.single i (1 : ℂ) ∈ U) :
    ∀ k z, z ∈ Metric.ball (0 : ℂ) r →
      iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i (1 : ℂ))) z =
        smallCauchyJet (List.replicate k i) f (x + z • Pi.single i (1 : ℂ)) := by
  intro k
  induction k with
  | zero =>
      intro z hz
      simp [smallCauchyJet]
  | succ k ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have heq : (iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i 1))) =ᶠ[nhds z]
          (fun ζ : ℂ => smallCauchyJet (List.replicate k i) f
            (x + ζ • Pi.single i 1)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
        exact ih ζ hζ
      rw [heq.deriv_eq]
      have hy : x + z • Pi.single i (1 : ℂ) ∈ U := hline z hz
      have hG : DifferentiableAt ℂ (smallCauchyJet (List.replicate k i) f)
          (x + z • Pi.single i 1) :=
        (smallCauchyJet_analyticOnNhd hf (List.replicate k i) _ hy).differentiableAt
      simpa only [List.replicate_succ, smallCauchyJet_cons] using
        (smallCauchy_deriv_affine_comp
          (G := smallCauchyJet (List.replicate k i) f)
          (x := x) (v := Pi.single i 1) (z := z) hG)

/-- Moving one coordinate along a circle stays in the polydisc. -/
private theorem smallCauchy_line_mem {p : ℕ} {c y : ComplexSpace p} {r : Fin p → ℝ}
    (hy : ∀ j, ‖y j - c j‖ ≤ r j) {i : Fin p} (hyi : y i = c i) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ r i) : ∀ j, ‖(y + ζ • (Pi.single i (1 : ℂ) : ComplexSpace p)) j - c j‖ ≤ r j := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa [Pi.single_apply, hyi] using hζ
  · simpa [Pi.single_apply, hj] using hy j

/-- Blockwise Cauchy estimate: differentiating in the coordinates of a list without
repetition, at a point whose listed coordinates are at the centre. -/
private theorem smallCauchy_blocks_le {p : ℕ} {f : ComplexSpace p → ℂ}
    {U : Set (ComplexSpace p)} (hf : AnalyticOnNhd ℂ f U) {c : ComplexSpace p}
    {r : Fin p → ℝ} (hr : ∀ i, 0 < r i)
    (hU : ∀ y : ComplexSpace p, (∀ i, ‖y i - c i‖ ≤ r i) → y ∈ U) {M : ℝ}
    (hM : ∀ y : ComplexSpace p, (∀ i, ‖y i - c i‖ ≤ r i) → ‖f y‖ ≤ M) (α : Fin p → ℕ) :
    ∀ l : List (Fin p), l.Nodup → ∀ y : ComplexSpace p, (∀ i, ‖y i - c i‖ ≤ r i) →
      (∀ i ∈ l, y i = c i) →
      ‖smallCauchyJet (l.flatMap fun i => List.replicate (α i) i) f y‖ ≤
        M * (l.map fun i => ((α i).factorial : ℝ) / r i ^ α i).prod := by
  intro l
  induction l with
  | nil =>
      intro _ y hy _
      simpa [smallCauchyJet] using hM y hy
  | cons i l ih =>
      intro hnd y hy hyl
      rw [List.nodup_cons] at hnd
      obtain ⟨hil, hnd⟩ := hnd
      have hyi : y i = c i := hyl i List.mem_cons_self
      have hyl' : ∀ j ∈ l, y j = c j := fun j hj => hyl j (List.mem_cons_of_mem i hj)
      rw [List.flatMap_cons, smallCauchyJet_append]
      set h := smallCauchyJet (l.flatMap fun i => List.replicate (α i) i) f with hh
      have hhan : AnalyticOnNhd ℂ h U :=
        smallCauchyJet_analyticOnNhd hf _
      set v : ComplexSpace p := Pi.single i (1 : ℂ) with hv
      set g : ℂ → ℂ := fun ζ => h (y + ζ • v) with hg
      have hmem : ∀ ζ : ℂ, ‖ζ‖ ≤ r i → y + ζ • v ∈ U := fun ζ hζ =>
        hU _ (smallCauchy_line_mem hy hyi hζ)
      have hline : ∀ z ∈ Metric.ball (0 : ℂ) (r i), y + z • v ∈ U := by
        intro z hz
        apply hmem
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact hz.le
      have hiter := smallCauchy_replicate_line_deriv hhan i y hline (α i) 0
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
        · exact smallCauchy_line_mem hy hyi hz.le
        · intro j hj
          have hji : j ≠ i := fun e => hil (e ▸ hj)
          simp [hv, hji, hyl' j hj]
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (α i) (hr i)
        hdiff.diffContOnCl hC
      calc
        ‖iteratedDeriv (α i) g 0‖ ≤ (α i).factorial *
            (M * (l.map fun i => ((α i).factorial : ℝ) / r i ^ α i).prod) / r i ^ α i :=
          hcauchy
        _ = M * ((i :: l).map fun i => ((α i).factorial : ℝ) / r i ^ α i).prod := by
          rw [List.map_cons, List.prod_cons]
          ring

/-- Cauchy estimate for one Taylor coefficient of a function analytic and bounded on a polydisc
with radii `r` about `c`. -/
private theorem smallCauchy_coeff_le {p : ℕ} {f : ComplexSpace p → ℂ}
    {U : Set (ComplexSpace p)} (hf : AnalyticOnNhd ℂ f U) {c : ComplexSpace p}
    {r : Fin p → ℝ} (hr : ∀ i, 0 < r i)
    (hU : ∀ y : ComplexSpace p, (∀ i, ‖y i - c i‖ ≤ r i) → y ∈ U) {M : ℝ}
    (hM : ∀ y : ComplexSpace p, (∀ i, ‖y i - c i‖ ≤ r i) → ‖f y‖ ≤ M) (α : Fin p → ℕ) :
    ‖smallCauchyJet ((List.finRange p).flatMap fun i => List.replicate (α i) i) f c /
        ∏ i, ((α i).factorial : ℂ)‖ ≤ M * ∏ i, (r i)⁻¹ ^ α i := by
  have hjet := smallCauchy_blocks_le hf hr hU hM α (List.finRange p)
    (List.nodup_finRange p) c (fun i => by simpa using (hr i).le) (fun _ _ => rfl)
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

/-! ### Small Taylor coefficients as jets of the ordinary slice -/

/-- Coordinate directions of a word, as small-argument directions with zero ordinary part. -/
private def smallCauchySliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem smallCauchySliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    smallCauchySliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [smallCauchySliceDirs]

private theorem smallCauchySliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (smallCauchySliceDirs (n := n) (i :: w)) = smallCauchySliceDirs w := by
  funext r
  change smallCauchySliceDirs (n := n) (i :: w) r.succ = smallCauchySliceDirs w r
  simp [smallCauchySliceDirs]

private theorem smallCauchy_slice_eq_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    smallCauchyJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (smallCauchySliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [smallCauchyJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : smallCauchyJet rest (fun Z => v (Z, c)) =ᶠ[nhds X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (smallCauchySliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    change fderiv ℂ (smallCauchyJet rest (fun Z => v (Z, c))) X (Pi.single i 1) = _
    rw [hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (smallCauchySliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (smallCauchySliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := smallCauchySliceDirs (n := n) (i :: rest))
    rw [smallCauchySliceDirs_cons_zero, smallCauchySliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

/-- The small-argument Taylor coefficient is the jet of the ordinary slice, divided by the
factorials of the multi-index. -/
private theorem smallCauchy_coeff_eq_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      smallCauchyJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := smallCauchy_slice_eq_jet hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold smallCauchySliceDirs at h
  rw [← h]

/-! ### The bound -/

/-- **Cauchy bound of a small Taylor coefficient**: a function analytic and bounded by `M` on the closed polydisc of
radius `ρ` about a point in the small arguments (ordinary part fixed) has Taylor coefficients of order `β` there at most
`M ρ^{-|β|}`. Source: `07-regular.tex:478–509`. -/
theorem smallTaylorCoeff_norm_le_polydisc {p : ℕ} {f : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {c : (Fin p → ℂ) × ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ)
    (hf : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) →
      AnalyticAt ℂ f y ∧ ‖f y‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff f c β‖ ≤ M / ρ ^ (∑ t, β t) := by
  have hc : AnalyticAt ℂ f c := (hf c rfl fun t => by simp [hρ.le]).1
  obtain ⟨ε, hε, han⟩ := Metric.eventually_nhds_iff.mp hc.eventually_analyticAt
  have hroom : AnalyticOnNhd ℂ f (Metric.ball c ε) := fun y hy => han (Metric.mem_ball.mp hy)
  rw [smallCauchy_coeff_eq_jet Metric.isOpen_ball hroom (Metric.mem_ball_self hε) β]
  have hgA : AnalyticOnNhd ℂ (fun X : ComplexSpace p => f (X, c.2))
      {X : ComplexSpace p | ∀ i, ‖X i - c.1 i‖ ≤ ρ} := by
    intro X hX
    have hX' : ∀ i, ‖X i - c.1 i‖ ≤ ρ := hX
    have hφ : AnalyticAt ℂ (fun Z : ComplexSpace p => (Z, c.2)) X :=
      analyticAt_id.prod (analyticAt_const (v := c.2))
    exact AnalyticAt.comp (f := fun Z : ComplexSpace p => (Z, c.2)) (x := X)
      (hf (X, c.2) rfl hX').1 hφ
  have hgM : ∀ X : ComplexSpace p, (∀ i, ‖X i - c.1 i‖ ≤ ρ) → ‖f (X, c.2)‖ ≤ M :=
    fun X hX => (hf (X, c.2) rfl hX).2
  have key := smallCauchy_coeff_le hgA (r := fun _ => ρ) (fun _ => hρ) (fun X hX => hX) hgM β
  refine key.trans (le_of_eq ?_)
  simp only [Finset.prod_pow_eq_pow_sum]
  simp only [inv_pow, div_eq_mul_inv]

end Hilbert16.OneRateLayers
