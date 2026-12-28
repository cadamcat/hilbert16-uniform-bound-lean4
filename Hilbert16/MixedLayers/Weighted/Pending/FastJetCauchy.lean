import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private def fixedDirectionJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] : List E → (E → ℂ) → E → ℂ
  | [], f => f
  | v :: rest, f => fun x => fderiv ℂ (fixedDirectionJet rest f) x v

private def directionWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    List E → ℝ
  | [] => 1
  | v :: rest => (‖v‖ + 1) * directionWeight rest

private theorem directionWeight_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (directions : List E) : 0 < directionWeight directions := by
  induction directions with
  | nil => simp [directionWeight]
  | cons v rest ih =>
      rw [directionWeight]
      exact mul_pos (by positivity) ih

private theorem deriv_affine_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {G : E → ℂ} {y v : E}
    (hG : DifferentiableAt ℂ G y) :
    deriv (fun t : ℂ => G (y + t • v)) 0 = fderiv ℂ G y v := by
  let L : ℂ → E := fun t => y + t • v
  have hL : HasDerivAt L v 0 := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const y
  have hG' : HasFDerivAt G (fderiv ℂ G y) (L 0) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hG' hL.hasFDerivAt
  calc
    deriv (fun t : ℂ => G (y + t • v)) 0 = deriv (G ∘ L) 0 := rfl
    _ = fderiv ℂ G y v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem fixedDirectionJet_analytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) (directions : List E) :
    AnalyticOnNhd ℂ (fixedDirectionJet directions f) U := by
  induction directions with
  | nil => exact hf
  | cons v rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (fixedDirectionJet rest f)) U :=
        ih.fderiv
      have happ : AnalyticOnNhd ℂ
          (fun x => fderiv ℂ (fixedDirectionJet rest f) x v) U :=
        (ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd hderiv
      simpa only [fixedDirectionJet] using happ

private theorem fixedDirectionJet_eq_mixedOutputJet (C : MixedCertificate K S)
    (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) (word : List (Fin a)) :
    fixedDirectionJet
      (word.map fun j => mixedDirection (C.layout (Pi.single j 1))) f =
        mixedOutputJet C f word := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      funext p
      change fderiv ℂ
          (fixedDirectionJet
            (rest.map fun j => mixedDirection (C.layout (Pi.single j 1))) f) p
          (mixedDirection (C.layout (Pi.single j 1))) =
        fderiv ℂ (mixedOutputJet C f rest) p
          (mixedDirection (C.layout (Pi.single j 1)))
      rw [ih]

private theorem fixedDirectionJet_bound_of_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : E → ℂ} {ρ M δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hana : AnalyticOnNhd ℂ f (Metric.ball (0 : E) ρ))
    (hbnd : ∀ y ∈ Metric.ball (0 : E) ρ, ‖f y‖ ≤ M) (N : ℕ)
    (directions : List E) (hlen : directions.length ≤ N) {y : E}
    (hy : y ∈ Metric.ball (0 : E) (ρ - directions.length * δ)) :
    ‖fixedDirectionJet directions f y‖ ≤
      M * δ⁻¹ ^ directions.length * directionWeight directions := by
  induction directions generalizing y with
  | nil =>
      have hyρ : y ∈ Metric.ball (0 : E) ρ := by simpa using hy
      simpa [fixedDirectionJet, directionWeight] using hbnd y hyρ
  | cons v rest ih =>
      have hlen' : rest.length + 1 ≤ N := by simpa using hlen
      have hrest : rest.length ≤ N := by omega
      have hpoint : dist y 0 < ρ - ((rest.length : ℝ) + 1) * δ := by
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using
          (Metric.mem_ball.mp hy)
      let ε : ℝ := δ / (‖v‖ + 1)
      have hden : 0 < ‖v‖ + 1 := by positivity
      have hε : 0 < ε := div_pos hδ hden
      have hdisp : ε * ‖v‖ ≤ δ := by
        have hmul : δ * ‖v‖ ≤ δ * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) hδ.le
        calc
          ε * ‖v‖ = (δ * ‖v‖) / (‖v‖ + 1) := by dsimp [ε]; ring
          _ ≤ δ := (div_le_iff₀ hden).2 (by simpa using hmul)
      have hmove (t : ℂ) (ht : ‖t‖ ≤ ε) :
          dist (y + t • v) 0 < ρ - (rest.length : ℝ) * δ := by
        have htri : dist (y + t • v) 0 ≤ dist y 0 + ‖t‖ * ‖v‖ := by
          calc
            dist (y + t • v) 0 = ‖(y + t • v) - 0‖ := dist_eq_norm _ _
            _ = ‖y + t • v‖ := by simp
            _ ≤ ‖y‖ + ‖t • v‖ := norm_add_le _ _
            _ = dist y 0 + ‖t‖ * ‖v‖ := by simp [dist_eq_norm, norm_smul]
        have hsmall : dist y 0 + ‖t‖ * ‖v‖ ≤ dist y 0 + δ := by
          have h1 : ‖t‖ * ‖v‖ ≤ ε * ‖v‖ :=
            mul_le_mul_of_nonneg_right ht (norm_nonneg v)
          nlinarith [h1, hdisp]
        have hstrict : dist y 0 + δ < ρ - (rest.length : ℝ) * δ := by
          linarith [hpoint]
        exact (htri.trans hsmall).trans_lt hstrict
      have hyρ : y ∈ Metric.ball (0 : E) ρ := by
        apply Metric.mem_ball.mpr
        have hnonneg : 0 ≤ ((rest.length : ℝ) + 1) * δ :=
          mul_nonneg (by positivity) hδ.le
        have hle : ρ - ((rest.length : ℝ) + 1) * δ ≤ ρ := by linarith
        exact lt_of_lt_of_le hpoint hle
      have hjetana : AnalyticOnNhd ℂ (fixedDirectionJet rest f)
          (Metric.ball (0 : E) ρ) :=
        fixedDirectionJet_analytic Metric.isOpen_ball hana rest
      have hdiffAt : DifferentiableAt ℂ (fixedDirectionJet rest f) y :=
        (hjetana.differentiableOn).differentiableAt
          (Metric.isOpen_ball.mem_nhds hyρ)
      let G : E → ℂ := fixedDirectionJet rest f
      let L : ℂ → E := fun t => y + t • v
      let g : ℂ → ℂ := fun t => G (L t)
      have hSana : AnalyticOnNhd ℂ g (L ⁻¹' Metric.ball (0 : E)
          (ρ - (rest.length : ℝ) * δ)) := by
        intro t ht
        have hline : AnalyticAt ℂ L t :=
          analyticAt_const.add (analyticAt_id.smul analyticAt_const)
        change L t ∈ Metric.ball (0 : E) (ρ - (rest.length : ℝ) * δ) at ht
        have hrad : ρ - (rest.length : ℝ) * δ ≤ ρ := by
          exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hδ.le)
        have htρ : L t ∈ Metric.ball (0 : E) ρ :=
          Metric.mem_ball.mpr ((Metric.mem_ball.mp ht).trans_le hrad)
        have hcomp := AnalyticAt.comp (g := G) (f := L) (x := t)
          (hjetana (L t) htρ) hline
        simpa only [Function.comp_def, g] using hcomp
      have hsub : Metric.closedBall (0 : ℂ) ε ⊆
          L ⁻¹' Metric.ball (0 : E) (ρ - (rest.length : ℝ) * δ) := by
        intro t ht
        have ht_norm : ‖t‖ ≤ ε := by
          have hmem := Metric.mem_closedBall.mp ht
          simpa [dist_eq_norm] using hmem
        exact Metric.mem_ball.mpr (hmove t ht_norm)
      have hdiffCl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) ε) :=
        (hSana.differentiableOn).diffContOnCl_ball hsub
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ε,
          ‖g z‖ ≤ M * δ⁻¹ ^ rest.length * directionWeight rest := by
        intro z hz
        have hznorm : ‖z‖ = ε := by
          have hmem := Metric.mem_sphere.mp hz
          simpa [dist_eq_norm] using hmem
        have hzle : ‖z‖ ≤ ε := hznorm.le
        have hbound := ih hrest (y := L z) (Metric.mem_ball.mpr (hmove z hzle))
        simpa [g, G, L] using hbound
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        hε hdiffCl hsphere
      have hderivId : deriv g 0 = fderiv ℂ G y v := by
        simpa [g, G, L] using deriv_affine_comp (G := G) (y := y) (v := v) hdiffAt
      have hrecip : ε⁻¹ = δ⁻¹ * (‖v‖ + 1) := by
        dsimp [ε]
        field_simp [hδ.ne', hden.ne']
      have hpow : (M * δ⁻¹ ^ rest.length * directionWeight rest) / ε =
          M * δ⁻¹ ^ (rest.length + 1) * ((‖v‖ + 1) * directionWeight rest) := by
        rw [div_eq_mul_inv, hrecip, pow_succ]
        ring
      calc
        ‖fixedDirectionJet (v :: rest) f y‖ = ‖deriv g 0‖ := by
          rw [fixedDirectionJet, hderivId]
        _ ≤ (M * δ⁻¹ ^ rest.length * directionWeight rest) / ε := hcauchy
        _ = M * δ⁻¹ ^ (rest.length + 1) * ((‖v‖ + 1) * directionWeight rest) := hpow
        _ = M * δ⁻¹ ^ (v :: rest).length * directionWeight (v :: rest) := by
          simp [directionWeight, List.length_cons]

/-- Cauchy estimate for jets along a word: a jet at zero of a function holomorphic and bounded by `M` on the ball of
radius `ρ` is at most a constant of the word times `M / ρ ^ (length)`. Source: `08-mixed.tex:1130–1135`. -/
theorem norm_mixedOutputJet_le (C : MixedCertificate K S) (word : List (Fin a)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) (ρ M : ℝ), 0 < ρ →
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ) → (∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ, ‖f v‖ ≤ M) →
        ‖mixedOutputJet C f word 0‖ ≤ K₀ * M / ρ ^ word.length := by
  let directions : List ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    word.map fun j => mixedDirection (C.layout (Pi.single j 1))
  let N : ℕ := word.length
  let K₀ : ℝ := (((N : ℝ) + 1) ^ N) * directionWeight directions
  have hK₀ : 0 ≤ K₀ := by
    dsimp [K₀]
    exact mul_nonneg (pow_nonneg (by positivity) _) (directionWeight_pos directions).le
  refine ⟨K₀, hK₀, ?_⟩
  intro f ρ M hρ hana hbnd
  let δ : ℝ := ρ / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hρ (by positivity)
  have hcenter : (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ∈
      Metric.ball 0 (ρ - (directions.length : ℝ) * δ) := by
    apply Metric.mem_ball.mpr
    rw [dist_self]
    have hfrac : (N : ℝ) / ((N : ℝ) + 1) < 1 := by
      apply (div_lt_iff₀ (by positivity)).2
      linarith
    have hrad : (directions.length : ℝ) * δ < ρ := by
      have hlen : directions.length = N := by simp [N, directions]
      rw [hlen]
      calc
        (N : ℝ) * δ = ρ * ((N : ℝ) / ((N : ℝ) + 1)) := by
          dsimp [δ]
          ring
        _ < ρ * 1 := mul_lt_mul_of_pos_left hfrac hρ
        _ = ρ := by ring
    linarith
  have hgeneric := fixedDirectionJet_bound_of_ball hρ hδ hana hbnd N directions
    (by simp [N, directions]) hcenter
  have hjet : fixedDirectionJet directions f = mixedOutputJet C f word := by
    simpa [directions] using fixedDirectionJet_eq_mixedOutputJet C f word
  have hδinv : δ⁻¹ = ((N : ℝ) + 1) / ρ := by
    dsimp [δ]
    field_simp [hρ.ne', show (0 : ℝ) < (N : ℝ) + 1 by positivity]
  have hformula : M * δ⁻¹ ^ directions.length * directionWeight directions =
      K₀ * M / ρ ^ word.length := by
    rw [hδinv]
    dsimp [K₀]
    have hlen : directions.length = word.length := by simp [directions]
    rw [hlen, div_pow]
    field_simp [hρ.ne']
    ring
  simpa [hjet] using hgeneric.trans_eq hformula

end Hilbert16.MixedLayers
