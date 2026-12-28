import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
noncomputable section
-- Contains passages from `Mathlib/Topology/MetricSpace/CauSeqFilter.lean` (Mathlib, Apache-2.0), changed.
namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

private noncomputable def expCoeff (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹

private noncomputable def expCoeffSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ expCoeff

private theorem expCoeffSeries_radius : expCoeffSeries.radius = ⊤ := by
  have hf {n : ℕ} : (n.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ expCoeff
  · filter_upwards [] with n
    exact inv_ne_zero hf
  · simp_rw [expCoeff, ← norm_div, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
      mul_div_right_comm, inv_div_inv, norm_mul, div_self hf, norm_one, one_mul]
    apply norm_zero (E := ℂ) ▸ Filter.Tendsto.norm
    apply (Filter.tendsto_add_atTop_iff_nat (f := fun n => (n : ℂ)⁻¹) 1).mpr
    exact tendsto_inv_atTop_nhds_zero_nat

private theorem cauSeq_tendsto_limit_custom
    {β : Type*} [NormedRing β] [IsAbsoluteValue (norm : β → ℝ)]
    [CauSeq.IsComplete β norm] (f : CauSeq β norm) : Tendsto f atTop (𝓝 f.lim) :=
  tendsto_nhds.mpr
    (by
      intro s os lfs
      suffices ∃ a : ℕ, ∀ b : ℕ, b ≥ a → f b ∈ s by simpa using this
      rcases Metric.isOpen_iff.1 os _ lfs with ⟨ε, ⟨hε, hεs⟩⟩
      obtain ⟨N, hN⟩ := Setoid.symm (CauSeq.equiv_lim f) _ hε
      exists N
      intro b hb
      apply hεs
      dsimp [Metric.ball]
      rw [dist_comm, dist_eq_norm]
      solve_by_elim)

private theorem expTerm_norm_summable (z : ℂ) :
    Summable (fun n : ℕ => ‖expCoeff n • z ^ n‖) := by
  let g : ℕ → ℝ := fun n => ‖expCoeff n • z ^ n‖
  have hg : IsCauSeq abs (fun n : ℕ => ∑ m ∈ Finset.range n, g m) := by
    simpa [g, expCoeff, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      Complex.isCauSeq_norm_exp z
  obtain ⟨C, hC⟩ := hg.bounded
  refine summable_of_sum_range_le (c := C) (f := g) ?_ ?_
  · intro n
    exact norm_nonneg _
  · intro n
    have hnonneg : 0 ≤ ∑ m ∈ Finset.range n, g m :=
      Finset.sum_nonneg fun m _ => norm_nonneg _
    have h := hC n
    rw [abs_of_nonneg hnonneg] at h
    exact h.le

private theorem expCoeff_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => expCoeff n • z ^ n) (Complex.exp z) := by
  apply (hasSum_iff_tendsto_nat_of_summable_norm (expTerm_norm_summable z)).2
  have h := cauSeq_tendsto_limit_custom (Complex.exp' z)
  simpa [Complex.exp, Complex.exp', expCoeff, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

private theorem expCoeffSeries_hasFPowerSeriesAt :
    HasFPowerSeriesAt Complex.exp expCoeffSeries 0 := by
  have hrad := expCoeffSeries_radius
  have hsumP (z : ℂ) :
      HasSum (fun n : ℕ => expCoeffSeries n (fun _ => z)) (expCoeffSeries.sum z) :=
    FormalMultilinearSeries.hasSum expCoeffSeries (by
      rw [hrad]
      exact edist_lt_top _ _)
  have hfun : expCoeffSeries.sum = Complex.exp := by
    funext z
    have hsumE : HasSum (fun n : ℕ => expCoeff n • z ^ n) (Complex.exp z) :=
      expCoeff_hasSum z
    have hterms : (fun n : ℕ => expCoeffSeries n (fun _ => z)) =
        (fun n => expCoeff n • z ^ n) := by
      funext n
      exact FormalMultilinearSeries.ofScalars_apply_eq expCoeff z n
    have hp := hsumP z
    rw [hterms] at hp
    exact hp.unique hsumE
  have hball : HasFPowerSeriesOnBall Complex.exp expCoeffSeries 0 expCoeffSeries.radius := by
    simpa [hfun] using expCoeffSeries.hasFPowerSeriesOnBall (by
      rw [hrad]
      exact WithTop.top_pos)
  exact hball.hasFPowerSeriesAt

private theorem complexExp_analyticAt_zero : AnalyticAt ℂ Complex.exp 0 :=
  expCoeffSeries_hasFPowerSeriesAt.analyticAt

private theorem complexExp_analyticAt (z : ℂ) : AnalyticAt ℂ Complex.exp z := by
  have hshift : AnalyticAt ℂ (fun w : ℂ => w - z) z := by fun_prop
  have h0at : AnalyticAt ℂ Complex.exp ((fun w : ℂ => w - z) z) := by
    simpa only [sub_self] using complexExp_analyticAt_zero
  have hcomp : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w - z)) z :=
    AnalyticAt.comp (g := Complex.exp) (f := fun w : ℂ => w - z) (x := z) h0at hshift
  have hmul : AnalyticAt ℂ (fun w : ℂ => Complex.exp z * Complex.exp (w - z)) z :=
    analyticAt_const.mul hcomp
  have hEq : (fun w : ℂ => Complex.exp z * Complex.exp (w - z)) = Complex.exp := by
    funext w
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← hEq]
  exact hmul

/- Proof sketch. The Taylor partial sums of `Complex.exp` give a power series of infinite radius,
and `exp_add` transports analyticity at zero to every center. Then `analyticAt_pi_iff` reduces the
claim to the coordinate functions, built from constants, products, and polynomial composition. -/
/-- The exponential interpolant is entire. -/
theorem expInterpolant_analyticAt {n : ℕ} (b x : Space n) (δ a : ℝ) (z : ℂ) :
    AnalyticAt ℂ (expInterpolant b x δ a) z := by
  apply analyticAt_pi_iff.mpr
  intro j
  dsimp [expInterpolant]
  have harg : AnalyticAt ℂ (fun w : ℂ => -((δ : ℂ) * (w - a)) ^ 2) z := by fun_prop
  exact analyticAt_const.add
    (analyticAt_const.mul ((complexExp_analyticAt _).comp harg))

end Hilbert16.OneRateLayers.PathSupply
