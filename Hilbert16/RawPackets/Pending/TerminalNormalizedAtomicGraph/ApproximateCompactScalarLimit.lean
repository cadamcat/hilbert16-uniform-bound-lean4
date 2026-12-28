import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompactScalarLimit
import Hilbert16.TerminalModels.BoundedScalarExistence
/-! # Limits of approximate scalar trajectories with a retained state margin -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.TerminalModels
open scoped Topology NNReal

/-- Uniformly vanishing errors preserve the limiting scalar trajectory.
The original smaller state bound removes the clamp on the limiting solution.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem scalar_compact_approximate_trajectory_limit
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P × ℝ × ℝ → ℝ) (B : Set P) (L : ℝ≥0) (M r R : ℝ)
    (hr : 0 ≤ r) (hrR : r < R) (hM : 0 ≤ M)
    (lip : LipschitzOnWith L f (B ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R))
    (bound : ∀ w ∈ B ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R, |f w| ≤ M)
    (p : ℕ → P) (p₀ : P) (hp : ∀ n, p n ∈ B) (hp₀ : p₀ ∈ B)
    (p_limit : Tendsto p atTop (𝓝 p₀))
    (z : ℕ → ℝ → ℝ) (v : ℝ)
    (initial_limit : Tendsto (fun n => z n 0) atTop (𝓝 v))
    (dz : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (ε_limit : Tendsto ε atTop (𝓝 0))
    (derivative : ∀ n t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (z n) (dz n t) t)
    (approximate : ∀ n t, t ∈ Icc (0 : ℝ) 1 → |dz n t - f (p n, t, z n t)| ≤ ε n)
    (state : ∀ n t, t ∈ Icc (0 : ℝ) 1 → |z n t| ≤ r) :
    ∃ z₀ : ℝ → ℝ, z₀ 0 = v ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z₀ (f (p₀, t, z₀ t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |z₀ t| ≤ r) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => z n t) atTop (𝓝 (z₀ t)) := by
  have hR : 0 < R := hr.trans_lt hrR
  let ct := scalarClamp (0 : ℝ) 1 zero_le_one
  let cz := scalarClamp (-R) R (by linarith : -R ≤ R)
  let g : P → ℝ → ℝ → ℝ := fun q t x => f (q, ct t, cz x)
  have hct : LipschitzWith 1 ct := scalarClamp_lipschitz _ _ _
  have hcz : LipschitzWith 1 cz := scalarClamp_lipschitz _ _ _
  have hbox (q : P) (hq : q ∈ B) (t x : ℝ) :
      (q, ct t, cz x) ∈ B ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R :=
    ⟨hq, scalarClamp_mem 0 1 zero_le_one t, scalarClamp_mem (-R) R (by linarith) x⟩
  have glip (q : P) (hq : q ∈ B) (t : ℝ) : LipschitzWith L (g q t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (g q t x) (g q t y) ≤ L * dist (q, ct t, cz x) (q, ct t, cz y) :=
        lip.dist_le_mul _ (hbox q hq t x) _ (hbox q hq t y)
      _ = L * dist (cz x) (cz y) := by simp [Prod.dist_eq]
      _ ≤ L * dist x y := mul_le_mul_of_nonneg_left
        (by simpa using hcz.dist_le_mul x y) L.coe_nonneg
  have gcont (x : ℝ) : Continuous (fun t => g p₀ t x) :=
    lip.continuousOn.comp_continuous
      (continuous_const.prodMk (hct.continuous.prodMk continuous_const))
      (fun t => hbox p₀ hp₀ t x)
  obtain ⟨z₀, hz₀, hd₀⟩ := exists_scalar_solution_on_unit_interval (g p₀)
    ⟨M, hM⟩ L (fun t _ => glip p₀ hp₀ t) (fun x => (gcont x).continuousOn)
    (fun t _ x => bound _ (hbox p₀ hp₀ t x)) v
  have exact_old (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g (p n) t (z n t) = f (p n, t, z n t) := by
    have hx : z n t ∈ Icc (-R) R := by
      have hs := abs_le.mp (state n t ht)
      constructor <;> linarith
    simp only [g, ct, cz, scalarClamp_eq_self 0 1 zero_le_one ht, scalarClamp_eq_self (-R) R (by linarith) hx]
  have error (n : ℕ) (t x : ℝ) :
      dist (g (p n) t x) (g p₀ t x) ≤ L * dist (p n) p₀ := by
    simpa [g, Prod.dist_eq] using
      lip.dist_le_mul _ (hbox (p n) (hp n) t x) _ (hbox p₀ hp₀ t x)
  have pointwise (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => z n t) atTop (𝓝 (z₀ t)) := by
    have estimate (n : ℕ) : dist (z n t) (z₀ t) ≤
        gronwallBound (dist (z n 0) v) L (ε n + L * dist (p n) p₀ + 0) (t - 0) := by
      apply dist_le_of_approx_trajectories_ODE (v := g p₀)
        (fun s => glip p₀ hp₀ s)
        (HasDerivAt.continuousOn (derivative n))
        (fun s hs => (derivative n s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
        (fun s hs => ?_)
        (HasDerivAt.continuousOn hd₀)
        (fun s hs => (hd₀ s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
        (fun s _ => by simp) (by rw [hz₀]) t ht
      have ho := exact_old n s (Ico_subset_Icc_self hs)
      have htri := dist_triangle (dz n s) (g (p n) s (z n s)) (g p₀ s (z n s))
      have ha : dist (dz n s) (g (p n) s (z n s)) ≤ ε n := by
        rw [ho, Real.dist_eq]
        exact approximate n s (Ico_subset_Icc_self hs)
      have hp' := error n s (z n s)
      simpa only [add_zero] using htri.trans (add_le_add ha hp')
    have hi : Tendsto (fun n => dist (z n 0) v) atTop (𝓝 (0 : ℝ)) := by
      simpa using initial_limit.dist (tendsto_const_nhds (x := v))
    have he : Tendsto (fun n => ε n + (L : ℝ) * dist (p n) p₀ + 0) atTop (𝓝 (0 : ℝ)) := by
      simpa using (ε_limit.add ((tendsto_const_nhds (x := (L : ℝ))).mul
        (p_limit.dist (tendsto_const_nhds (x := p₀))))).add (tendsto_const_nhds (x := (0 : ℝ)))
    have hbound : Tendsto (fun n =>
        gronwallBound (dist (z n 0) v) L (ε n + L * dist (p n) p₀ + 0) (t - 0)) atTop (𝓝 0) := by
      unfold gronwallBound
      split_ifs
      · simpa using hi.add (he.mul_const (t - 0))
      · simpa using (hi.mul_const (Real.exp (L * (t - 0)))).add
          ((he.div_const (L : ℝ)).mul_const (Real.exp (L * (t - 0)) - 1))
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) estimate hbound)
  have state₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |z₀ t| ≤ r :=
    le_of_tendsto ((pointwise t ht).abs) (Eventually.of_forall fun n => state n t ht)
  refine ⟨z₀, hz₀, ?_, state₀, pointwise⟩
  intro t ht
  have hx : z₀ t ∈ Icc (-R) R := by
    have hs := abs_le.mp (state₀ t ht)
    constructor <;> linarith
  simpa only [g, ct, cz, scalarClamp_eq_self 0 1 zero_le_one ht, scalarClamp_eq_self (-R) R (by linarith) hx] using hd₀ t ht

end Hilbert16.RawPackets
