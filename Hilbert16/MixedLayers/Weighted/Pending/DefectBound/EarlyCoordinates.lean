import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthDefect
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.LocalJetBound
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Early coordinates contribute no path-defect term -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Moving one coordinate inside a ball does not change the value. -/
def IgnoresCoord {d : ℕ} (f : ComplexSpace d → ℂ) (x₀ : ComplexSpace d) (i : Fin d) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ y : ComplexSpace d, ‖y - x₀‖ < ε → ∀ c : ℂ,
    ‖y - x₀‖ + ‖c‖ < ε → f (y + Pi.single i c) = f y

theorem fderiv_of_ignores {d : ℕ} {f : ComplexSpace d → ℂ} {x₀ : ComplexSpace d}
    {i : Fin d} (h : IgnoresCoord f x₀ i) (u : ℂ) :
    fderiv ℝ f x₀ (Pi.single i u) = 0 := by
  classical
  by_cases hd : DifferentiableAt ℝ f x₀
  · obtain ⟨ε, hε, hign⟩ := h
    let ρ : ℝ := ε / (‖u‖ + 1)
    have hρ : 0 < ρ := div_pos hε (by linarith [norm_nonneg u])
    have hden : ‖u‖ + 1 ≠ 0 := by linarith [norm_nonneg u]
    have heq : (fun t : ℝ => f (x₀ + Pi.single i ((t : ℂ) * u))) =ᶠ[nhds (0 : ℝ)] fun _ => f x₀ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with t ht
      have htabs : |t| < ρ := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
      have hsum : ‖(t : ℂ) * u‖ < ε := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlt : |t| * ‖u‖ < ρ * (‖u‖ + 1) := by
          have h1 : |t| * ‖u‖ ≤ |t| * (‖u‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u]) (abs_nonneg t)
          have h2 : |t| * (‖u‖ + 1) < ρ * (‖u‖ + 1) :=
            mul_lt_mul_of_pos_right htabs (by linarith [norm_nonneg u])
          exact h1.trans_lt h2
        have hρε : ρ * (‖u‖ + 1) = ε := by
          dsimp [ρ]
          rw [div_mul_cancel₀ _ hden]
        linarith
      have hx0 : ‖x₀ - x₀‖ = 0 := by simp
      apply hign x₀ (by simpa using hε) ((t : ℂ) * u)
      simp only [hx0, zero_add]
      exact hsum
    have hline : ∀ t : ℝ,
        x₀ + (t : ℝ) • (Pi.single i u : ComplexSpace d) =
          x₀ + Pi.single i ((t : ℂ) * u) := by
      intro t
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
        rw [Complex.real_smul]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
    have hfun : (fun t : ℝ => f (x₀ + (t : ℝ) • (Pi.single i u : ComplexSpace d))) =ᶠ[nhds (0 : ℝ)]
        fun _ => f x₀ := by
      filter_upwards [heq] with t ht
      rw [hline t]
      exact ht
    have h0 : HasDerivAt (fun t : ℝ => t) (1 : ℝ) (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
    have hderiv : HasDerivAt (fun t : ℝ => x₀ + (t : ℝ) • (Pi.single i u : ComplexSpace d))
        (Pi.single i u : ComplexSpace d) 0 := by
      simpa using ((h0.smul_const (Pi.single i u : ComplexSpace d)).const_add x₀)
    have hchain : HasDerivAt (fun t : ℝ => f (x₀ + (t : ℝ) • (Pi.single i u : ComplexSpace d)))
        ((fderiv ℝ f x₀) (Pi.single i u)) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hderiv (by simp)
    have hzero : HasDerivAt (fun t : ℝ => f (x₀ + (t : ℝ) • (Pi.single i u : ComplexSpace d)))
        0 0 :=
      (hasDerivAt_const (0 : ℝ) (f x₀)).congr_of_eventuallyEq hfun
    exact hchain.unique hzero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

theorem ignores_fderiv {d : ℕ} {g : ComplexSpace d → ℂ} {x₀ : ComplexSpace d}
    {i : Fin d} (h : IgnoresCoord g x₀ i) (v : ComplexSpace d) :
    IgnoresCoord (fun y => fderiv ℝ g y v) x₀ i := by
  obtain ⟨ε₀, hε₀, hign⟩ := h
  refine ⟨ε₀ / 2, by linarith, ?_⟩
  intro y hy c hc
  have hδ : 0 < ε₀ / 2 - ‖y - x₀‖ - ‖c‖ := by linarith
  have hev : (fun w => g (w + Pi.single i c)) =ᶠ[nhds y] g := by
    filter_upwards [Metric.ball_mem_nhds y hδ] with w hw
    have hwy : ‖w - y‖ < ε₀ / 2 - ‖y - x₀‖ - ‖c‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have htri : ‖w - x₀‖ ≤ ‖w - y‖ + ‖y - x₀‖ := by
      have : w - x₀ = (w - y) + (y - x₀) := by
        simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      rw [this]
      exact norm_add_le _ _
    have hsum : ‖w - x₀‖ + ‖c‖ < ε₀ := by linarith
    have hwε : ‖w - x₀‖ < ε₀ := by linarith [norm_nonneg c]
    exact hign w hwε c hsum
  have htrans : fderiv ℝ (fun w => g (w + Pi.single i c)) y =
      fderiv ℝ g (y + Pi.single i c) :=
    fderiv_comp_add_right (f := g) (x := y) (Pi.single i c)
  have hL : fderiv ℝ g (y + Pi.single i c) = fderiv ℝ g y := by
    rw [← htrans, hev.fderiv_eq]
  exact congrArg (fun L : ComplexSpace d →L[ℝ] ℂ => L v) hL

theorem ignores_jet {d : ℕ} {f : ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {i : Fin d}
    (h : IgnoresCoord f x₀ i) (word : List (ComplexDerivativeSlot d)) :
    IgnoresCoord (complexIndependentJet word f) x₀ i := by
  induction word with
  | nil => simpa [complexIndependentJet] using h
  | cons slot rest ih =>
    rcases slot with ⟨p, imag⟩
    simpa [complexIndependentJet] using
      ignores_fderiv ih (Pi.single p (if imag then Complex.I else (1 : ℂ)))

theorem early_inputDefect_zero {d : ℕ} {f : ComplexSpace d → ℂ} {x₀ : ComplexSpace d}
    {i : Fin d} (h : IgnoresCoord f x₀ i) :
    inputDefect i f x₀ = 0 := by
  have hI := fderiv_of_ignores h Complex.I
  have h1 := fderiv_of_ignores h (1 : ℂ)
  simp [inputDefect, complexIndependentJet, hI, h1]

theorem independentBefore_ignores {Tag : Type} {n k : ℕ}
    (g : LiftedFunction Tag (n + k)) (node : Fin k → ℕ) (depth : ℕ)
    (hbefore : g.IndependentBefore node depth) (q : Fin k) (hq : node q < depth)
    (r : g.Representative) (x₀ : ComplexSpace (n + k)) (hx : x₀ ∈ g.domain r) :
    IgnoresCoord (g.value r) x₀ (Fin.natAdd n q) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (g.domain_open r) x₀ hx
  refine ⟨ε, hε, ?_⟩
  intro y hy c hc
  have hy_dom : y ∈ g.domain r := hsub (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  let s : ComplexSpace (n + k) := Pi.single (Fin.natAdd n q) c
  have hns : ‖s‖ = ‖c‖ := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg c)]
      intro i
      by_cases hi : i = Fin.natAdd n q
      · subst hi
        simp [s, Pi.single_eq_same]
      · simp [s, Pi.single_eq_of_ne hi, norm_zero]
    · simpa [s, Pi.single_eq_same] using norm_le_pi_norm s (Fin.natAdd n q)
  have hmove : ‖y + s - x₀‖ < ε := by
    have htri : ‖y + s - x₀‖ ≤ ‖y - x₀‖ + ‖s‖ := by
      have : y + s - x₀ = (y - x₀) + s := by abel
      rw [this]
      exact norm_add_le _ _
    linarith
  have hymove : y + s ∈ g.domain r :=
    hsub (by simpa [Metric.mem_ball, dist_eq_norm] using hmove)
  have hord : ∀ t : Fin n, y (Fin.castAdd k t) = (y + s) (Fin.castAdd k t) := by
    intro t
    have hne : (Fin.natAdd n q : Fin (n + k)) ≠ Fin.castAdd k t := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    simp only [s, Pi.add_apply]
    rw [Pi.single_eq_of_ne hne.symm]
    simp
  have hfree : ∀ t : Fin k, depth ≤ node t →
      y (Fin.natAdd n t) = (y + s) (Fin.natAdd n t) := by
    intro t ht
    have htne : t ≠ q := by intro h; subst t; omega
    have hne : Fin.natAdd n q ≠ Fin.natAdd n t := by
      intro h
      exact htne (Fin.natAdd_injective k n h).symm
    simp only [s, Pi.add_apply]
    rw [Pi.single_eq_of_ne hne.symm]
    simp
  exact (hbefore r y (y + s) hy_dom hymove hord hfree).symm

/-- Every independent jet of a lifted function has zero defect in a discarded
free coordinate, on its actual evaluation domain. -/
theorem lifted_early_defect_zero {Tag : Type} {n k : ℕ}
    {g : LiftedFunction Tag (n + k)} {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (V : LiftedEvaluation g D input) (node : Fin k → ℕ) (depth : ℕ)
    (hbefore : g.IndependentBefore node depth) (q : Fin k) (hq : node q < depth)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) (hz : z ∈ D) :
    liftedDefect V w (.independent (Fin.natAdd n q)) z = 0 := by
  obtain ⟨U, r, hU, hzU, htag, hlocal⟩ := V.locally_represented z hz
  have hrep := hlocal z ⟨hzU, hz⟩
  change V.jet ((Fin.natAdd n q, true) :: w) z -
    Complex.I * V.jet ((Fin.natAdd n q, false) :: w) z = 0
  rw [hrep.2, hrep.2]
  exact early_inputDefect_zero
    (ignores_jet (independentBefore_ignores g node depth hbefore q hq r (input z) hrep.1) w)

/-- Only coordinates with nonzero independent defect require a derivative bound
in the path chain rule. -/
theorem path_norm_le_supported {d : ℕ} {f : ComplexSpace d → ℂ}
    {u : ℂ → ComplexSpace d} {z : ℂ} (hf : DifferentiableAt ℝ f (u z))
    (hu : DifferentiableAt ℂ u z) (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hdef : ∀ t : Fin d, ‖inputDefect t f (u z)‖ ≤ K)
    (hderiv : ∀ t : Fin d, inputDefect t f (u z) ≠ 0 → ‖deriv u z t‖ ≤ M) :
    ‖fderiv ℝ (f ∘ u) z Complex.I - Complex.I * fderiv ℝ (f ∘ u) z 1‖ ≤
      (d : ℝ) * K * M := by
  rw [path_defect_eq_sum_conj hf hu]
  have hterm (t : Fin d) : ‖inputDefect t f (u z) * star (deriv u z t)‖ ≤ K * M := by
    by_cases ht : inputDefect t f (u z) = 0
    · simp only [ht, zero_mul, norm_zero]
      exact mul_nonneg hK hM
    · have hstar : ‖star (deriv u z t)‖ = ‖deriv u z t‖ := by
        rw [RCLike.star_def, RCLike.norm_conj]
      rw [norm_mul, hstar]
      exact mul_le_mul (hdef t) (hderiv t ht) (norm_nonneg _) hK
  calc
    _ ≤ ∑ t : Fin d, ‖inputDefect t f (u z) * star (deriv u z t)‖ := norm_sum_le _ _
    _ ≤ ∑ t : Fin d, K * M := Finset.sum_le_sum (fun t _ => hterm t)
    _ = (d : ℝ) * K * M := by simp [Finset.sum_const, mul_assoc]

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
