import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealAffine
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
/-! # Finite jets of a retained affine path expression -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

/-- A positive leading exponential transfers the jet bounds of the later
logarithms to their affine expression with a bounded smooth remainder.
Source: `02-flags.tex:366–385,409–424`. -/
theorem eventually_affine_path_jets
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    {N : ℕ} {lead : Fin m} {c : Fin m → ℝ} {β g : ℝ → ℝ}
    (before : ∀ j, j < lead → c j = 0) (positive : 0 < c lead)
    (later : ∀ j, lead ≤ j → ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧
      ∀ᶠ u in atTop, JetsAt N K p (P.referenceLog j) u)
    (smooth : Smooth β) {B : ℝ} (nonnegative : 0 ≤ B)
    (remainder : ∀ᶠ u in atTop, ∀ r ≤ N, |iteratedDeriv r β u| ≤ B)
    (affine : ∀ u, P.start < u → g u = affSum c P.referenceLog β u)
    (ratio : Tendsto (fun u => g u / P.scale lead u) atTop (𝓝 (c lead))) :
    ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧ ∀ᶠ u in atTop, JetsAt N K p g u := by
  classical
  have logarithmSmooth (j : Fin m) : Smooth (P.referenceLog j) := fun r =>
    (P.referenceLog_smooth j).of_le (by exact_mod_cast le_top)
  have chooseBounds (j : Fin m) : ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧
      (lead ≤ j → ∀ᶠ u in atTop, JetsAt N K p (P.referenceLog j) u) := by
    by_cases hj : lead ≤ j
    · obtain ⟨K, p, nonneg, jets⟩ := later j hj
      exact ⟨K, p, nonneg, fun _ => jets⟩
    · exact ⟨0, 0, le_rfl, fun h => (hj h).elim⟩
  choose K p nonneg jets using chooseBounds
  let coefficients (j : Fin m) : ℝ := (N.factorial : ℝ) * 4 ^ N * (1 + K j) ^ N
  let powers (j : Fin m) : ℕ := N * (p j + 1)
  let A := ∑ j, coefficients j
  let power := ∑ j, powers j
  have coefficientNonneg (j : Fin m) : 0 ≤ coefficients j := by
    have := nonneg j
    dsimp [coefficients]
    positivity
  have Anonneg : 0 ≤ A := Finset.sum_nonneg fun j _ => coefficientNonneg j
  have logsPositive (j : Fin m) : ∀ᶠ u in atTop, 1 ≤ P.referenceLog j u :=
    (G.reference_diverges j).eventually (eventually_ge_atTop 1)
  have exponentJets : ∀ᶠ u in atTop, ∀ j, lead ≤ j →
      JetsAt N A power (fun v => Real.exp (P.referenceLog j v)) u := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : lead ≤ j
    · filter_upwards [jets j hj, logsPositive j] with u hu hpos _
      have h := hu.exp hpos (logarithmSmooth j) (nonneg j)
      exact h.mono (Finset.single_le_sum (fun i _ => coefficientNonneg i) (Finset.mem_univ j))
        (Finset.single_le_sum (fun i _ => Nat.zero_le (powers i)) (Finset.mem_univ j))
        (Real.one_le_exp (zero_le_one.trans hpos))
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have logOrder : ∀ᶠ u in atTop, ∀ j, lead ≤ j → P.referenceLog j u ≤ P.referenceLog lead u := by
    refine eventually_all.mpr fun j => ?_
    obtain h | rfl | h := lt_trichotomy j lead
    · exact Eventually.of_forall fun _ hj => (not_le_of_gt h hj).elim
    · exact Eventually.of_forall fun _ _ => le_rfl
    · filter_upwards [(G.gap_diverges lead j h).eventually (eventually_ge_atTop 0)] with u hu _
      exact sub_nonneg.mp hu
  let fraction := min (c lead / 2) 1
  have fractionPositive : 0 < fraction := lt_min (half_pos positive) one_pos
  have fractionLeOne : fraction ≤ 1 := min_le_right _ _
  have fractionLtLead : fraction < c lead := (min_le_left _ _).trans_lt (half_lt_self positive)
  have lower : ∀ᶠ u in atTop, fraction * P.scale lead u ≤ g u := by
    filter_upwards [(tendsto_order.mp ratio).1 fraction fractionLtLead] with u hu
    exact ((lt_div_iff₀ (Real.exp_pos _)).mp hu).le
  have bigScale : ∀ᶠ u in atTop, 1 / fraction ^ 2 ≤ P.scale lead u :=
    (Real.tendsto_exp_atTop.comp (G.reference_diverges lead)).eventually (eventually_ge_atTop _)
  let mass := coeffMass c * A + B
  have massNonneg : 0 ≤ mass := add_nonneg (mul_nonneg (coeffMass_nonneg c) Anonneg) nonnegative
  refine ⟨mass / fraction * 2 ^ power, power, by positivity, ?_⟩
  filter_upwards [exponentJets, logOrder, eventually_all.mpr logsPositive, lower, bigScale, remainder,
    eventually_gt_atTop P.start] with u hExp hOrder hPos hLower hBig hRem hStart
  have scaleOne : 1 ≤ P.scale lead u := Real.one_le_exp (zero_le_one.trans (hPos lead))
  have mulInv : fraction * (1 / fraction ^ 2) = 1 / fraction := by field_simp
  have bigValue : 1 / fraction ≤ g u := by
    rw [← mulInv]
    exact (mul_le_mul_of_nonneg_left hBig fractionPositive.le).trans hLower
  have jetsAffine := affSum_jets logarithmSmooth smooth before Anonneg nonnegative hExp hOrder
    (fun j _ => zero_le_one.trans (hPos j)) (fun r _ hr => hRem r hr)
  have gEq := affine u hStart
  have hLower' : fraction * Real.exp (P.referenceLog lead u) ≤ affSum c P.referenceLog β u :=
    gEq ▸ hLower
  have bigValue' : 1 / fraction ≤ affSum c P.referenceLog β u := gEq ▸ bigValue
  exact JetsAt.congr affine hStart
    (jetsAt_of_le_mul fractionPositive fractionLeOne hLower' scaleOne bigValue' massNonneg jetsAffine)

#print axioms eventually_affine_path_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly
