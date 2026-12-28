import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.AffineSum
/-! # Uniform exponential bounds on a leading link -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Far enough along the reference and gap scales, each dependent logarithm
is bounded by positive constant multiples of its leading child scale. The
multipliers and floor are common to all links and paths of the signature.
Source `02-flags.tex:366–385,409–424`. -/
theorem initialPath_leading_link_later_bounds_exists {m k : ℕ} (F : FlagSignature m k)
    (M : ℝ) (backgroundCap : 0 ≤ M) :
    ∃ a b floor : ℝ, 0 < a ∧ 0 ≤ b ∧
      ∀ (P : FreePath F) (u : ℝ), P.start < u →
      ∀ i j, LeadingChild F i j → floor ≤ P.referenceLog j u →
        (∀ l, j < l → floor ≤ P.referenceLog j u - P.referenceLog l u) →
        |P.referenceBackground u i| ≤ M →
        a * P.scale j u ≤ P.referenceLog i u ∧ P.referenceLog i u ≤ b * P.scale j u := by
  classical
  have minPositive : ∃ ε : ℝ, 0 < ε ∧ ∀ i j, 0 < F.coefficient i j → ε ≤ F.coefficient i j := by
    by_cases nonempty : ∃ q : Fin m × Fin m, 0 < F.coefficient q.1 q.2
    · obtain ⟨q₀, positive₀⟩ := nonempty
      let S : Finset (Fin m × Fin m) := Finset.univ.filter (fun q => 0 < F.coefficient q.1 q.2)
      have member : S.Nonempty := ⟨q₀, by simp [S, positive₀]⟩
      obtain ⟨q, hq, bounds⟩ := Finset.exists_min_image S (fun q => F.coefficient q.1 q.2) member
      refine ⟨F.coefficient q.1 q.2, (Finset.mem_filter.mp hq).2, ?_⟩
      intro i j positive
      exact bounds (i, j) (by simp [S, positive])
    · exact ⟨1, one_pos, fun i j h => (nonempty ⟨(i, j), h⟩).elim⟩
  obtain ⟨ε, εPositive, leadFloor⟩ := minPositive
  let K := ∑ i, coeffMass (F.coefficient i)
  have KNonnegative : 0 ≤ K := Finset.sum_nonneg fun i _ => coeffMass_nonneg (F.coefficient i)
  have rowBound (i : Fin m) : coeffMass (F.coefficient i) ≤ K :=
    Finset.single_le_sum (fun l _ => coeffMass_nonneg (F.coefficient l)) (Finset.mem_univ i)
  let δ := ε / (8 * (K + 1))
  have δPositive : 0 < δ := by dsimp [δ]; positivity
  let referenceFloor := Real.log (8 * (M + 1) / ε)
  let gapFloor := -(Real.log δ)
  refine ⟨ε / 2, 2 * K, max referenceFloor gapFloor, by positivity, by positivity, ?_⟩
  intro P u late i j lead referenceAt gaps background
  let f : Fin m → ℝ → ℝ := fun l _ => P.referenceLog l u
  let β : ℝ → ℝ := fun _ => P.referenceBackground u i
  have εLe := leadFloor i j lead.2.2.1
  have ratio : δ ≤ affRatio (F.coefficient i) j := by
    unfold δ affRatio
    have row := rowBound i
    have rowNonnegative := coeffMass_nonneg (F.coefficient i)
    exact (div_le_div_of_nonneg_right εLe (by positivity)).trans
      (div_le_div_of_nonneg_left lead.2.2.1.le (by positivity) (by linarith))
  have reference : 8 * (M + 1) / ε ≤ P.scale j u := by
    have h := Real.exp_le_exp.mpr ((le_max_left referenceFloor gapFloor).trans referenceAt)
    rwa [show Real.exp referenceFloor = 8 * (M + 1) / ε from Real.exp_log (by positivity)] at h
  have paid : M ≤ F.coefficient i j / 8 * P.scale j u := by
    have h := mul_le_mul_of_nonneg_left reference (show 0 ≤ ε / 8 by positivity)
    rw [show ε / 8 * (8 * (M + 1) / ε) = M + 1 by field_simp [εPositive.ne']] at h
    exact (show M ≤ M + 1 by linarith).trans (h.trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right εLe (by norm_num)) (Real.exp_pos _).le))
  have controls : AffineHyp (F.coefficient i) f β j u := by
    refine ⟨lead.2.2.2, lead.2.2.1, ?_, ?_, ?_, background.trans paid, ?_⟩
    · intro l hl
      have threshold := (le_max_right referenceFloor gapFloor).trans (gaps l hl)
      have h := Real.exp_le_exp.mpr (show P.referenceLog l u - P.referenceLog j u ≤
        Real.log δ by dsimp [gapFloor] at threshold; linarith)
      rw [Real.exp_sub, Real.exp_log δPositive] at h
      exact ((div_le_iff₀ (Real.exp_pos _)).mp h).trans (mul_le_mul_of_nonneg_right ratio (Real.exp_pos _).le)
    · intro l _; simp [f]
    · intro l _; simp [f]
    · simp [f, β]
  have bounds := affSum_bounds controls
  have value : affSum (F.coefficient i) f β u = P.referenceLog i u :=
    (P.dependent_agreement i u late lead.1).symm
  rw [value] at bounds
  constructor
  · refine le_trans ?_ bounds.1
    have positive := Real.exp_pos (P.referenceLog j u)
    change ε / 2 * P.scale j u ≤ 3 / 4 * F.coefficient i j * P.scale j u
    exact mul_le_mul_of_nonneg_right (by linarith) positive.le
  · exact bounds.2.trans (mul_le_mul_of_nonneg_right (by linarith [rowBound i]) (Real.exp_pos _).le)

/-- A common pair of exponential factors bounds the links of a leading chain
when all the logarithms and gaps are above a common floor.
Source: `02-flags.tex:366–385,409–424`. -/
theorem initialPath_leading_link_bounds_exists {m k : ℕ} (F : FlagSignature m k)
    (M : ℝ) (backgroundCap : 0 ≤ M) :
    ∃ a b floor : ℝ, 0 < a ∧ 0 ≤ b ∧
      ∀ (P : FreePath F) (u : ℝ), P.start < u →
      (∀ j, floor ≤ P.referenceLog j u) →
      (∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u) →
      (∀ i, |P.referenceBackground u i| ≤ M) →
      ∀ i j, LeadingChild F i j →
        a * P.scale j u ≤ P.referenceLog i u ∧ P.referenceLog i u ≤ b * P.scale j u := by
  obtain ⟨a, b, floor, positive, nonnegative, links⟩ :=
    initialPath_leading_link_later_bounds_exists F M backgroundCap
  exact ⟨a, b, floor, positive, nonnegative, fun P u late references gaps background i j lead =>
    links P u late i j lead (references j) (gaps j) (background i)⟩

#print axioms initialPath_leading_link_later_bounds_exists
#print axioms initialPath_leading_link_bounds_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
