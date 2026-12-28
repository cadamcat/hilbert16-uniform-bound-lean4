import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalModels.ContactAnalyticFields
import Hilbert16.TerminalModels.ContactBaselineRooms
import Hilbert16.TerminalModels.ContactClockPowers
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.ContactFiniteRooms
/-! # Fixed contact charts admitted by the original larger analytic room -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Metric

theorem contactComplexArgumentMap_baseline {n : ℕ} (r : Fin n → ℝ)
    (x : ComplexSpace n) (s : ℝ) (hs : 0 < 1 + s) :
    contactComplexArgumentMap r
      (Fin.snoc (fun j => x j * ((1 + s) ^ (-r j) : ℝ)) (s : ℂ)) = x := by
  ext j
  simp only [contactComplexArgumentMap, Fin.snoc_castSucc, Fin.snoc_last]
  change (x j * (((1 + s) ^ (-r j) : ℝ) : ℂ)) * contactComplexPower (r j) (s : ℂ) = x j
  rw [contactComplexPower_real _ _ hs, Real.rpow_neg hs.le]
  have hp : (1 + s) ^ r j ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  push_cast
  field_simp [hp]

theorem contactEulerField_baseline_identity {n : ℕ} (q : ℝ) (r : Fin n → ℝ)
    (g : BoundedAnalyticField n) (x : ComplexSpace n) (s : ℝ) (hs : 0 < 1 + s) :
    (contactEulerField q r g).value
        (Fin.snoc (fun j => x j * ((1 + s) ^ (-r j) : ℝ)) (s : ℂ)) =
      contactComplexPower q (s : ℂ) * g.value x := by
  change contactComplexPower q
      ((Fin.snoc (fun j => x j * ((1 + s) ^ (-r j) : ℝ)) (s : ℂ) : ComplexSpace (n + 1)) (Fin.last n)) *
    g.value (contactComplexArgumentMap r _) = _
  rw [Fin.snoc_last, contactComplexArgumentMap_baseline r x s hs]

/-- The ORIGINAL larger analytic room fixes one finite contact chart family
and a common smaller clock width. It admits every actual recentered tuple;
no separate baseline-room premise is supplied. All choices precede actual
argument tuples and every later contact-bin width.
Source: 09-subdivision.tex:115–145,384–401; 10-terminal.tex:64–80. -/
theorem original_contact_uniform_rooms {n : ℕ} (q : ℝ) (r : Fin n → ℝ)
    (g : BoundedAnalyticField n) (center : ComplexSpace n) (radius : ℝ)
    (hradius : 0 < radius) (hlarger : ball center (2 * radius) ⊆ g.domain) :
    ∃ (width room : ℝ) (count : ℕ) (chartCenter : Fin count → ComplexSpace n),
      0 < width ∧ width ≤ 1 / 2 ∧ 0 < room ∧
      (∀ j, chartCenter j ∈ closedBall center (3 * radius / 2) ∧
        ball (Fin.snoc (chartCenter j) (0 : ℂ) : ComplexSpace (n + 1)) (4 * room) ⊆
          (contactEulerField q r g).domain) ∧
      ∀ (x : ComplexSpace n), x ∈ ball center radius → ∀ s : ℝ, |s| < width →
        ∃ j, (Fin.snoc (fun k => x k * ((1 + s) ^ (-r k) : ℝ)) (s : ℂ) : ComplexSpace (n + 1)) ∈
          ball (Fin.snoc (chartCenter j) (0 : ℂ) : ComplexSpace (n + 1)) room := by
  obtain ⟨η, hη, hhalf, hK, hinside, hbase⟩ :=
    contact_baselines_in_original_room r g center radius hradius hlarger
  obtain ⟨room, count, chartCenter, hroom, hcenters, hcover⟩ :=
    finite_contact_euler_rooms q r g (closedBall center (3 * radius / 2)) hK hinside
  refine ⟨min η room, room, count, chartCenter, lt_min hη hroom,
    (min_le_left _ _).trans hhalf, hroom, hcenters, ?_⟩
  intro x hx s hs
  obtain ⟨j, hj⟩ := hcover _ (hbase x hx s (hs.trans_le (min_le_left _ _)))
  refine ⟨j, hj (s : ℂ) ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hs.trans_le (min_le_right _ _)

#print axioms contactComplexArgumentMap_baseline
#print axioms contactEulerField_baseline_identity
#print axioms original_contact_uniform_rooms

end Hilbert16.TerminalModels
