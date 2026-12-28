import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RegularSubdivision.BoxRegularity
/-! # Finite rate margins and assembly of resonance subdivisions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint

theorem finite_positive_floor_reg {I : Type*} [Fintype I] (v : I → ℝ)
    (hv : ∀ i, 0 < v i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ v i := by
  classical
  suffices ∀ S : Finset I, ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ S, δ ≤ v i by
    obtain ⟨δ, hδ, hb⟩ := this Finset.univ
    exact ⟨δ, hδ, fun i => hb i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨δ, hδ, hb⟩ := ih
    refine ⟨min δ (v i), lt_min hδ (hv i), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hb j hj)

theorem slope_margin_reg {a b c : ℝ} (ha : a ≠ 0)
    (hc : |c| < |a| / (2 * (|b| + 1))) : |a| / 2 ≤ |a + b * c| := by
  have hden : 0 < 2 * (|b| + 1) := by positivity
  have hc' := (lt_div_iff₀ hden).mp hc
  have hbc : |b * c| < |a| / 2 := by
    rw [abs_mul]
    have hnonneg := abs_nonneg c
    nlinarith
  have he : a = (a + b * c) + -(b * c) := by ring
  have ht := abs_add_le (a + b * c) (-(b * c))
  rw [← he, abs_neg] at ht
  linarith

/-- The whole finite exponent list fixes a positive slope threshold and
a positive rate margin before resonance widths are selected.
Source: 09-subdivision.tex:607–622. -/
theorem exists_profileRateMargins_reg {a : ℕ} (X : ScalarProfiles a) :
    ∃ threshold margin : ℝ, 0 < threshold ∧ 0 < margin ∧
      ∀ c : ℝ, |c| < threshold → ∀ j, X.clockPower j ≠ 0 →
        margin ≤ |(X.clockPower j : ℝ) + (X.statePower j : ℝ) * c| := by
  classical
  let v (j : Fin X.count) : ℝ := if X.clockPower j = 0 then 1 else
    |(X.clockPower j : ℝ)| / (2 * (|(X.statePower j : ℝ)| + 1))
  let w (j : Fin X.count) : ℝ := if X.clockPower j = 0 then 1 else
    |(X.clockPower j : ℝ)| / 2
  have hv (j : Fin X.count) : 0 < v j := by
    dsimp only [v]
    split_ifs with h
    · exact zero_lt_one
    · have hn : (X.clockPower j : ℝ) ≠ 0 := by exact_mod_cast h
      exact div_pos (abs_pos.mpr hn) (by positivity)
  have hw (j : Fin X.count) : 0 < w j := by
    dsimp only [w]
    split_ifs with h
    · exact zero_lt_one
    · have hn : (X.clockPower j : ℝ) ≠ 0 := by exact_mod_cast h
      exact half_pos (abs_pos.mpr hn)
  obtain ⟨threshold, ht, htv⟩ := finite_positive_floor_reg v hv
  obtain ⟨margin, hm, hmw⟩ := finite_positive_floor_reg w hw
  refine ⟨threshold, margin, ht, hm, fun c hc j hj => ?_⟩
  have hn : (X.clockPower j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hb : |c| < |(X.clockPower j : ℝ)| / (2 * (|(X.statePower j : ℝ)| + 1)) := by
    simpa only [v, hj, ↓reduceIte] using hc.trans_le (htv j)
  have hmw' : margin ≤ |(X.clockPower j : ℝ)| / 2 := by
    simpa only [w, hj, ↓reduceIte] using hmw j
  exact hmw'.trans (slope_margin_reg hn hb)

/-- The small state derivative of a weighted field bounds the amplitude
of each new linear annulus. Source: 09-subdivision.tex:633–650. -/
theorem annulusAmplitude_le_four_reg {A F logDerivative ε : ℝ}
    (hunit : |F + logDerivative - 1| ≤ 1 / 2)
    (hderivative : |A * (F + logDerivative)| ≤ 2 * ε) : |A| ≤ 4 * ε := by
  have ht := abs_add_le (F + logDerivative) (1 - (F + logDerivative))
  have hneg : |1 - (F + logDerivative)| = |F + logDerivative - 1| := abs_sub_comm _ _
  have hone : |(F + logDerivative) + (1 - (F + logDerivative))| = (1 : ℝ) := by
    ring_nf
    norm_num
  rw [hone, hneg] at ht
  rw [abs_mul] at hderivative
  have hA := abs_nonneg A
  nlinarith

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Local positive rate margins on a finite cover assemble into the
actual resonance-subdivision record with one uniform positive margin.
Source: 09-subdivision.tex:607–657. -/
theorem resonanceSubdivision_of_margins_reg (S : ScalarCover A) (ε : ℝ)
    (hS : S.TerminalForms ε) (selected : ∀ j, Option (AnnulusForm (S.piece j) ε))
    (hother : ∀ j, selected j = none →
      (∀ x ∈ (S.piece j).region,
        (S.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((S.piece j).coordinate x) = 0) ∨
          Nonempty (TerminalBoxForm (S.piece j) ε))
    (margin : Fin S.count → ℝ) (hmargin : ∀ j, 0 < margin j)
    (hrates : ∀ j (N : AnnulusForm (S.piece j) ε), selected j = some N →
      N.statePower = 1 → N.clockPower = 0 →
      ∀ x ∈ (S.piece j).region, ∀ q, N.profiles.clockPower q ≠ 0 →
        margin j ≤ |(N.profiles.clockPower q : ℝ) +
          (N.profiles.statePower q : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))|) :
    Nonempty (ResonanceSubdivision S ε) := by
  obtain ⟨δ, hδ, hb⟩ := finite_positive_floor_reg margin hmargin
  refine ⟨{
    cover := S
    refinement := ⟨id, fun _ => Subset.rfl, Subset.rfl⟩
    forms := hS
    rateMargin := δ
    rateMargin_positive := hδ
    redoCount := fun _ => 0
    redo_once := fun _ => Nat.zero_le _
    weight := fun _ => 0
    weightedState := fun j x => ((S.piece j).coordinate x).2
    weighting_identity := by intro j x hx h; contradiction
    annulus := selected
    other_cases := hother
    no_second_resonance := ?_ }⟩
  intro j N hN hs ht x hx q hq
  exact (hb j).trans (hrates j N hN hs ht x hx q hq)

#print axioms finite_positive_floor_reg
#print axioms exists_profileRateMargins_reg
#print axioms annulusAmplitude_le_four_reg
#print axioms resonanceSubdivision_of_margins_reg

end Hilbert16.ScalarSubdivision
