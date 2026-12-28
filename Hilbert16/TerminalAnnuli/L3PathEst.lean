import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ActualDecay
import Hilbert16.TerminalAnnuli.ActualDisplacement
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Schwarz
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# Estimates along straightened paths

Along a straightened trajectory whose factor arguments stay in the
straightened domain, the factor deviates from one by at most `K` times the
sum of the fast straightened profiles. Fast profiles with negative clock
power decay from the left end and those with positive clock power from the
right end at a quarter of the clock margin, and the straightened state stays
within `|p| K (c_L + c_R) 8/a_m` of its mean drift, uniformly in the length.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- The fast Schwarz constant. -/
def fastK : ℝ := (T.F.bound * (4 / 3) + 2) / T.rF

theorem fastK_nonneg : 0 ≤ T.fastK := by
  unfold fastK
  have := T.F.bound_positive
  have := T.rF_pos
  positivity

/-- Real fast bound: the factor deviation is at most `K` times any bound of
the fast profiles. -/
theorem realValue_fast_le (ord : Space k) (Y : Space r)
    (hdom : complexify (Fin.append (Fin.append ord Y) (fun _ : Fin 1 => (0 : ℝ))) ∈ T.dom)
    (s : ℝ) (hs : 0 ≤ s) (hsr : s < T.rF) (hf : ∀ j ∉ S0, |Y j| ≤ s) :
    |T.field.realValue (Fin.append (Fin.append ord Y) (fun _ : Fin 1 => (0 : ℝ))) - 1| ≤
      T.fastK * s := by
  set x := Fin.append (Fin.append ord Y) (fun _ : Fin 1 => (0 : ℝ)) with hx
  have hwy : ∀ j, wy (complexify x) j = ((Y j : ℝ) : ℂ) := by
    intro j; simp [wy, hx, complexify]
  have hre : |T.field.realValue x - 1| ≤ ‖T.field.value (complexify x) - 1‖ := by
    have e : T.field.realValue x - 1 = (T.field.value (complexify x) - 1).re := by
      simp only [BoundedAnalyticField.realValue, Complex.sub_re, Complex.one_re]; rfl
    rw [e]
    exact Complex.abs_re_le_norm _
  by_cases hz : ∀ j ∉ S0, Y j = 0
  · have h1 := l3_value_one T _ hdom (fun j hj => by rw [hwy, hz j hj]; simp)
    have h0 : ‖T.field.value (complexify x) - 1‖ = 0 := by rw [h1]; simp
    have := T.fastK_nonneg
    rw [h0] at hre
    nlinarith
  · obtain ⟨j0, hj0, hY0⟩ : ∃ j, j ∉ S0 ∧ Y j ≠ 0 := by
      by_contra hc
      exact hz (fun j hj => by by_contra h; exact hc ⟨j, hj, h⟩)
    have hspos : 0 < s := lt_of_lt_of_le (abs_pos.mpr hY0) (hf j0 hj0)
    have h := T.field_fast_bound (complexify x) hdom s hspos hsr
      (fun j hj => by rw [hwy, Complex.norm_real, Real.norm_eq_abs]; exact hf j hj)
    exact hre.trans h

/-- Fast profiles with negative clock power decay from the left end. -/
theorem left_fast_decay (aq βq : Fin r → ℚ) (χ : Space r) (W : ℝ → ℝ) (p : ℝ)
    (Φ : ℝ → ℝ) {θL θR ε₁ am : ℝ}
    (hW : ∀ ϑ ∈ Icc θL θR, HasDerivAt W (p * Φ ϑ) ϑ)
    (hΦ : ∀ ϑ ∈ Icc θL θR, |Φ ϑ - 1| ≤ ε₁)
    (j : Fin r) (hj : (aq j : ℝ) + (βq j : ℝ) * p ≤ -(am / 2))
    (hsmall : |(βq j : ℝ) * p| * ε₁ ≤ am / 4) :
    ∀ ϑ ∈ Icc θL θR, |logTrajProfiles aq βq χ ϑ (W ϑ) j| ≤
      |logTrajProfiles aq βq χ θL (W θL) j| * Real.exp (-(am / 4) * (ϑ - θL)) := by
  intro ϑ hϑ
  have h := left_profile_decay (W := W) (Fv := Φ) (A := p) (a := (aq j : ℝ)) (β := (βq j : ℝ))
    (ε₀ := ε₁) (m := am / 2) hW hΦ hj (by linarith) ϑ hϑ
  simp only [logTrajProfiles, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith

/-- Fast profiles with positive clock power decay from the right end. -/
theorem right_fast_decay (aq βq : Fin r → ℚ) (χ : Space r) (W : ℝ → ℝ) (p : ℝ)
    (Φ : ℝ → ℝ) {θL θR ε₁ am : ℝ}
    (hW : ∀ ϑ ∈ Icc θL θR, HasDerivAt W (p * Φ ϑ) ϑ)
    (hΦ : ∀ ϑ ∈ Icc θL θR, |Φ ϑ - 1| ≤ ε₁)
    (j : Fin r) (hj : am / 2 ≤ (aq j : ℝ) + (βq j : ℝ) * p)
    (hsmall : |(βq j : ℝ) * p| * ε₁ ≤ am / 4) :
    ∀ ϑ ∈ Icc θL θR, |logTrajProfiles aq βq χ ϑ (W ϑ) j| ≤
      |logTrajProfiles aq βq χ θR (W θR) j| * Real.exp (-(am / 4) * (θR - ϑ)) := by
  intro ϑ hϑ
  have h := right_profile_decay (W := W) (Fv := Φ) (A := p) (a := (aq j : ℝ)) (β := (βq j : ℝ))
    (ε₀ := ε₁) (m := am / 2) hW hΦ hj (by linarith) ϑ hϑ
  simp only [logTrajProfiles, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith

/-- Displacement of straightened paths, uniformly in the length. -/
theorem straight_displacement (aq βq : Fin r → ℚ) (ord : Space k) (χ : Space r) (W : ℝ → ℝ)
    (p : ℝ) {θL θR am y0 : ℝ} (ham : 0 < am)
    (hW : ∀ ϑ ∈ Icc θL θR, HasDerivAt W (p * T.field.realValue (Fin.append (Fin.append ord
      (logTrajProfiles aq βq χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ)
    (hdom : ∀ ϑ ∈ Icc θL θR, complexify (Fin.append (Fin.append ord
      (logTrajProfiles aq βq χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ))) ∈ T.dom)
    (hy0 : ∀ ϑ ∈ Icc θL θR, ∀ j, |logTrajProfiles aq βq χ ϑ (W ϑ) j| ≤ y0)
    (hry : (r : ℝ) * y0 < T.rF) (hy0r : y0 < T.rF) (hy0nn : 0 ≤ y0)
    (hsign : ∀ j ∉ S0, (aq j < 0 ∧ (aq j : ℝ) + (βq j : ℝ) * p ≤ -(am / 2)) ∨
      (¬ aq j < 0 ∧ am / 2 ≤ (aq j : ℝ) + (βq j : ℝ) * p))
    (hsmall : ∀ j, |(βq j : ℝ) * p| * (T.fastK * y0) ≤ am / 4) :
    ∀ ϑ ∈ Icc θL θR, |W ϑ - W θL - p * (ϑ - θL)| ≤
      |p| * T.fastK * ((∑ j ∈ (Finset.univ.filter fun j => j ∉ S0 ∧ aq j < 0),
          |logTrajProfiles aq βq χ θL (W θL) j|) +
        (∑ j ∈ (Finset.univ.filter fun j => j ∉ S0 ∧ ¬ aq j < 0),
          |logTrajProfiles aq βq χ θR (W θR) j|)) * (2 / (am / 2)) := by
  set Y : ℝ → Space r := fun ϑ => logTrajProfiles aq βq χ ϑ (W ϑ) with hY
  set Φ : ℝ → ℝ := fun ϑ => T.field.realValue (Fin.append (Fin.append ord (Y ϑ))
    (fun _ : Fin 1 => (0 : ℝ))) with hΦ
  have hK := T.fastK_nonneg
  have hrF := T.rF_pos
  have hΦ1 : ∀ ϑ ∈ Icc θL θR, |Φ ϑ - 1| ≤ T.fastK * y0 := fun ϑ hϑ =>
    T.realValue_fast_le ord (Y ϑ) (hdom ϑ hϑ) y0 hy0nn hy0r (fun j _ => hy0 ϑ hϑ j)
  have hW' : ∀ ϑ ∈ Icc θL θR, HasDerivAt W (p * Φ ϑ) ϑ := hW
  set FL := Finset.univ.filter fun j : Fin r => j ∉ S0 ∧ aq j < 0 with hFL
  set FR := Finset.univ.filter fun j : Fin r => j ∉ S0 ∧ ¬ aq j < 0 with hFR
  set cl := ∑ j ∈ FL, |Y θL j| with hcl
  set cr := ∑ j ∈ FR, |Y θR j| with hcr
  have hcl0 : 0 ≤ cl := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcr0 : 0 ≤ cr := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF : ∀ ϑ ∈ Icc θL θR, |Φ ϑ - 1| ≤
      T.fastK * (cl * Real.exp (-(am / 2 / 2) * (ϑ - θL)) +
        cr * Real.exp (-(am / 2 / 2) * (θR - ϑ))) := by
    intro ϑ hϑ
    set sF := ∑ j ∈ (Finset.univ.filter fun j : Fin r => j ∉ S0), |Y ϑ j| with hsF
    have hsF0 : 0 ≤ sF := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsFr : sF < T.rF := by
      have : sF ≤ (r : ℝ) * y0 := by
        calc sF ≤ ∑ _j ∈ (Finset.univ.filter fun j : Fin r => j ∉ S0), y0 :=
              Finset.sum_le_sum fun j _ => hy0 ϑ hϑ j
          _ = ((Finset.univ.filter fun j : Fin r => j ∉ S0).card : ℝ) * y0 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (r : ℝ) * y0 := by
              apply mul_le_mul_of_nonneg_right _ hy0nn
              have := Finset.card_filter_le (Finset.univ : Finset (Fin r)) (fun j => j ∉ S0)
              simp only [Finset.card_univ, Fintype.card_fin] at this
              exact_mod_cast this
      linarith
    have h1 : |Φ ϑ - 1| ≤ T.fastK * sF :=
      T.realValue_fast_le ord (Y ϑ) (hdom ϑ hϑ) sF hsF0 hsFr (fun j hj =>
        Finset.single_le_sum (f := fun j => |Y ϑ j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hsplit : sF = (∑ j ∈ FL, |Y ϑ j|) + ∑ j ∈ FR, |Y ϑ j| := by
      rw [hsF, ← Finset.sum_filter_add_sum_filter_not _ (fun j : Fin r => aq j < 0)]
      congr 1
      · congr 1; ext j; simp [hFL]
      · congr 1; ext j; simp [hFR]
    rw [hsplit]
    have hL : ∑ j ∈ FL, |Y ϑ j| ≤ cl * Real.exp (-(am / 2 / 2) * (ϑ - θL)) := by
      rw [hcl, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      rcases hsign j hj'.1 with h | h
      · have := L3Setup.left_fast_decay aq βq χ W p Φ hW' hΦ1 j h.2 (hsmall j) ϑ hϑ
        rw [show am / 2 / 2 = am / 4 by ring]
        exact this
      · exact absurd hj'.2 h.1
    have hR : ∑ j ∈ FR, |Y ϑ j| ≤ cr * Real.exp (-(am / 2 / 2) * (θR - ϑ)) := by
      rw [hcr, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      rcases hsign j hj'.1 with h | h
      · exact absurd h.1 hj'.2
      · have := L3Setup.right_fast_decay aq βq χ W p Φ hW' hΦ1 j h.2 (hsmall j) ϑ hϑ
        rw [show am / 2 / 2 = am / 4 by ring]
        exact this
    linarith
  exact displacement_bound (by linarith) hK hcl0 hcr0 hW' hF

end L3Setup

#print axioms L3Setup.straight_displacement
#print axioms L3Setup.realValue_fast_le
#print axioms L3Setup.left_fast_decay

end Hilbert16.TerminalAnnuli
