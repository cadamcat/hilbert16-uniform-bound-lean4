import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.ActualBoxJetSelectors
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.DescendingJetThresholds
import Hilbert16.RegularSubdivision.Box.GlobalBoxJetSelectors
import Hilbert16.RegularSubdivision.Box.PreparedBoxJetSelectors
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.PhysicalScalarJets
import Hilbert16.ScalarSubdivision.PreparedBoxScaleRegularity
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
/-! # Global physical subdivisions from local jet responses -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (SimultaneousPreparation)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Uniform responses to each selected jet margin produce a finite
subdivision of the whole physical box. The higher margin and its response
are chosen before all lower thresholds. The response must construct its
own actual physical children. Source: 09-subdivision.tex:355–363,566–595. -/
theorem UniformBoxForm.subdivision_of_jet_responses_reg
    (hPrep : SimultaneousPreparation) (B : UniformBoxForm P)
    (good : ScalarIdentityPiece A → Prop)
    (step : ∀ i : ℕ, i ≤ B.order → ∀ θ : ℝ, 0 < θ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ Q : ScalarIdentityPiece A,
        Q.region ⊆ P.region → Q.coordinate = P.coordinate → Q.scalar = P.scalar →
        (∀ x ∈ Q.region, θ * physicalBoxScale P B x ≤
          ‖iteratedDeriv i (B.extension (fun j => x (Fin.castAdd 2 j))
            (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖) →
        (∀ x ∈ Q.region, ∀ j : Fin i,
          ‖iteratedDeriv j.val (B.extension (fun k => x (Fin.castAdd 2 k))
            (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ < δ * physicalBoxScale P B x) →
        ∃ T : ScalarPieceSubdivision Q, ∀ l, good (T.piece l)) :
    ∃ T : ScalarPieceSubdivision P, ∀ l, good (T.piece l) := by
  classical
  let δ : ℕ → ℝ → ℝ := fun i θ =>
    if hi : i ≤ B.order then
      if hθ : 0 < θ then (step i hi θ hθ).choose else 1
    else 1
  have hδ : ∀ i : ℕ, ∀ θ : ℝ, 0 < θ → 0 < δ i θ := by
    intro i θ hθ
    by_cases hi : i ≤ B.order
    · simpa only [δ, dif_pos hi, dif_pos hθ] using (step i hi θ hθ).choose_spec.1
    · simp only [δ, dif_neg hi, zero_lt_one]
  obtain ⟨ε, hpositive, hsum, hdescending⟩ := exists_descending_jet_thresholds_reg B.order δ hδ
  have hmono : ∀ k ≤ B.order, ∀ j ≤ k, ε j ≤ ε k := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      have hj0 : j = 0 := by omega
      subst j
      exact le_rfl
    | succ k ih =>
      intro hk j hj
      by_cases heq : j = k + 1
      · exact heq ▸ le_rfl
      · exact (ih (by omega) j (by omega)).trans (hdescending k (by omega)).1.le
  obtain ⟨E, F, hcover⟩ := UniformBoxForm.open_jet_selector_family_of_preparation_reg hPrep B
  obtain ⟨S, hS⟩ := hcover ε hpositive hsum
  have hchildren (l : Fin S.count) :
      ∃ T : ScalarPieceSubdivision (S.piece l), ∀ v, good (T.piece v) := by
    obtain ⟨c, i, hi⟩ := hS l
    rw [hi]
    have hθ : 0 < ε i.val / 2 := half_pos (hpositive i.val (by omega))
    have hresponse := (step i.val (by omega) (ε i.val / 2) hθ).choose_spec.2
    have hδeq : δ i.val (ε i.val / 2) =
        (step i.val (by omega) (ε i.val / 2) hθ).choose := by
      simp only [δ, dif_pos (show i.val ≤ B.order by omega), dif_pos hθ]
    apply hresponse (preparedBoxJetSelectorPiece_reg P B (E.definableCell c.val)
      c.property (F c.val) ε i.val) (fun _ hx => hx.1.1) rfl rfl
    · intro x hx
      exact (preparedBoxJetSelectorPiece_margins_reg P B (E.definableCell c.val)
        c.property (F c.val) ε i.val hx).1
    · intro x hx j
      have hjet := (preparedBoxJetSelectorPiece_margins_reg P B (E.definableCell c.val)
        c.property (F c.val) ε i.val hx).2 j
      have hlow : ε j.val < δ i.val (ε i.val / 2) := by
        have hiPos : 0 < i.val := (Nat.zero_le j.val).trans_lt j.isLt
        have hiBound : i.val ≤ B.order := Nat.lt_succ_iff.mp i.isLt
        have him : i.val - 1 < B.order := by omega
        have hsucc : i.val - 1 + 1 = i.val := by omega
        have hlast := (hdescending (i.val - 1) him).2
        rw [hsucc] at hlast
        exact (hmono (i.val - 1) (by omega) j.val (by omega)).trans_lt hlast
      rw [← hδeq]
      exact hjet.trans (mul_lt_mul_of_pos_right hlow (physicalBoxScale_positive P B hx.1.1))
  choose T hT using hchildren
  obtain ⟨U, hU⟩ := S.exists_compose_reg T
  refine ⟨U, fun l => ?_⟩
  obtain ⟨j, v, hv⟩ := hU l
  rw [hv]
  exact hT j v

#print axioms UniformBoxForm.subdivision_of_jet_responses_reg

end Hilbert16.ScalarSubdivision
