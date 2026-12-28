import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InterpolantStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # One modulus of the interpolant jets at every time

When the amplitudes of the members of trial data are at most one vanishing modulus at their anchors, the positive real
jets of the interpolants are at most one vanishing modulus at every time, whatever the starts and the windows. The
modulus depends only on the scheme, the order and the modulus of the amplitudes: the trial data of all members with
amplitudes below that modulus form one family, and its modulus serves every such family.
Source: `04-calculus.tex:46–57,660–664,735–786`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.ImplicitRoots

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- One modulus of the jets of a positive order at every time serves all trial data whose amplitudes are at most one
modulus at their anchors. Source: `04-calculus.tex:46–57,660–664,735–786`. -/
theorem exists_interpolantJetModulus (S : OrdinaryInterpolationScheme Q) (μ : VanishingModulus) (a : ℕ)
    (positive : 0 < a) :
    ∃ modulus : VanishingModulus, ∀ {ι : Type} (D : TrialData S ι),
      (∀ i, D.amplitude i ≤ μ.value (D.datum i).anchor) →
      ∀ i j (u : ℝ), ‖realJet a (fun v => ((interpolantStrips D).reference i v j : ℂ)) u‖ ≤ modulus.value u := by
  classical
  let U := {p : OrdinaryInterpolationDatum Q × ℝ // 0 < p.2 ∧ p.2 ≤ S.scale ∧ |p.1.height| < S.radius ∧
    interpolationAmplitude p.1 p.2 < S.radius ∧ interpolationAmplitude p.1 p.2 ≤ μ.value p.1.anchor}
  let DU : TrialData S U := ⟨fun p => p.1.1, fun p => p.1.2, fun p => p.2.1, fun p => p.2.2.1, fun p => p.2.2.2.1,
    fun p => p.2.2.2.2.1⟩
  obtain ⟨far, farNonneg, tail⟩ := interpolant_jet_far S a positive
  have constant := interpolantJetConstant_nonneg S a
  let jet : U × Fin n → ℝ → ℝ := fun p u =>
    ‖realJet a (fun w => ((DU.sel p.1).test.real_reference w p.2 : ℂ)) u‖
  obtain ⟨modulus, paid⟩ := exists_familyModulus jet (fun p u => norm_nonneg _)
    (interpolantJetConstant S a * S.radius)
    (fun p u => (interpolant_jet_le DU a positive p.1 p.2 u).trans
      (mul_le_mul_of_nonneg_left (DU.amplitude_small p.1).le constant))
    (fun ε tolerance => by
      let reach : ℝ := max (2 * Q.width) 1 + far / ε
      have quotient : 0 ≤ far / ε := by positivity
      have one : 1 ≤ max (2 * Q.width) 1 := le_max_right _ _
      obtain ⟨V, late⟩ := eventually_atTop.1 (μ.tends_zero.eventually
        (gt_mem_nhds (show (0 : ℝ) < ε / (interpolantJetConstant S a + 1) by positivity)))
      refine ⟨V + reach, fun p u after => ?_⟩
      by_cases distance : reach ≤ u - (DU.datum p.1).anchor
      · refine (tail DU p.1 p.2 u ((le_add_of_nonneg_right quotient).trans distance)).trans ?_
        have pos : 0 < u - (DU.datum p.1).anchor := by linarith
        rw [div_le_iff₀ pos, ← div_le_iff₀' tolerance]
        linarith
      · have before := not_le.mp distance
        refine (interpolant_jet_le DU a positive p.1 p.2 u).trans ?_
        have amplitude : DU.amplitude p.1 ≤ ε / (interpolantJetConstant S a + 1) :=
          p.1.2.2.2.2.2.trans (late _ (by linarith)).le
        calc interpolantJetConstant S a * DU.amplitude p.1
            ≤ (interpolantJetConstant S a + 1) * (ε / (interpolantJetConstant S a + 1)) :=
              mul_le_mul (by linarith) amplitude (DU.amplitude_nonneg p.1) (by linarith)
          _ = ε := by field_simp)
  refine ⟨modulus, fun D small i j u => ?_⟩
  exact paid (⟨(D.datum i, D.bumpScale i), D.bump_positive i, D.bump_le i, D.height_small i, D.amplitude_small i,
    small i⟩, j) u

/-- Moduli of the interpolant jets of every positive order at every time, for all trial data whose amplitudes are at
most one modulus at their anchors. Source: `04-calculus.tex:46–57,660–664,735–786`. -/
theorem exists_interpolantJetModuli (S : OrdinaryInterpolationScheme Q) (μ : VanishingModulus) :
    ∃ moduli : ℕ → VanishingModulus, ∀ {ι : Type} (D : TrialData S ι),
      (∀ i, D.amplitude i ≤ μ.value (D.datum i).anchor) →
      ∀ a, 0 < a → ∀ i j (u : ℝ),
        ‖realJet a (fun v => ((interpolantStrips D).reference i v j : ℂ)) u‖ ≤ (moduli a).value u := by
  choose moduli bound using fun a : ℕ => exists_interpolantJetModulus S μ (a + 1) a.succ_pos
  refine ⟨fun a => moduli (a - 1), fun D small a positive i j u => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact bound c D small i j u

#print axioms exists_interpolantJetModulus
#print axioms exists_interpolantJetModuli

end Hilbert16.CleanRoom
