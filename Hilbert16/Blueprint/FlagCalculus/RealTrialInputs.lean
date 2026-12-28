import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationControlledFamily
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.SlowRealBranchJets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-!
# Real solution jets as actual complex trial inputs

The finite real jet sum, broad-bump offset, and target-correction power
have an explicit common vanishing modulus. This supplies the numerical
family input for fixed-lower-jet interpolation.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {p q : ℕ} {P : RealRegularImplicitProblem p q} {B : RealOrdinaryBranch P}
  {d : ℕ} {M : ℝ} {ι : Type} {T : RealImplicitPathFamily P d M ι}
  {Q : OrdinaryInterpolationRequest q P.root} {S : OrdinaryInterpolationScheme Q}

/-- Trial data are the actual finite jets of the real implicit branch,
not freely assigned coefficients. Bump and angular-height smallness are
numerical controls at the common anchors; individual data already lie in
the interpolation scheme's fixed small room.
Source: 04-calculus.tex:683–709,741–786,847–855. -/
structure RealBranchTrialData (B : RealOrdinaryBranch P)
    (T : RealImplicitPathFamily P d M ι) (S : OrdinaryInterpolationScheme Q) where
  budget : Q.matchOrder ≤ d
  datum : ι → OrdinaryInterpolationDatum Q
  after_start : ∀ i, T.start i < (datum i).anchor
  actual_value : ∀ i, (datum i).jet 0 = B.value (T.path i (datum i).anchor)
  actual_jets : ∀ i a, 0 < a → a ≤ Q.matchOrder → ∀ j,
    ((datum i).jet a j : ℂ) =
      realJet a (fun u => (B.value (T.path i u) j : ℂ)) (datum i).anchor
  bumpScale : ι → ℝ
  bump_positive : ∀ i, 0 < bumpScale i
  bump_le : ∀ i, bumpScale i ≤ S.scale
  height_small : ∀ i, |(datum i).height| < S.radius
  amplitude_small : ∀ i, interpolationAmplitude (datum i) (bumpScale i) < S.radius
  bump : VanishingModulus
  bump_bound : ∀ i, bumpScale i ≤ bump.value (datum i).anchor
  height : VanishingModulus
  height_bound : ∀ i, |(datum i).height| ^ (Q.errorOrder - Q.lowerOrder - 2) ≤
    height.value (datum i).anchor

/-- The finite jet sum uses the common actual solution-jet modulus.
The extra term in the count harmlessly bounds the omitted zeroth jet. -/
theorem real_trial_jet_sum (J : SlowRealBranchJets B T) (D : RealBranchTrialData B T S) (i : ι) :
    interpolationJetSize (D.datum i) ≤ (Q.matchOrder + 1 : ℕ) * J.small.value (D.datum i).anchor := by
  unfold interpolationJetSize
  calc
    _ ≤ ∑ a ∈ Finset.range (Q.matchOrder + 1), J.small.value (D.datum i).anchor := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases hzero : a = 0
      · simp only [hzero, ↓reduceIte]
        exact J.small.nonnegative _
      · simp only [ite_eq_right hzero]
        apply (pi_norm_le_iff_of_nonneg (J.small.nonnegative _)).2
        intro j
        have hap : 0 < a := Nat.pos_of_ne_zero hzero
        have hal : a ≤ Q.matchOrder := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have h := J.positive_jet i j a hap (hal.trans D.budget) _ (D.after_start i)
        rw [← D.actual_jets i a hap hal j] at h
        simpa using h
    _ = _ := by simp

/-- The common solution-jet, bump, and target-power bounds construct the
previous interpolation package's entire numerical family input.
Source: 04-calculus.tex:765–786,847–855. -/
def realBranchInterpolationInput (J : SlowRealBranchJets B T) (D : RealBranchTrialData B T S) :
    OrdinaryInterpolationFamilyInput S ι where
  datum := D.datum
  bumpScale := D.bumpScale
  bump_positive := D.bump_positive
  bump_le := D.bump_le
  height_small := D.height_small
  amplitude_small := D.amplitude_small
  small := {
    value := fun u => P.radius / 2 * D.bump.value u +
      (Q.matchOrder + 1 : ℕ) * J.small.value u + (1 + Q.targetError) * D.height.value u
    nonnegative := by
      intro u
      have hr : 0 ≤ P.radius / 2 := by linarith [P.radius_positive]
      have he : 0 ≤ 1 + Q.targetError := by linarith [Q.targetError_nonnegative]
      exact add_nonneg (add_nonneg (mul_nonneg hr (D.bump.nonnegative u))
        (mul_nonneg (Nat.cast_nonneg _) (J.small.nonnegative u)))
          (mul_nonneg he (D.height.nonnegative u))
    tends_zero := by
      simpa using ((tendsto_const_nhds.mul D.bump.tends_zero).add
        (tendsto_const_nhds.mul J.small.tends_zero)).add
          (tendsto_const_nhds.mul D.height.tends_zero)
  }
  amplitude_bound := by
    intro i
    have hroot : ‖(D.datum i).jet 0 - P.root‖ ≤ P.radius / 2 := by
      rw [D.actual_value i]
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        B.inside _ (T.path_room i _ (D.after_start i))
    have hr : 0 ≤ P.radius / 2 := by linarith [P.radius_positive]
    have he : 0 ≤ 1 + Q.targetError := by linarith [Q.targetError_nonnegative]
    dsimp only [interpolationAmplitude]
    calc
      _ ≤ D.bumpScale i * (P.radius / 2) +
          (Q.matchOrder + 1 : ℕ) * J.small.value (D.datum i).anchor +
          (1 + Q.targetError) * D.height.value (D.datum i).anchor :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hroot (D.bump_positive i).le)
          (real_trial_jet_sum J D i)) (mul_le_mul_of_nonneg_left (D.height_bound i) he)
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_right (D.bump_bound i) hr
        nlinarith

/-- Actual real implicit jets and numerical trial data feed the selected
controlled interpolants directly. Their exact target and lower-jet
identities are the existing ControlledOrdinaryInterpolants conclusions. -/
theorem real_branch_controlled_trial_inputs (J : SlowRealBranchJets B T)
    (D : RealBranchTrialData B T S) :
    Nonempty (ControlledOrdinaryInterpolants (realBranchInterpolationInput J D)) := by
  exact Packages.ordinary_interpolation_controlled_family S (realBranchInterpolationInput J D)

#print axioms real_trial_jet_sum
#print axioms realBranchInterpolationInput
#print axioms real_branch_controlled_trial_inputs

end Hilbert16.Blueprint
