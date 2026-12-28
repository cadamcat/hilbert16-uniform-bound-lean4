import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.Blueprint.FlagCalculus.TrialInterpolationThresholds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationFamily
/-! # Common interpolation controls chosen before all actual samples -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Reindexing keeps the exact original datum, bump and modulus. -/
def OrdinaryInterpolationFamilyInput.reindex {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {ι κ : Type} (I : OrdinaryInterpolationFamilyInput S ι) (f : κ → ι) :
    OrdinaryInterpolationFamilyInput S κ where
  datum := fun j => I.datum (f j)
  bumpScale := fun j => I.bumpScale (f j)
  bump_positive := fun j => I.bump_positive (f j)
  bump_le := fun j => I.bump_le (f j)
  height_small := fun j => I.height_small (f j)
  amplitude_small := fun j => I.amplitude_small (f j)
  small := I.small
  amplitude_bound := fun j => I.amplitude_bound (f j)

/-- Retain the SAME selected interpolants and original common controls
when actual samples choose their indices in a prior universal family. -/
def ControlledOrdinaryInterpolants.reindex {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {ι κ : Type} {I : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants I) (f : κ → ι) :
    ControlledOrdinaryInterpolants (I.reindex f) where
  selected := fun j => U.selected (f j)
  family := U.family.reindex f
  actual_test := fun j => U.actual_test (f j)
  common_bound := U.common_bound
  no_backgrounds := U.no_backgrounds

@[simp] theorem ControlledOrdinaryInterpolants.reindex_modulus {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {ι κ : Type} {I : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants I) (f : κ → ι) :
    (U.reindex f).family.smallJetModulus = U.family.smallJetModulus := rfl

/-- Every admissible datum is indexed before any sample selection. The
finite common jet and height controls refer to its original numerical data.
Source: 04-calculus.tex:695–711,751–786. -/
def TrialAdmissibleDatum {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (_S : OrdinaryInterpolationScheme Q) (jets heights : VanishingModulus) (start : ℝ) :=
  {D : OrdinaryInterpolationDatum Q // start ≤ D.anchor ∧
    (∀ a, 0 < a → a ≤ Q.matchOrder → ‖D.jet a‖ ≤ jets.value D.anchor) ∧
    |D.height| ≤ heights.value D.anchor}

/-- The common controlled family itself, not just its scheme or far
threshold, is chosen BEFORE all actual samples. A later sample family
only reindexes these same selected functions, so its positive-jet modulus
and numerical constant are already fixed.
Source: 04-calculus.tex:702–711,751–786,847–855. -/
theorem universal_controlled_trial_family {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} (S : OrdinaryInterpolationScheme Q)
    (jets heights : VanishingModulus) :
    ∃ start : ℝ,
      ∃ I : OrdinaryInterpolationFamilyInput S (TrialAdmissibleDatum S jets heights start),
        I.datum = Subtype.val ∧ I.bumpScale = (fun D => trialBumpScale S D.val) ∧
          Nonempty (ControlledOrdinaryInterpolants I) := by
  obtain ⟨start, hstart⟩ := trialInterpolation_far_threshold S jets heights
  obtain ⟨I, hdata, hbump⟩ := hstart (TrialAdmissibleDatum S jets heights start) Subtype.val
    (fun D => D.property.2.1) (fun D => D.property.2.2) (fun D => D.property.1)
  exact ⟨start, I, hdata, hbump, Packages.ordinary_interpolation_controlled_family_proof S I⟩

#print axioms OrdinaryInterpolationFamilyInput.reindex
#print axioms ControlledOrdinaryInterpolants.reindex
#print axioms universal_controlled_trial_family

end Hilbert16.Blueprint
