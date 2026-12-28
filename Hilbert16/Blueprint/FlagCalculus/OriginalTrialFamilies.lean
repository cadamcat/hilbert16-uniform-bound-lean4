import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagCalculus.TrialInterpolationThresholds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationFamily
/-! # Controlled trial families from actual original ordinary inputs -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Fix the scheme, a window length and one common far threshold BEFORE the
actual complex samples, which lie within that window about the members'
anchors. The original family's Taylor controls and angular geometry produce
actual controlled interpolants with the same targets and prescribed jets.
No interpolant, trial germ, root or source-capability output is an input.
Source: 04-calculus.tex:695–711,751–786,795–855. -/
theorem original_controlled_trial_family {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : OrdinaryTaylorControl A R.taylorOrder)
    (first : Fin m) (first_zero : first.val = 0) (room : OrdinaryRoom n b)
    (inclusion : R.ordinary.larger ⊆ room.smaller)
    (lower : ℕ) (order : lower + 2 ≤ R.taylorOrder) (derivatives : ℕ)
    (width : ℝ) (positive : 0 < width)
    (S : OrdinaryInterpolationScheme (sourceTrialRequest H room lower order derivatives width positive))
    (L : ℝ) :
    ∃ start : ℝ, ∀ (points : ι → ℂ) (signs : ι → Bool) (bands : ι → Fin m),
      (∀ i, (points i).im ≠ 0) →
      (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
      (∀ i, |(points i).re - (A.test i).path.anchor| ≤ L) →
      (∀ i, start ≤ (points i).re) →
      (∀ i, points i ∈ ((A.test i).geometry.room (signs i) (bands i)).domain) →
        ∃ I : OrdinaryInterpolationFamilyInput S ι,
          Nonempty (ControlledOrdinaryInterpolants I) ∧
          (∀ i, (I.datum i).anchor = (points i).re ∧ (I.datum i).height = (points i).im ∧
            (I.datum i).target = (A.test i).ordinary.value (points i)) ∧
          ∀ i a j, ((I.datum i).jet a j : ℂ) =
            realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re := by
  obtain ⟨start, hstart⟩ :=
    trialInterpolation_far_threshold S (H.smallJets L) A.angularHeightModulus
  refine ⟨start, ?_⟩
  intro points signs bands hnonreal hanchor hwindow hafter hangular
  have hforward (i : ι) : (A.test i).workingAnchor - R.backstep ≤ (points i).re :=
    (sub_le_self _ R.backstep_nonnegative).trans (hanchor i)
  have hroom (i : ι) :
      (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈ room.smaller :=
    (A.test i).original_real_room first first_zero room inclusion (hanchor i)
  let data := fun i => originalControlledTrialDatum H room lower order derivatives width positive
    i (points i) (hnonreal i) (hroom i) (signs i) (bands i) (hangular i) (hforward i)
  have hreal (i : ι) : ((points i).re : ℂ) ∈ (A.test i).ordinary.domain := by
    have hs : ((A.test i).geometry.room true first).start < (points i).re := by
      have h := (A.test i).geometry_backstep
      have h' := (A.test i).geometry.common_start true first
      have hb := R.backstep_positive
      linarith [hanchor i]
    exact ((A.test i).full_ordinary_range true first _
      ((A.test i).geometry.root_ray first first_zero true _ hs) (by simpa using hforward i)).1
  have hjets : ∀ i a, 0 < a →
      a ≤ (sourceTrialRequest H room lower order derivatives width positive).matchOrder →
      ‖(data i).jet a‖ ≤ (H.smallJets L).value (data i).anchor := by
    intro i a ha horder
    change ‖(A.test i).ordinary.sourceJet a (points i).re‖ ≤ (H.smallJets L).value (points i).re
    apply (pi_norm_le_iff_of_nonneg ((H.smallJets L).nonnegative _)).mpr
    intro j
    have h := H.positive_jet_small L i j a ha horder _ (hreal i) (hforward i) (hwindow i)
    rw [← (A.test i).ordinary.sourceJet_complex a (points i).re j] at h
    simpa using h
  have hheights : ∀ i, |(data i).height| ≤ A.angularHeightModulus.value (data i).anchor :=
    fun i => A.angular_height_bound i (signs i) (bands i) (hangular i)
  obtain ⟨I, hdata, _⟩ := hstart ι data hjets hheights hafter
  refine ⟨I, Packages.ordinary_interpolation_controlled_family_proof S I, ?_, ?_⟩
  · intro i
    rw [hdata]
    exact ⟨rfl, rfl, rfl⟩
  · intro i a j
    rw [hdata]
    exact (A.test i).ordinary.sourceJet_complex a (points i).re j

#print axioms original_controlled_trial_family

end Hilbert16.Blueprint
