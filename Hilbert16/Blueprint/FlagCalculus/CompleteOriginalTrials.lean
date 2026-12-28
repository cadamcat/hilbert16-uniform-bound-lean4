import Mathlib.Analysis.Real.Pi.Bounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.CompleteOrdinarySources
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Complete ordinary trial paths retain the original target and lower jets -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Completing the SAME finite interpolant to any later order retains its
actual old target and every identifying lower jet.
Source: 04-calculus.tex:663–674,751–786,927–939. -/
theorem ControlledOrdinaryInterpolants.original_equivalent_at_every_order
    {n N : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    {S : OrdinaryInterpolationScheme Q} {ι : Type}
    {inputs : OrdinaryInterpolationFamilyInput S ι} (U : ControlledOrdinaryInterpolants inputs)
    (T : ι → OrdinaryTest n b N) (points : ι → ℂ)
    (metadata : ∀ i, (inputs.datum i).anchor = (points i).re ∧
      (inputs.datum i).height = (points i).im ∧ (inputs.datum i).target = (T i).value (points i))
    (jets : ∀ i a j, ((inputs.datum i).jet a j : ℂ) =
      realJet a (fun u => ((T i).real_reference u j : ℂ)) (points i).re)
    (i : ι) (order : ℕ) :
    OrdinaryTestsJetEquivalentAt Q.lowerOrder (U.completeTest i order) (T i) (points i) := by
  obtain ⟨hanchor, hheight, htarget⟩ := metadata i
  have hpoint : interpolationPoint (inputs.datum i) = points i := by
    apply Complex.ext <;> simp [interpolationPoint, hanchor, hheight]
  refine ⟨?_, ?_⟩
  · change (U.selected i).test.value (points i) = (T i).value (points i)
    have h := (U.selected i).target
    rwa [hpoint, htarget] at h
  · intro a ha j
    change realJet a (fun u => ((U.selected i).test.real_reference u j : ℂ)) (points i).re = _
    have h := (U.selected i).lower_jets a ha j
    rw [hanchor] at h
    exact h.trans (jets i a j)

/-- A unit-width source scheme automatically has scale at most one, as
required by the proved higher-order completion on its fixed strip. -/
theorem sourceTrialScheme_unit_scale {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (H : OrdinaryTaylorControl A R.taylorOrder) (room : OrdinaryRoom n b)
    (lower : ℕ) (order : lower + 2 ≤ R.taylorOrder) (derivatives : ℕ)
    (S : OrdinaryInterpolationScheme (sourceTrialRequest H room lower order derivatives 1 zero_lt_one)) :
    S.scale ≤ 1 := by
  have h := S.pole_margin
  change 2 * S.scale * 1 < Real.pi / 4 at h
  linarith [Real.pi_lt_four]

/-- Actual original tests produce controlled interpolants with complete
future ordinary controls. Every future order uses the SAME function,
original complex target and finite identifying jets. The window length
and the common far threshold precede all complex samples. The Taylor-control premise is
explicit, and no full packet/free-path continuation is inferred here.
Source: 04-calculus.tex:695–711,751–786,847–855. -/
theorem original_trial_interpolants_complete {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : OrdinaryTaylorControl A R.taylorOrder)
    (first : Fin m) (first_zero : first.val = 0) (room : OrdinaryRoom n b)
    (inclusion : R.ordinary.larger ⊆ room.smaller)
    (lower : ℕ) (order : lower + 2 ≤ R.taylorOrder) (derivatives : ℕ)
    (S : OrdinaryInterpolationScheme (sourceTrialRequest H room lower order derivatives 1 zero_lt_one))
    (L : ℝ) :
    ∃ start : ℝ, ∀ (points : ι → ℂ) (signs : ι → Bool) (bands : ι → Fin m),
      (∀ i, (points i).im ≠ 0) →
      (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
      (∀ i, |(points i).re - (A.test i).path.anchor| ≤ L) →
      (∀ i, start ≤ (points i).re) →
      (∀ i, points i ∈ ((A.test i).geometry.room (signs i) (bands i)).domain) →
        ∃ (inputs : OrdinaryInterpolationFamilyInput S ι) (U : ControlledOrdinaryInterpolants inputs),
          (∀ i N, OrdinaryTestsJetEquivalentAt lower
            (U.completeTest i N) (A.test i).ordinary (points i)) ∧
          ∀ N, ∃ V : ControlledFamily ι n b N, ∃ bound : ℝ, 0 < bound ∧
            (∀ i, V.test i = U.completeTest i N) ∧
            ∀ i j a, a ≤ N → ∀ u : ℝ,
              ‖realJet a (fun v => ((V.test i).real_reference v j : ℂ)) u‖ ≤ bound := by
  obtain ⟨start, hstart⟩ := original_controlled_trial_family A H first first_zero room inclusion
    lower order derivatives 1 zero_lt_one S L
  refine ⟨start, ?_⟩
  intro points signs bands hnonreal hanchor hwindow hafter hangular
  obtain ⟨inputs, ⟨U⟩, hmetadata, hjets⟩ :=
    hstart points signs bands hnonreal hanchor hwindow hafter hangular
  refine ⟨inputs, U, ?_, ?_⟩
  · intro i N
    exact U.original_equivalent_at_every_order (fun j => (A.test j).ordinary) points hmetadata hjets i N
  · exact fun N => completeOrdinarySourceFamily
      (sourceTrialScheme_unit_scale H room lower order derivatives S) U N

#print axioms ControlledOrdinaryInterpolants.original_equivalent_at_every_order
#print axioms sourceTrialScheme_unit_scale
#print axioms original_trial_interpolants_complete

end Hilbert16.Blueprint
