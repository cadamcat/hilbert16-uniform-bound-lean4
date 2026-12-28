import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Restricting full evaluations to smaller rooms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse
open Set Hilbert16.Blueprint

private def restrictLiftedEvaluation {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {D V : Set ℂ} {input input' : ℂ → ComplexSpace d}
    (inside : V ⊆ D) (same : input' = input) (e : LiftedEvaluation g D input) :
    LiftedEvaluation g V input' where
  lift := e.lift
  jet := e.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, ht, hr⟩ := e.locally_represented z (inside hz)
    exact ⟨W, r, hW, hzW, ht, fun w hw => by
      simpa only [same] using hr w ⟨hw.1, inside hw.2⟩⟩

/-- A flag evaluation on nested bands with the same independent inputs
keeps the original logarithm, background and cutoff determinations.
Source: 03-separation.tex:106–112; 04-calculus.tex:93–122. -/
def restrictPacketFlagEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b Q} (E : PacketFlagEvaluation C T)
    (hinput : U.input = T.input)
    (hdomain : ∀ sign j, (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain)
    (hbackground : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
      (U.geometry.determination sign j).background z l =
        (T.geometry.determination sign j).background z l)
    (hlogarithm : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
      (U.geometry.determination sign j).logarithm l z =
        (T.geometry.determination sign j).logarithm l z) : PacketFlagEvaluation C U where
  lift := E.lift
  root_lifts := E.root_lifts
  background := fun sign j l =>
    restrictLiftedEvaluation (hdomain sign j) hinput (E.background sign j l)
  logarithm := fun sign j l =>
    restrictLiftedEvaluation (hdomain sign j) hinput (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := by
    intro sign j l z hz
    rw [hbackground sign j l z hz]
    exact E.background_identity sign j l z (hdomain sign j hz)
  logarithm_identity := by
    intro sign j l z hz
    rw [hlogarithm sign j l z hz]
    exact E.logarithm_identity sign j l z (hdomain sign j hz)
  cutoffDomain := E.cutoffDomain
  cutoff := fun c => restrictLiftedEvaluation subset_rfl hinput (E.cutoff c)

#print axioms restrictPacketFlagEvaluation

/-- Full evaluations restrict along unchanged independent inputs and retained
band determinations; all raw, terminal and cutoff lifts persist.
Source: 03-separation.tex:91–112; 04-calculus.tex:93–122. -/
def restrictPacketEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T U : PacketTest F n b R} (E : PacketEvaluation C T)
    (hinput : U.input = T.input)
    (hdomain : ∀ sign j, (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain)
    (hcollar : ∀ sign j, (U.geometry.room sign j).collar ⊆ (T.geometry.room sign j).collar)
    (hfringe : ∀ sign j, (U.geometry.room sign j).fringe ⊆ (T.geometry.room sign j).fringe)
    (hbackground : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
      (U.geometry.determination sign j).background z l =
        (T.geometry.determination sign j).background z l)
    (hlogarithm : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
      (U.geometry.determination sign j).logarithm l z =
        (T.geometry.determination sign j).logarithm l z)
    (hpath : U.path = T.path) (hanchor : T.workingAnchor ≤ U.workingAnchor)
    (hside : ∀ sign j, (U.geometry.room sign j).side = (T.geometry.room sign j).side) :
    PacketEvaluation C U :=
  have hbelow : ∀ sign j,
      (U.geometry.room sign j).belowSide ⊆ (T.geometry.room sign j).belowSide := by
        intro sign j z hz
        refine ⟨hdomain sign j hz.1, ?_⟩
        have h := hz.2
        rw [hside sign j] at h
        exact h
  have hregion : ∀ sign j (r : PacketRegion),
      U.admittedRegion E.coverageThreshold sign j r ⊆
        T.admittedRegion E.coverageThreshold sign j r := by
        intro sign j r z hz
        refine ⟨?_, (sub_le_sub_right hanchor _).trans hz.2.1, ?_⟩
        · cases r with
          | band => exact hbelow sign j hz.1
          | collar => exact hcollar sign j hz.1
          | fringe => exact hfringe sign j hz.1
        · rw [← hpath]
          exact hz.2.2
    { domain := E.domain
      domain_open := E.domain_open
      raw := fun sign α => restrictLiftedEvaluation subset_rfl hinput (E.raw sign α)
      coverageThreshold := E.coverageThreshold
      coverage_ready := by
        rw [hpath]
        exact E.coverage_ready
      requested_band := by
        intro sign j α h
        exact (hregion sign j .band).trans (E.requested_band sign j α h)
      lift := E.lift
      root_lifts := E.root_lifts
      raw_lift := by
        intro sign j α
        exact E.raw_lift sign j α
      background := fun sign j l =>
        restrictLiftedEvaluation (hdomain sign j) hinput (E.background sign j l)
      logarithm := fun sign j l =>
        restrictLiftedEvaluation (hdomain sign j) hinput (E.logarithm sign j l)
      background_lift := by
        intro sign j l
        exact E.background_lift sign j l
      logarithm_lift := by
        intro sign j l
        exact E.logarithm_lift sign j l
      background_identity := by
        intro sign j l z hz
        rw [hbackground sign j l z hz]
        exact E.background_identity sign j l z (hdomain sign j hz)
      logarithm_identity := by
        intro sign j l z hz
        rw [hlogarithm sign j l z hz]
        exact E.logarithm_identity sign j l z (hdomain sign j hz)
      backgroundRawDomain := E.backgroundRawDomain
      backgroundRawDomain_open := E.backgroundRawDomain_open
      backgroundRaw := fun l sign α =>
        restrictLiftedEvaluation subset_rfl hinput (E.backgroundRaw l sign α)
      backgroundRaw_lift := by
        intro l sign j α
        exact E.backgroundRaw_lift l sign j α
      terminalLift := E.terminalLift
      raw_terminal_lift := by
        intro sign ν
        exact E.raw_terminal_lift sign ν
      backgroundRaw_terminal_lift := by
        intro l sign ν
        exact E.backgroundRaw_terminal_lift l sign ν
      background_zero_prefix := by
        intro l sign j
        exact (hdomain sign j).trans (E.background_zero_prefix l sign j)
      background_zero_value := by
        intro l sign j word z hz
        exact E.background_zero_value l sign j word z (hdomain sign j hz)
      requested_domains := by
        intro u hu hown
        obtain ⟨sign, label, bg, owner, reg⟩ := u
        have hT := E.requested_domains ⟨sign, label, bg, owner, reg⟩ hu hown
        cases bg <;> dsimp only at hT ⊢ <;> exact (hregion sign owner reg).trans hT
      cutoffDomain := E.cutoffDomain
      cutoff := fun c => restrictLiftedEvaluation subset_rfl hinput (E.cutoff c) }

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
