import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.DerivEvaluate
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Full evaluations on all compatible representative domains

The raw and cutoff determinations can be evaluated wherever their actual
representatives exist. Backgrounds and logarithms retain their angular rooms.
Source: 04-calculus.tex:93–109,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Evaluations of one determination give the same ambient jets on their
common domain, independently of the chosen representatives. -/
theorem derivativeEvaluation_jet_eq {d : ℕ} {g : LiftedFunction Tag d}
    {D₀ D₁ : Set ℂ} {input : ℂ → ComplexSpace d}
    (E₀ : LiftedEvaluation g D₀ input) (E₁ : LiftedEvaluation g D₁ input)
    (h : E₀.lift = E₁.lift) {z : ℂ} (hz₀ : z ∈ D₀) (hz₁ : z ∈ D₁)
    (word : List (ComplexDerivativeSlot d)) : E₀.jet word z = E₁.jet word z := by
  obtain ⟨r, _⟩ := E₀.sample_representative hz₀
  exact (evaluation_jet_at_representative E₀ hz₀ r word).trans
    (evaluation_jet_at_representative E₁ hz₁
      ⟨r.representative, r.contains, r.same_lift.trans h⟩ word).symm

/-- Retain the full evaluation's band and terminal determinations, and
extend raw domains within the test's ordinary and path domains to all
compatible representatives. The cutoff labels are
chosen separately. The admitted points stay inside the test domains with
the same comparisons. Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,223–241. -/
def derivativeSaturatedEvaluation (E : PacketEvaluation C T) (cutoffTags : C.Cutoff → Tag) :
    PacketEvaluation C T where
  domain sign α := derivRawDomain (C.raw sign α) (E.raw sign α).lift T
  domain_open sign α := isOpen_derivRawDomain _ _ T
  raw sign α := derivRawEvaluation (C.raw sign α) (E.raw sign α).lift T
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band sign j α h z hz :=
    subset_derivRawDomain (E.raw sign ⟨j.castSucc, α⟩) rfl
      ⟨E.requested_band sign j α h hz, room_subset_domain T sign j hz.1.1⟩
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain l sign α :=
    derivRawDomain ((C.backgroundAtlas l).raw sign α) (E.backgroundRaw l sign α).lift T
  backgroundRawDomain_open l sign α := isOpen_derivRawDomain _ _ T
  backgroundRaw l sign α :=
    derivRawEvaluation ((C.backgroundAtlas l).raw sign α) (E.backgroundRaw l sign α).lift T
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix l sign j z hz :=
    subset_derivRawDomain (E.backgroundRaw l sign ⟨j.castSucc, 0⟩) rfl
      ⟨E.background_zero_prefix l sign j hz, room_subset_domain T sign j hz⟩
  background_zero_value l sign j word z hz := by
    have hz₀ := E.background_zero_prefix l sign j hz
    have hz₁ := subset_derivRawDomain (E.backgroundRaw l sign ⟨j.castSucc, 0⟩) rfl
      ⟨hz₀, room_subset_domain T sign j hz⟩
    exact (derivativeEvaluation_jet_eq
      (derivRawEvaluation _ (E.backgroundRaw l sign ⟨j.castSucc, 0⟩).lift T)
      (E.backgroundRaw l sign ⟨j.castSucc, 0⟩) rfl hz₁ hz₀ word).trans
      (E.background_zero_value l sign j word z hz)
  requested_domains := by
    intro u hu
    have h := E.requested_domains u hu
    cases hb : u.backgroundNode with
    | none =>
      simp only [hb] at h ⊢
      intro hguard z hz
      exact subset_derivRawDomain (E.raw u.sign u.label) rfl
        ⟨h hguard hz, room_subset_domain T u.sign u.owner
          (T.ownerRegion_subset_domain _ _ _ hz.1)⟩
    | some l =>
      simp only [hb] at h ⊢
      intro hguard z hz
      exact subset_derivRawDomain (E.backgroundRaw l u.sign u.label) rfl
        ⟨h hguard hz, room_subset_domain T u.sign u.owner
          (T.ownerRegion_subset_domain _ _ _ hz.1)⟩
  cutoffDomain c := derivRawDomain (C.cutoff c) (cutoffTags c) T
  cutoff c := derivRawEvaluation (C.cutoff c) (cutoffTags c) T

/-- A sample representative is retained after changing the test, provided
the actual input and the determination are retained. -/
theorem derivativeRepresentativeDomain_transfer {g : LiftedFunction Tag (n + k)}
    {D₀ : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation g D₀ input) {z : ℂ} (hz : z ∈ D₀)
    {lift : Tag} (htag : E.lift = lift)
    (hinput : T.input z = input z)
    (hbase : z ∈ T.ordinary.domain ∩ T.path.domain) :
    z ∈ derivRawDomain g lift T := by
  obtain ⟨r, _⟩ := E.sample_representative hz
  refine Set.mem_iUnion.mpr ⟨⟨r.representative, r.same_lift.trans htag⟩, hbase, ?_⟩
  change T.input z ∈ g.domain r.representative
  rw [hinput]
  exact r.contains

/-- Saturation retains the whole band's determination. -/
theorem derivativeSaturatedEvaluation_lift (E : PacketEvaluation C T)
    (cutoffTags : C.Cutoff → Tag) :
    (derivativeSaturatedEvaluation E cutoffTags).lift = E.lift := rfl

/-- Saturation retains the terminal determination. -/
theorem derivativeSaturatedEvaluation_terminalLift (E : PacketEvaluation C T)
    (cutoffTags : C.Cutoff → Tag) :
    (derivativeSaturatedEvaluation E cutoffTags).terminalLift = E.terminalLift := rfl

/-- Cutoffs use exactly their selected determinations after saturation. -/
theorem derivativeSaturatedEvaluation_cutoff_lift (E : PacketEvaluation C T)
    (cutoffTags : C.Cutoff → Tag) (c : C.Cutoff) :
    ((derivativeSaturatedEvaluation E cutoffTags).cutoff c).lift = cutoffTags c := rfl

end Hilbert16.InversePackets.DatumEstimates
