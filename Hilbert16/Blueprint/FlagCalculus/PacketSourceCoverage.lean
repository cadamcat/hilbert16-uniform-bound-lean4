import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Full packet evaluations from original local source coverage -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Every original band domain is open. -/
theorem BandRoom.isOpen_domain {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have height : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) height).inter
      (isOpen_lt height (B.continuous_upper.comp Complex.continuous_re)))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Original ambient representative coverage constructs the entire packet
evaluation, including background tails, original depth lifts and every
independent jet. The result retains depth lifts for EVERY raw prefix,
including terminal labels. Background zero prefixes agree by the original atlas
identity, rather than by an added estimate or a formal-zero argument.

All domains and actual source identities are inputs of the old primitive
or chart. No packet evaluation, trial germ or implicit root is a premise.
Source: 04-calculus.tex:90–158,663–674,795–855,1006–1105. -/
def packetEvaluationOfSourceCoverage
    (domain : Bool → PacketLabel m → Set ℂ)
    (domain_open : ∀ sign α, IsOpen (domain sign α))
    (continuous_raw : ∀ sign α, ContinuousOn T.input (domain sign α))
    (depthLift : Bool → Fin (m + 1) → Tag)
    (root_lifts : depthLift true C.firstBand.castSucc = depthLift false C.firstBand.castSucc)
    (raw_coverage : ∀ sign α z, z ∈ domain sign α →
      Nonempty (RepresentativeAt (C.raw sign α) (depthLift sign α.1) (T.input z)))
    (requested_band : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ R.labels →
      (T.geometry.room sign j).domain ⊆ domain sign ⟨j.castSucc, α⟩)
    (backgroundDomain : Fin m → Bool → PacketLabel m → Set ℂ)
    (background_open : ∀ l sign α, IsOpen (backgroundDomain l sign α))
    (continuous_background : ∀ l sign α, ContinuousOn T.input (backgroundDomain l sign α))
    (background_coverage : ∀ l sign α z, z ∈ backgroundDomain l sign α →
      Nonempty (RepresentativeAt ((C.backgroundAtlas l).raw sign α)
        (depthLift sign α.1) (T.input z)))
    (background_zero_prefix : ∀ l sign (j : Fin m),
      (T.geometry.room sign j).domain ⊆ backgroundDomain l sign ⟨j.castSucc, 0⟩)
    (continuous_band : ∀ sign j, ContinuousOn T.input (T.geometry.room sign j).domain)
    (background_value : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      ∀ r : RepresentativeAt (C.background sign j l) (depthLift sign j.castSucc) (T.input z),
        r.value = (T.geometry.determination sign j).background z l)
    (logarithm_coverage : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      Nonempty (RepresentativeAt (C.logarithm sign j l) (depthLift sign j.castSucc) (T.input z)))
    (logarithm_value : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      ∀ r : RepresentativeAt (C.logarithm sign j l) (depthLift sign j.castSucc) (T.input z),
        r.value = (T.geometry.determination sign j).logarithm l z)
    (requested_domains : ∀ u ∈ R.domainUses,
      let region := match u.region with
        | .band => (T.geometry.room u.sign u.owner).domain
        | .collar => (T.geometry.room u.sign u.owner).collar
        | .fringe => (T.geometry.room u.sign u.owner).fringe
      match u.backgroundNode with
      | none => region ⊆ domain u.sign u.label
      | some l => region ⊆ backgroundDomain l u.sign u.label)
    (cutoffDomain : C.Cutoff → Set ℂ) (cutoff_open : ∀ c, IsOpen (cutoffDomain c))
    (continuous_cutoff : ∀ c, ContinuousOn T.input (cutoffDomain c))
    (cutoffLift : C.Cutoff → Tag)
    (cutoff_coverage : ∀ c z, z ∈ cutoffDomain c →
      Nonempty (RepresentativeAt (C.cutoff c) (cutoffLift c) (T.input z))) :
    {E : PacketEvaluation C T // ∀ sign α,
      (E.raw sign α).lift = depthLift sign α.1} := by
  let raw := fun sign α => (C.raw sign α).evaluationOfPointCoverage (domain sign α)
    (domain_open sign α) T.input (continuous_raw sign α) (depthLift sign α.1) (raw_coverage sign α)
  let backgroundRaw := fun l sign α => ((C.backgroundAtlas l).raw sign α).evaluationOfPointCoverage
    (backgroundDomain l sign α) (background_open l sign α) T.input
    (continuous_background l sign α) (depthLift sign α.1) (background_coverage l sign α)
  have background_cover : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      Nonempty (RepresentativeAt (C.background sign j l) (depthLift sign j.castSucc) (T.input z)) := by
    intro sign j l z hz
    rw [C.background_raw_identity]
    exact background_coverage l sign _ z (background_zero_prefix l sign j hz)
  let background := fun sign j l => (C.background sign j l).evaluationOfPointCoverage
    (T.geometry.room sign j).domain (T.geometry.room sign j).isOpen_domain T.input
    (continuous_band sign j) (depthLift sign j.castSucc) (background_cover sign j l)
  let logarithm := fun sign j l => (C.logarithm sign j l).evaluationOfPointCoverage
    (T.geometry.room sign j).domain (T.geometry.room sign j).isOpen_domain T.input
    (continuous_band sign j) (depthLift sign j.castSucc) (logarithm_coverage sign j l)
  refine
    ⟨{
      domain := domain
      domain_open := domain_open
      raw := raw
      coverageThreshold := ⟨[]⟩
      coverage_ready := Filter.Eventually.of_forall fun _ e he => by cases he
      requested_band := fun sign j α ha _ hz => requested_band sign j α ha hz.1.1
      lift := fun sign j => depthLift sign j.castSucc
      root_lifts := root_lifts
      raw_lift := fun _ _ _ => rfl
      background := background
      logarithm := logarithm
      background_lift := fun _ _ _ => rfl
      logarithm_lift := fun _ _ _ => rfl
      background_identity := ?_
      logarithm_identity := ?_
      backgroundRawDomain := backgroundDomain
      backgroundRawDomain_open := background_open
      backgroundRaw := backgroundRaw
      backgroundRaw_lift := fun _ _ _ _ => rfl
      terminalLift := fun sign => depthLift sign (Fin.last m)
      raw_terminal_lift := fun _ _ => rfl
      backgroundRaw_terminal_lift := fun _ _ _ => rfl
      background_zero_prefix := background_zero_prefix
      background_zero_value := ?_
      requested_domains := by
        intro u hu _
        have h := requested_domains u hu
        have hsub : T.admittedRegion ⟨[]⟩ u.sign u.owner u.region ⊆
            match u.region with
            | .band => (T.geometry.room u.sign u.owner).domain
            | .collar => (T.geometry.room u.sign u.owner).collar
            | .fringe => (T.geometry.room u.sign u.owner).fringe := by
          cases u.region <;> first | exact fun _ hz => hz.1 | exact fun _ hz => hz.1.1
        cases hn : u.backgroundNode <;> simp only [hn] at h ⊢ <;> exact hsub.trans h
      cutoffDomain := cutoffDomain
      cutoff := fun c => (C.cutoff c).evaluationOfPointCoverage (cutoffDomain c) (cutoff_open c)
        T.input (continuous_cutoff c) (cutoffLift c) (cutoff_coverage c) }, ?_⟩
  · intro sign j l z hz
    obtain ⟨r, hr⟩ := (background sign j l).sample_representative hz
    exact (hr []).trans (background_value sign j l z hz r)
  · intro sign j l z hz
    obtain ⟨r, hr⟩ := (logarithm sign j l).sample_representative hz
    exact (hr []).trans (logarithm_value sign j l z hz r)
  · intro l sign j word z hz
    exact LiftedEvaluation.sameSourceJet (C.background_raw_identity sign j l).symm
      (backgroundRaw l sign ⟨j.castSucc, 0⟩) (background sign j l) rfl
      (background_zero_prefix l sign j hz) hz word
  · intro sign α
    rfl

#print axioms BandRoom.isOpen_domain
#print axioms packetEvaluationOfSourceCoverage

end Hilbert16.Blueprint
