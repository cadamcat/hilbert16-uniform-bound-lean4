import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

private def restrictLiftedEvaluation {Tag : Type} {n : ℕ}
    {g : LiftedFunction Tag n} {D D' : Set ℂ} {input : ℂ → ComplexSpace n}
    (hD : D' ⊆ D) (E : LiftedEvaluation g D input) : LiftedEvaluation g D' input where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := E.locally_represented z (hD hz)
    refine ⟨W, r, hW, hzW, htag, ?_⟩
    intro w hw
    have hwD : w ∈ D := hD hw.2
    exact hrep w ⟨hw.1, hwD⟩

private def changeLiftedEvaluationInput {Tag : Type} {n : ℕ}
    {g : LiftedFunction Tag n} {D : Set ℂ} {input input' : ℂ → ComplexSpace n}
    (hinput : input' = input) (E : LiftedEvaluation g D input) :
    LiftedEvaluation g D input' where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := E.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, ?_⟩
    intro w hw
    simpa only [congrFun hinput w] using hrep w hw

/-- The selected common room may use a different clock presentation.
It suffices that the same comparisons are ready at the same times and that
the admitted part of each band lies in the old one.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,632–652. -/
theorem PacketEvaluation.geometry_restriction_of_ready
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T U : PacketTest F n b R} (E : PacketEvaluation C T)
    (hinput : U.input = T.input)
    (hdomain : ∀ sign j,
      (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain)
    (hcollar : ∀ sign j,
      (U.geometry.room sign j).collar ⊆ (T.geometry.room sign j).collar)
    (hfringe : ∀ sign j,
      (U.geometry.room sign j).fringe ⊆ (T.geometry.room sign j).fringe)
    (hlog : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
      (U.geometry.determination sign j).logarithm l z =
        (T.geometry.determination sign j).logarithm l z)
    (hbackground : ∀ sign j z, z ∈ (U.geometry.room sign j).domain →
      (U.geometry.determination sign j).background z =
        (T.geometry.determination sign j).background z)
    (hready : ∀ u, E.coverageThreshold.Ready U.path u ↔ E.coverageThreshold.Ready T.path u)
    (hanchor : T.workingAnchor ≤ U.workingAnchor)
    (hband : ∀ sign j, (U.geometry.room sign j).belowSide ⊆ (T.geometry.room sign j).belowSide) :
    ∃ V : PacketEvaluation C U,
      V.domain = E.domain ∧ V.lift = E.lift ∧
      V.backgroundRawDomain = E.backgroundRawDomain ∧
      V.cutoffDomain = E.cutoffDomain ∧
      (∀ sign α word z, (V.raw sign α).jet word z = (E.raw sign α).jet word z) ∧
      (∀ sign j l word z,
        (V.background sign j l).jet word z = (E.background sign j l).jet word z) ∧
      (∀ sign j l word z,
        (V.logarithm sign j l).jet word z = (E.logarithm sign j l).jet word z) ∧
      (∀ l sign α word z,
        (V.backgroundRaw l sign α).jet word z = (E.backgroundRaw l sign α).jet word z) ∧
      (∀ c word z, (V.cutoff c).jet word z = (E.cutoff c).jet word z) := by
  have hregion : ∀ sign j (r : PacketRegion),
      U.admittedRegion E.coverageThreshold sign j r ⊆
        T.admittedRegion E.coverageThreshold sign j r := by
    intro sign j r
    refine PacketTest.admittedRegion_mono ?_ (sub_le_sub_right hanchor _) (fun u => (hready u).mp)
    cases r with
    | band => exact hband sign j
    | collar => exact hcollar sign j
    | fringe => exact hfringe sign j
  let V : PacketEvaluation C U := {
    domain := E.domain
    domain_open := E.domain_open
    raw := fun sign α => changeLiftedEvaluationInput hinput (E.raw sign α)
    coverageThreshold := E.coverageThreshold
    coverage_ready := E.coverage_ready.mono fun u hu => (hready u).mpr hu
    requested_band := by
      intro sign j α hlabel
      exact (hregion sign j .band).trans (E.requested_band sign j α hlabel)
    lift := E.lift
    root_lifts := E.root_lifts
    raw_lift := E.raw_lift
    background := fun sign j l =>
      changeLiftedEvaluationInput hinput
        (restrictLiftedEvaluation (hdomain sign j) (E.background sign j l))
    logarithm := fun sign j l =>
      changeLiftedEvaluationInput hinput
        (restrictLiftedEvaluation (hdomain sign j) (E.logarithm sign j l))
    background_lift := E.background_lift
    logarithm_lift := E.logarithm_lift
    background_identity := by
      intro sign j l z hz
      change (E.background sign j l).jet [] z =
        (U.geometry.determination sign j).background z l
      exact (E.background_identity sign j l z (hdomain sign j hz)).trans
        (congrFun (hbackground sign j z hz) l).symm
    logarithm_identity := by
      intro sign j l z hz
      change (E.logarithm sign j l).jet [] z =
        (U.geometry.determination sign j).logarithm l z
      exact (E.logarithm_identity sign j l z (hdomain sign j hz)).trans
        (hlog sign j l z hz).symm
    backgroundRawDomain := E.backgroundRawDomain
    backgroundRawDomain_open := E.backgroundRawDomain_open
    backgroundRaw := fun l sign α =>
      changeLiftedEvaluationInput hinput (E.backgroundRaw l sign α)
    backgroundRaw_lift := E.backgroundRaw_lift
    terminalLift := E.terminalLift
    raw_terminal_lift := E.raw_terminal_lift
    backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
    background_zero_prefix := by
      intro l sign j
      exact (hdomain sign j).trans (E.background_zero_prefix l sign j)
    background_zero_value := by
      intro l sign j word z hz
      exact E.background_zero_value l sign j word z (hdomain sign j hz)
    requested_domains := by
      intro u hu hown
      have hrequested := E.requested_domains u hu hown
      cases hn : u.backgroundNode <;>
        simp only [hn] at hrequested ⊢ <;>
        exact (hregion _ _ _).trans hrequested
    cutoffDomain := E.cutoffDomain
    cutoff := fun c => changeLiftedEvaluationInput hinput (E.cutoff c)
  }
  refine ⟨V, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign α word z
    rfl
  · intro sign j l word z
    rfl
  · intro sign j l word z
    rfl
  · intro l sign α word z
    rfl
  · intro c word z
    rfl

/-- Retain every lift, jet and raw/cutoff domain. Restrict only the local
representation proofs for backgrounds and logarithms to the new bands,
using hinput and hdomain. Domain uses restrict by hdomain, hcollar and
hfringe, splitting their region and optional background node. The given
pointwise identities transfer the background/logarithm determinations.
Source: 03-separation.tex:106–109,132–147; 04-calculus.tex:141–173. -/
theorem PacketEvaluation.geometry_restriction
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T U : PacketTest F n b R} (E : PacketEvaluation C T)
    (hinput : U.input = T.input)
    (hdomain : ∀ sign j,
      (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain)
    (hcollar : ∀ sign j,
      (U.geometry.room sign j).collar ⊆ (T.geometry.room sign j).collar)
    (hfringe : ∀ sign j,
      (U.geometry.room sign j).fringe ⊆ (T.geometry.room sign j).fringe)
    (hlog : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
      (U.geometry.determination sign j).logarithm l z =
        (T.geometry.determination sign j).logarithm l z)
    (hbackground : ∀ sign j z, z ∈ (U.geometry.room sign j).domain →
      (U.geometry.determination sign j).background z =
        (T.geometry.determination sign j).background z)
    (hpath : U.path = T.path) (hanchor : T.workingAnchor ≤ U.workingAnchor)
    (hside : ∀ sign j, (U.geometry.room sign j).side = (T.geometry.room sign j).side) :
    ∃ V : PacketEvaluation C U,
      V.domain = E.domain ∧ V.lift = E.lift ∧
      V.backgroundRawDomain = E.backgroundRawDomain ∧
      V.cutoffDomain = E.cutoffDomain ∧
      (∀ sign α word z, (V.raw sign α).jet word z = (E.raw sign α).jet word z) ∧
      (∀ sign j l word z,
        (V.background sign j l).jet word z = (E.background sign j l).jet word z) ∧
      (∀ sign j l word z,
        (V.logarithm sign j l).jet word z = (E.logarithm sign j l).jet word z) ∧
      (∀ l sign α word z,
        (V.backgroundRaw l sign α).jet word z = (E.backgroundRaw l sign α).jet word z) ∧
      (∀ c word z, (V.cutoff c).jet word z = (E.cutoff c).jet word z) := by
  refine E.geometry_restriction_of_ready hinput hdomain hcollar hfringe hlog hbackground
    (fun u => by rw [hpath]) hanchor ?_
  intro sign j z hz
  refine ⟨hdomain sign j hz.1, ?_⟩
  have h := hz.2
  rw [hside sign j] at h
  exact h

end Hilbert16.Blueprint
