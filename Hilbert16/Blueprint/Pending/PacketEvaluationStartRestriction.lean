import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Later angular starts for packet data -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Restricting the evaluation domain of a lifted evaluation keeps its lift and
all its independent jets, since every local representative that covers the
smaller domain still covers it. -/
private def liftedEvaluationRestrict {N : ℕ} {g : LiftedFunction Tag N}
    {D D' : Set ℂ} {input : ℂ → ComplexSpace N} (h : D' ⊆ D)
    (E : LiftedEvaluation g D input) : LiftedEvaluation g D' input where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := E.locally_represented z (h hz)
    exact ⟨W, r, hW, hzW, htag, fun w hw => hrep w ⟨hw.1, h hw.2⟩⟩

/-- Replacing the ambient path by an equal one keeps the lift and all the
independent jets of a lifted evaluation. -/
private def liftedEvaluationInputEq {N : ℕ} {g : LiftedFunction Tag N}
    {D : Set ℂ} {input input' : ℂ → ComplexSpace N} (h : input' = input)
    (E : LiftedEvaluation g D input) : LiftedEvaluation g D input' where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := E.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, fun w hw => ?_⟩
    rw [h]
    exact hrep w hw

/-- Band determinations that are heterogeneously equal along an equality of
their paths have equal background functions. -/
private theorem bandDetermination_background_eq {P Q : FreePath F}
    (f : Bool → Fin m → BandDetermination P) (g : Bool → Fin m → BandDetermination Q)
    (hp : P = Q) (h : HEq f g) (sign : Bool) (j : Fin m) :
    (f sign j).background = (g sign j).background := by
  subst hp
  cases h
  rfl

/-- Band determinations that are heterogeneously equal along an equality of
their paths have equal logarithm functions. -/
private theorem bandDetermination_logarithm_eq {P Q : FreePath F}
    (f : Bool → Fin m → BandDetermination P) (g : Bool → Fin m → BandDetermination Q)
    (hp : P = Q) (h : HEq f g) (sign : Bool) (j : Fin m) (l : Fin m) :
    (f sign j).logarithm l = (g sign j).logarithm l := by
  subst hp
  cases h
  rfl

/-- Restrict only band-dependent evaluations; keep all jets globally equal.
Rewrite the input by cut.input, copy raw/background-atlas/cutoff domains and
jets, and restrict background/logarithm local representatives to smaller bands.
Use cut.domains, cut.collars and cut.fringes for requested-domain coverage.
Source: 03-separation.tex:106–112; 04-calculus.tex:93–122,141–158. -/
theorem packetEvaluation_startRestriction_exists {T U : PacketTest F n b R}
    {s a : ℝ} (cut : PacketTestStartRestriction T U s a) (E : PacketEvaluation C T) :
    ∃ E' : PacketEvaluation C U, PacketStartEvaluationAgreement E E' := by
  have hdomain : ∀ (sign : Bool) (j : Fin m),
      (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain := by
    intro sign j
    rw [cut.domains sign j]
    exact Set.inter_subset_left
  have hcollar : ∀ (sign : Bool) (j : Fin m),
      (U.geometry.room sign j).collar ⊆ (T.geometry.room sign j).collar := by
    intro sign j
    rw [cut.collars sign j]
    exact Set.inter_subset_left
  have hfringe : ∀ (sign : Bool) (j : Fin m),
      (U.geometry.room sign j).fringe ⊆ (T.geometry.room sign j).fringe := by
    intro sign j
    rw [cut.fringes sign j]
    exact Set.inter_subset_left
  have hown := cut.ownerRegion_subset
  have hbackground : ∀ (sign : Bool) (j : Fin m),
      (U.geometry.determination sign j).background =
        (T.geometry.determination sign j).background :=
    fun sign j =>
      bandDetermination_background_eq _ _ cut.path cut.determination sign j
  let E' : PacketEvaluation C U :=
    { domain := E.domain
      domain_open := E.domain_open
      raw := fun sign α => liftedEvaluationInputEq cut.input (E.raw sign α)
      coverageThreshold := T.windowThreshold E.coverageThreshold
      coverage_ready := by
        rw [cut.path]
        exact PacketTest.windowThreshold_eventually E.coverage_ready
      requested_band := by
        intro sign j α h
        exact (PacketTest.admittedRegion_windowThreshold cut.path (hown sign j .band)).trans
          (E.requested_band sign j α h)
      lift := E.lift
      root_lifts := E.root_lifts
      raw_lift := by
        intro sign j α
        exact E.raw_lift sign j α
      background := fun sign j l =>
        liftedEvaluationInputEq cut.input
          (liftedEvaluationRestrict (hdomain sign j) (E.background sign j l))
      logarithm := fun sign j l =>
        liftedEvaluationInputEq cut.input
          (liftedEvaluationRestrict (hdomain sign j) (E.logarithm sign j l))
      background_lift := by
        intro sign j l
        exact E.background_lift sign j l
      logarithm_lift := by
        intro sign j l
        exact E.logarithm_lift sign j l
      background_identity := by
        intro sign j l z hz
        rw [hbackground sign j]
        exact E.background_identity sign j l z (hdomain sign j hz)
      logarithm_identity := by
        intro sign j l z hz
        rw [bandDetermination_logarithm_eq _ _ cut.path cut.determination sign j l]
        exact E.logarithm_identity sign j l z (hdomain sign j hz)
      backgroundRawDomain := E.backgroundRawDomain
      backgroundRawDomain_open := E.backgroundRawDomain_open
      backgroundRaw := fun l sign α =>
        liftedEvaluationInputEq cut.input (E.backgroundRaw l sign α)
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
        intro u hu hu'
        have hT := E.requested_domains u hu hu'
        cases hn : u.backgroundNode <;>
          simp only [hn] at hT ⊢ <;>
          exact (PacketTest.admittedRegion_windowThreshold cut.path (hown _ _ _)).trans hT
      cutoffDomain := E.cutoffDomain
      cutoff := fun c => liftedEvaluationInputEq cut.input (E.cutoff c) }
  have hagree : PacketStartEvaluationAgreement E E' :=
    { domains := rfl
      backgroundRawDomains := rfl
      cutoffDomains := rfl
      lifts := rfl
      atom_lifts := by
        intro atom
        cases atom <;> rfl
      atom_jets := by
        intro atom
        cases atom <;> rfl }
  exact ⟨E', hagree⟩

end Hilbert16.Blueprint
