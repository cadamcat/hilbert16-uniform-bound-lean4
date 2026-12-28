import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawReplyHorizontalPhase
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Retained joins along later cuts of one reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {plan : ∀ R, PlannedPacketRequest C R}
  {V : PacketAvailability C plan} {R Q : PacketRequest m n k b} {rate : ℝ}

/-- Later starts of a fixed reply keep all of the earlier path and join
comparisons. Once its anchors are prescribed at a common shift, these
are the exact comparisons of a successor family.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1380–1392;
04-calculus.tex:34–77,95–122. -/
theorem successor_of_reply_startRestriction
    (old : SelectedHistoryFamily V rate R) (reply moved : SelectedHistoryFamily V rate Q)
    (shift : ℝ) {start : ℕ → ℝ}
    (path : ∀ q, SamePacketPath (old.family.test q) (reply.family.test q))
    (lifts : ∀ q, (reply.evaluation q).lift = (old.evaluation q).lift)
    (joins : ∀ q sign j, j ∈ R.retainedJoins →
      (reply.family.test q).geometry.epsilon j = (old.family.test q).geometry.epsilon j ∧
      (∀ u, ((reply.family.test q).geometry.room sign j).start < u →
        ((old.family.test q).geometry.room sign j).start < u →
        ((reply.family.test q).geometry.room sign j).good u = ((old.family.test q).geometry.room sign j).good u) ∧
      ∀ z ∈ ((reply.family.test q).geometry.room sign j).collar,
        ((old.family.test q).geometry.room sign j).start < z.re →
          z ∈ ((old.family.test q).geometry.room sign j).collar)
    (cut : ∀ q, PacketTestStartRestriction (reply.family.test q) (moved.family.test q)
      (start q) ((old.family.test q).workingAnchor + shift))
    (later : ∀ q, (reply.family.test q).geometry.commonStart ≤ start q)
    (retained : ∀ q, (moved.evaluation q).lift = (reply.evaluation q).lift) :
    old.Successor shift moved := by
  intro q
  have same : SamePacketPath (old.family.test q) (moved.family.test q) := by
    unfold SamePacketPath
    rw [(cut q).path, (cut q).ordinary]
    exact path q
  refine ⟨same, (cut q).anchor, (retained q).trans (lifts q), ?_⟩
  intro sign j held
  obtain ⟨angle, good, collars⟩ := joins q sign j held
  refine ⟨(congrFun (cut q).epsilon j).trans angle, ?_, ?_⟩
  · intro u movedStart oldStart
    have past : start q < u := by
      rwa [(moved.family.test q).geometry.common_start, (cut q).start] at movedStart
    have after : ((reply.family.test q).geometry.room sign j).start < u := by
      rw [(reply.family.test q).geometry.common_start]
      exact (later q).trans_lt past
    exact (congrFun ((cut q).rooms sign j).2.1 u).trans (good u after oldStart)
  · intro z hz past
    rw [(cut q).collars sign j] at hz
    exact collars z hz.1 past

private theorem logarithm_of_same_determination {P P' : FreePath F}
    {u : Bool → Fin m → BandDetermination P} {v : Bool → Fin m → BandDetermination P'}
    (path : P' = P) (determination : HEq v u) (sign : Bool) (j : Fin m) (z : ℂ) :
    (v sign j).logarithm j z = (u sign j).logarithm j z := by
  subst P'
  rw [eq_of_heq determination]

/-- Changing only the starts of a family keeps the horizontal phase
bound, using the same actual determinations on the smaller rooms.
Source: 02-flags.tex:352–364,581–597; 03-separation.tex:91–112,1335–1374. -/
theorem uniformHorizontalPhase_of_startRestriction {A B : ControlledPacketTests F b R ℕ}
    {start anchor : ℕ → ℝ} (cut : ∀ q, PacketTestStartRestriction (A.test q) (B.test q) (start q) (anchor q))
    (phase : UniformHorizontalPhase A) : UniformHorizontalPhase B := by
  apply Hilbert16.CleanRoom.uniformHorizontalPhase_of_restriction phase
  · intro q sign j z inside
    rw [(cut q).domains sign j] at inside
    exact inside.1
  · exact fun q => congrArg FreePath.referenceLog (cut q).path
  · intro q sign j z _
    exact logarithm_of_same_determination (cut q).path (cut q).determination sign j z

#print axioms successor_of_reply_startRestriction
#print axioms uniformHorizontalPhase_of_startRestriction

end Hilbert16.CleanRoom.JointGrowth
