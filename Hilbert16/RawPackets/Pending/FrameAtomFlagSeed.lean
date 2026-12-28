import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint

private def transportLiftedEvaluationEq {Tag : Type} {n : ℕ}
    {g g' : LiftedFunction Tag n} (hg : g = g')
    {D : Set ℂ} {input : ℂ → ComplexSpace n}
    (E : LiftedEvaluation g D input) :
    LiftedEvaluation g' D input where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    cases hg
    exact E.locally_represented

private def emptyCutoffEvaluation {Tag : Type} {n : ℕ}
    (g : LiftedFunction Tag n) (input : ℂ → ComplexSpace n) (tag : Tag) :
    LiftedEvaluation g ∅ input where
  lift := tag
  jet := fun _ _ => 0
  locally_represented := fun _ hz => False.elim hz

/- Transport the seed's background and logarithm evaluations along the two
frame equalities, keeping their lifts, jets and identities. The two firstBand
indices agree by firstBand_zero, so root_lifts transports. Use empty cutoff
domains with zero jets and any seed lift; local representation is vacuous.
Source: 04-calculus.tex:90–158,280–313; PacketRealizations:277–302. -/
/-- A member of a frame inherits prescribed flag lifts from its context.
Source: `04-calculus.tex:90–158,280–313`. -/
theorem frameAtom_flagSeed_exists {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (Y : FrameAtom C) {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (seed : PacketFlagEvaluation C T) :
    ∃ flag : PacketFlagEvaluation Y.core T, flag.lift = seed.lift := by
  have hfirstBand : Y.core.firstBand = C.firstBand :=
    Fin.ext (by rw [Y.core.firstBand_zero, C.firstBand_zero])
  have hbg : ∀ sign j l, C.background sign j l = Y.core.background sign j l := by
    intro sign j l
    rw [Y.background_frame]
  have hlog : ∀ sign j l, C.logarithm sign j l = Y.core.logarithm sign j l := by
    intro sign j l
    rw [Y.logarithm_frame]
  refine ⟨{
    lift := seed.lift
    root_lifts := by
      rw [hfirstBand]
      exact seed.root_lifts
    background := fun sign j l =>
      transportLiftedEvaluationEq (hbg sign j l) (seed.background sign j l)
    logarithm := fun sign j l =>
      transportLiftedEvaluationEq (hlog sign j l) (seed.logarithm sign j l)
    background_lift := fun sign j l => seed.background_lift sign j l
    logarithm_lift := fun sign j l => seed.logarithm_lift sign j l
    background_identity := seed.background_identity
    logarithm_identity := seed.logarithm_identity
    cutoffDomain := fun _ => ∅
    cutoff := fun c => emptyCutoffEvaluation (Y.core.cutoff c) T.input (seed.lift true C.firstBand)
  }, rfl⟩

end Hilbert16.RawPackets
