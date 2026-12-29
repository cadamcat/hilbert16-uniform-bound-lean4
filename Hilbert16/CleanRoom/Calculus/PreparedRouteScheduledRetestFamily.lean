import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentCalibration
/-! # Retesting at a common initial chart -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source}

/-- Any regular calculation from this same initial test can be
retested on an extension of its own current flag. This allows a
fresh transverse equation at an earlier position of a lower graph.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269`. -/
def ScheduledRetestFamily (E : ScheduledPreparedEndpoint source) : Prop :=
  ∀ D : ScheduledPreparedEndpoint source, D.chain.initial = E.chain.initial →
    D.GraphRecipe → D.NoCut → ScheduledCurrentRetest D

theorem ScheduledRetestFamily.of_initial (all : ScheduledRetestFamily E)
    (same : D.chain.initial = E.chain.initial) : ScheduledRetestFamily D :=
  fun _ h => all _ (h.trans same)

variable {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)
  (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))

include laws in
theorem ScheduledRootRecords.family_first (initial : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) :
    ScheduledRetestFamily (records.start uniform positive initial).endpoint := by
  rintro ⟨Tag, m', k', n', d', F', b', Y, B, free, H⟩ start graph _
  have sig := H.initial_signature
  change H.initial = (records.start uniform positive initial).endpoint at start
  rw [start] at sig
  obtain ⟨scale, count, shape, names⟩ := sig
  change m = m' at scale
  change k = k' at count
  subst m' k'
  change HEq F F' at shape
  change HEq (OrderIso.refl (Fin k)).toOrderEmbedding free at names
  cases eq_of_heq shape
  cases eq_of_heq names
  exact records.current_retest_first uniform positive initial laws H start graph

include records positive laws in
theorem ScheduledRootRecords.family_rebased
    {a d e : ℕ} {G : FlagSignature a d} {O : OrdinaryFlag G e} {S : FlagSaturation O}
    {X : ScheduledPreparedEndpoint (recipe.certificate uniform)} (prior : ScheduledRebasedStart S X) :
    ScheduledRetestFamily X := by
  intro D start
  apply records.current_retest_rebased uniform positive laws (S := S)
  obtain ⟨U, g, C, flag, expr, test, legal, served, original, rows⟩ := prior
  exact ⟨U, g, C, flag, expr, test, legal, served, start.trans original, rows⟩

end Hilbert16.CleanRoom.Route
