import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledIdentitySteps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # The identity retest at all earlier positions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

variable (E : ScheduledPreparedEndpoint source)

open private identity_project from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity

theorem identity_samples : (identity E).ExactSamples id := by
  refine ⟨fun _ => identity_project _ _, fun _ => rfl, fun a => ?_⟩
  refine ⟨E.anchors.admissible _, ?_, ?_, ?_, ?_⟩
  · rw [identity_project]
    exact E.anchors.admissible _
  · rw [identity_project]
  · intro j
    rw [identity_project]
    rfl
  · intro i
    rw [identity_project]
    rfl

theorem identity_passive : (identity E).Passive := by
  refine ⟨fun i => ?_, fun j h => (h ⟨j, rfl⟩).elim⟩
  rw [Nat.sub_self, Nat.zero_add]
  rfl

private theorem fixed_embedding {a b : ℕ} (e : a = b) :
    HEq (OrderIso.refl (Fin a)).toOrderEmbedding (OrderIso.refl (Fin b)).toOrderEmbedding := by
  subst b
  rfl

private theorem identity_insertion (p : ScheduledPreparedPosition source (E.n+E.k))
    (member : p ∈ E.path) : (identity E).sameInsertion (identity p.before) := by
  obtain ⟨_, _, _, _, init, _⟩ := E.chain.suffix_map p member
  have count := p.before.chain.initial_signature
  rw [init] at count
  exact ⟨fixed_embedding (count.1.symm.trans E.chain.initial_signature.1),
    fixed_embedding (count.2.1.symm.trans E.chain.initial_signature.2.1),
    identity_passive _, by simp⟩

private theorem identity_earlier : (identity E).EarlierPairs id := by
  intro l
  induction l generalizing E with
  | zero => exact True.intro
  | succ l ih =>
    rw [prefixDepth]
    refine ⟨0, by omega, by simp, ?_⟩
    rw [List.drop_zero]
    apply List.forall₂_same.mpr
    intro p hp
    have same := identity_sameStage p.before
    refine ⟨identity p.before, id, ⟨same.strict, same.anchors, same.clock, same.common,
      fun _ => True.intro⟩, identity_insertion E p hp, identity_steps E.chain p hp,
      Eventually.of_forall fun _ => rfl, ih p.before, ?_⟩
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by rw [identity_project, identity_project]

/-- At the final promotion the passive input is already present.
Calibrate on this same chart, retaining every earlier comparison.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:836–861`. -/
theorem identity_history (formation : Route.ScheduledPreparedFormationOn source) :
    (identity E).Chronological id (fun _ _ g => g.LeadingComparison) :=
  ((identity_earlier E).chronological (identity_sameStage _) (identity_passive E)).leading formation

#print axioms identity_samples
#print axioms identity_passive
#print axioms identity_history

end Hilbert16.CleanRoom.ScheduledPreparedRetention
