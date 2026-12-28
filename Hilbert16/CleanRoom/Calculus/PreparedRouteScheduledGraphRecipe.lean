import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayMoves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
/-! # Finite calculations with affine changes and regular ordinary graphs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

/-- Passive parameters can enter at the primitive test, and a regular
equation can impose a restriction within the calculation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:710–748`. -/
def Instruction.IsGraphStep : Instruction → Prop
  | .passive _ | .restrict _ => False
  | _ => True

namespace ScheduledPreparedPosition

def AllSteps {N : ℕ} (path : List (ScheduledPreparedPosition source N))
    (ok : Instruction → Prop) : Prop :=
  ∀ pos ∈ path, ok pos.instruction

theorem allSteps_append {N : ℕ} {E : ScheduledPreparedEndpoint source}
    {ps : List (ScheduledPreparedPosition source (E.n + E.k))} {i : Instruction}
    {f : Space N → Space (E.n + E.k)} {s : ℕ → ℕ} {strict : StrictMono s} {ok : Instruction → Prop} :
    AllSteps (append E ps i f s strict) ok ↔ AllSteps ps ok ∧ ok i := by
  constructor
  · intro h
    exact ⟨fun p hp => h _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)),
      h _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
  · rintro ⟨first, last⟩ p hp
    rcases List.mem_append.mp hp with prior | final
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp prior
      exact first q hq
    · obtain rfl := List.mem_singleton.mp final
      exact last

end ScheduledPreparedPosition

/-- All changes of ordinary variables after the initial chart are
affine changes or regular solves, with stores and reference changes
allowed between them. -/
def ScheduledPreparedEndpoint.GraphRecipe (E : ScheduledPreparedEndpoint source) : Prop :=
  ScheduledPreparedPosition.AllSteps E.path Instruction.IsGraphStep

/-- An additional move service is needed only at an explicit passive
extension or ordinary restriction in the chosen history. -/
def ScheduledPreparedEndpoint.MovesCovered (E : ScheduledPreparedEndpoint source) : Prop :=
  ScheduledPreparedPosition.AllSteps E.path (fun i => i.IsGraphStep ∨ ScheduledMoveRecords source)

theorem ScheduledPreparedEndpoint.GraphRecipe.covered {E : ScheduledPreparedEndpoint source}
    (recipe : E.GraphRecipe) : E.MovesCovered :=
  fun i hi => Or.inl (recipe i hi)

namespace ScheduledPreparedRetention

variable {E D R S : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}

theorem step.graph {i j : Instruction} (h : p.step i j) (old : i.IsGraphStep) : j.IsGraphStep := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl⟩ |
    ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, _⟩ |
    ⟨_, _, _, _, rfl, rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | exact True.intro | exact old

private theorem graph_steps_of_matches {sub : ℕ → ℕ} {compare : SlotComparison source}
    {ps : List (ScheduledPreparedPosition source (E.n + E.k))}
    {qs : List (ScheduledPreparedPosition source (D.n + D.k))}
    (pairs : List.Forall₂ (fun x y => p.PositionMatch sub x y compare) ps qs)
    (recipe : ScheduledPreparedPosition.AllSteps ps Instruction.IsGraphStep) :
    ScheduledPreparedPosition.AllSteps qs Instruction.IsGraphStep := by
  induction pairs with
  | nil => intro i hi; exact (List.not_mem_nil hi).elim
  | @cons a b xs ys pair _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | later
    · obtain ⟨g, seq, _, _, action, _, _⟩ := pair
      exact action.graph (recipe _ List.mem_cons_self)
    · exact ih (fun q hq => recipe q (List.mem_cons_of_mem _ hq)) i later

/-- The matched calculation is again of the same kind. A possible
extra initial cofinal selection changes no ordinary variable.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:254–269`. -/
theorem Chronological.graphRecipe {sub : ℕ → ℕ} {compare : SlotComparison source}
    (paired : p.Chronological sub compare) (recipe : E.GraphRecipe) : D.GraphRecipe := by
  obtain ⟨_, _, skip, bound, selected, matched⟩ := paired
  have rest := graph_steps_of_matches matched recipe
  have cases : skip = 0 ∨ skip = 1 := by omega
  rcases cases with rfl | rfl
  · exact rest
  · have first := selected rfl
    unfold ScheduledPreparedEndpoint.GraphRecipe
    unfold ScheduledPreparedEndpoint.instructions at first
    cases path : D.path with
    | nil => intro i hi; exact (List.not_mem_nil hi).elim
    | cons a xs =>
      rw [path] at rest first
      have head : a.instruction = .select := by simpa using first
      intro i hi
      rcases List.mem_cons.mp hi with rfl | later
      · rw [head]
        exact True.intro
      · exact rest i later

/-- Affine substitutions obtain their records at the reached product. -/
theorem replayAt_coveredMove (g : ScheduledPreparedRetention R S)
    {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
    {b' : Space N} {Y : Fin (d+1) → RealPacketField Tag G N b'}
    {A : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y A}
    {l : ℕ} {c : Space l} (change : Move b' c) (old : Move.ScheduledPreparedMove change Y A)
    (covered : change.instruction.IsGraphStep ∨ ScheduledMoveRecords source)
    {u v : ℕ → ℕ} (hv : StrictMono v) (prior : g.ReplayAt H.endpoint u (old.clock ∘ v)) :
    g.ReplayAt (H.move change old).endpoint u v := by
  rcases covered with affine | records
  · cases change with
    | affine => exact g.replayAt_affine (E := H.endpoint) old hv prior
    | passive | «section» => exact False.elim affine
  · exact g.replayAt_ordinaryMove records (H := H) change old hv prior

#print axioms Chronological.graphRecipe
#print axioms replayAt_coveredMove

end ScheduledPreparedRetention
end Hilbert16.CleanRoom
