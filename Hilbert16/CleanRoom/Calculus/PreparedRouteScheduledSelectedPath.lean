import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixSelect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestNarrowChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Selecting a common sequence in all preceding charts -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace ScheduledPreparedPosition

variable {N : ℕ} {skip : ℕ} {t : ℕ → ℕ}

/-- Only a selection already present at the very start may be
combined with the new selection. -/
def CanSkip (skip : ℕ) (ps : List (ScheduledPreparedPosition source N)) : Prop :=
  skip = 1 → (ps.map ScheduledPreparedPosition.instruction)[0]? = some .select

/-- After a single initial selection, pair each remaining instruction
with its original position, including the actual prefix and input map.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:254–269,387–400`. -/
structure SelectedPath (t : ℕ → ℕ) (skip : ℕ)
    (ps qs : List (ScheduledPreparedPosition source N)) : Prop where
  first : (qs.map ScheduledPreparedPosition.instruction)[0]? = some .select
  positions : List.Forall₂ (SelectedWith (allSelected source skip) t) (ps.drop skip) (qs.drop 1)

variable {E : ScheduledPreparedEndpoint source} {i : Instruction}
  {f : Space N → Space (E.n + E.k)} {s : ℕ → ℕ} {hs : StrictMono s}

theorem CanSkip.before (request : CanSkip skip (append E E.path i f s hs))
    (prior : E.path ≠ [] ∨ i ≠ .select) : CanSkip skip E.path := by
  intro one
  have first := request one
  cases path : E.path with
  | nil =>
    have diff := prior.resolve_left (fun h => h path)
    simp [append, path, diff] at first
  | cons p tail => simpa [append, path] using first

theorem SelectedPath.start (empty : E.path = []) (ht : StrictMono t) (skip : ℕ) :
    SelectedPath t skip E.path (append E E.path .select id t ht) := by
  rw [empty]
  exact ⟨rfl, by simp only [List.drop_nil, append, List.map_nil, List.nil_append,
    List.drop_succ_cons]; exact List.Forall₂.nil⟩

end ScheduledPreparedPosition

namespace ScheduledPreparedChain

open ScheduledPreparedPosition

variable {Tag : Type} {m k n d N : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B C : PacketRegimeWitness (Y 0).core}
  {free : Fin k₀ ↪o Fin k} {H : ScheduledPreparedChain source free Y B}
  {J : ScheduledPreparedChain source free Y C}
  {t s : ℕ → ℕ} {skip : ℕ}

/-- Record the selected points, the physical chart, its root clock
and all selected preceding positions simultaneously. -/
structure Reselected (H : ScheduledPreparedChain source free Y B)
    (J : ScheduledPreparedChain source free Y C) (t : ℕ → ℕ) (skip : ℕ) : Prop where
  points : C.point = B.point ∘ t
  chart : J.rootMap = H.rootMap
  clock : J.index = H.index ∘ t
  initial : J.initial = H.initial
  fixed : ∀ q, H.FixedFreeAlong (t ∘ q) → J.FixedFreeAlong q
  path : SelectedPath t skip H.path J.path

/-- Append a single step with the original input map and the identity
clock. The old clock was already used to choose the preceding points.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:254–269`. -/
theorem Reselected.append (prior : H.Reselected J (s ∘ t) skip)
    (bound : skip ≤ 1) (request : CanSkip skip H.path)
    (i : Instruction) (f : Space N → Space (n + k)) (hs : StrictMono s) :
    SelectedPath t skip
      (ScheduledPreparedPosition.append H.endpoint H.path i f s hs)
      (ScheduledPreparedPosition.append J.endpoint J.path i f id strictMono_id) := by
  refine ⟨append_preserves_leading_selection (E := J.endpoint) prior.path.first, ?_⟩
  erw [drop_leading_selection_append (E := H.endpoint) bound request,
    drop_leading_selection_append (E := J.endpoint) le_rfl (fun _ => prior.path.first)]
  apply List.rel_append
  · apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply prior.path.positions.imp
    intro I K pair
    obtain ⟨W, G, rfl, point, chart, clock, deeper⟩ := pair
    exact ⟨W, G, rfl, point, chart, clock, deeper⟩
  · exact List.Forall₂.cons ⟨C, J, rfl, prior.points, prior.chart, prior.clock,
      selection_full prior.path.first prior.path.positions⟩ List.Forall₂.nil

#print axioms Reselected.append

end ScheduledPreparedChain
end Hilbert16.CleanRoom
