import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Selecting every earlier prefix with its own clock -/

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


abbrev SelectionProperty (source : RootCertificate P A) :=
  (d : ℕ) → (ℕ → ℕ) → List (ScheduledPreparedPosition source d) →
    List (ScheduledPreparedPosition source d) → Prop

def SelectedWith (earlier : SelectionProperty source) (t : ℕ → ℕ)
    (I J : ScheduledPreparedPosition source N) : Prop :=
  ∃ (B : PacketRegimeWitness (I.before.slots 0).core)
    (H : ScheduledPreparedChain source I.before.oldFree I.before.slots B),
    J = ⟨H.endpoint, I.instruction, I.input, id, strictMono_id⟩ ∧
    B.point = I.before.anchors.point ∘ (I.index ∘ t) ∧
    H.rootMap = I.before.chain.rootMap ∧ H.index = I.before.chain.index ∘ (I.index ∘ t) ∧
    earlier _ (I.index ∘ t) I.before.path H.path

def selectionDepth (source : RootCertificate P A) (skip : ℕ) : ℕ → SelectionProperty source
  | 0 => fun _ _ _ _ => True
  | n+1 => fun _ t ps qs =>
    (qs.map ScheduledPreparedPosition.instruction)[0]? = some .select ∧
    List.Forall₂ (SelectedWith (selectionDepth source skip n) t) (ps.drop skip) (qs.drop 1)

def allSelected (source : RootCertificate P A) (skip : ℕ) : SelectionProperty source :=
  fun d t ps qs => ∀ n, selectionDepth source skip n d t ps qs

/-- Selection applies to the actual calculation before each
position as well as to its map from the last chart.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:254–269,653–673`. -/
theorem selection_full {ps qs : List (ScheduledPreparedPosition source N)}
    (first : (qs.map ScheduledPreparedPosition.instruction)[0]? = some .select)
    (positions : List.Forall₂ (SelectedWith (allSelected source skip) t) (ps.drop skip) (qs.drop 1)) :
    allSelected source skip N t ps qs := by
  intro n
  cases n with
  | zero => exact True.intro
  | succ n =>
    rw [selectionDepth]
    refine ⟨first, positions.imp ?_⟩
    rintro I J ⟨B, H, eq, pts, chart, clock, deeper⟩
    exact ⟨B, H, eq, pts, chart, clock, deeper n⟩

#print axioms selection_full

end ScheduledPreparedPosition

end Hilbert16.CleanRoom
