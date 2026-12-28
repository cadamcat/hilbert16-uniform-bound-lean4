import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestNarrow
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
/-! # The matched narrowing in the actual chronology -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace ScheduledPreparedPosition

variable {E : ScheduledPreparedEndpoint source} {N : ℕ} {instruction : Instruction}
  {input : Space N → Space (E.n + E.k)} {clock : ℕ → ℕ} {strict : StrictMono clock}

/-- Appending the actual suffix preserves a selected first cofinal step.
Source: `05-elimination.tex:43–48,256–262`. -/
theorem append_preserves_leading_selection (selected : E.instructions[0]? = some .select) :
    ((append E E.path instruction input clock strict).map ScheduledPreparedPosition.instruction)[0]? = some .select := by
  cases path : E.path with
  | nil => simp [ScheduledPreparedEndpoint.instructions, path] at selected
  | cons p tail =>
    simpa [ScheduledPreparedEndpoint.instructions, append, path] using selected

theorem drop_leading_selection_append {skip : ℕ} (bound : skip ≤ 1)
    (selected : skip = 1 → E.instructions[0]? = some .select) :
    (append E E.path instruction input clock strict).drop skip =
      (E.path.drop skip).map (fun p => ⟨p.before, p.instruction, p.input ∘ input,
        p.index ∘ clock, p.strict.comp strict⟩) ++ [⟨E, instruction, input, clock, strict⟩] := by
  have either : skip = 0 ∨ skip = 1 := by omega
  rcases either with rfl | rfl
  · simp [append]
  · have first := selected rfl
    cases path : E.path with
    | nil => simp [ScheduledPreparedEndpoint.instructions, path] at first
    | cons p tail => simp [append, path]

end ScheduledPreparedPosition

namespace ScheduledPreparedRetention

variable {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {U : Set (Space E.n)} {W : Set (Space E.k)} {U' : Set (Space D.n)} {W' : Set (Space D.k)}
  (oldCut : PreparedCut E.slots E.anchors U W) (newCut : PreparedCut D.slots D.anchors U' W')

private theorem forall₂_snoc {X V : Type*} {rel : X → V → Prop}
    {xs : List X} {ys : List V} {x : X} {y : V}
    (each : List.Forall₂ rel xs ys) (last : rel x y) :
    List.Forall₂ rel (xs ++ [x]) (ys ++ [y]) := by
  induction each with
  | nil => exact List.Forall₂.cons last List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- The synchronized cut appends a genuine matched position. Its
coordinate map and reference clock keep every preceding receipt.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:43–48,254–269`. -/
theorem chronological_narrow_of_stage {sub : ℕ → ℕ} {compare : SlotComparison source}
    (same : p.Chronological sub compare) (ordinary : MapsTo (fun t => t ∘ p.ordinary) U' U)
    (free : MapsTo (fun x => x ∘ p.free) W' W)
    (matched : let out := p.narrow oldCut newCut
      out.SameStage sub (compare _ _ out)) :
    (p.narrow oldCut newCut).Chronological sub compare := by
  let oldStep := fun x : ScheduledPreparedPosition source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ id, x.strict.comp strictMono_id⟩ :
      ScheduledPreparedPosition source (E.n + E.k))
  let newStep := fun x : ScheduledPreparedPosition source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ id, x.strict.comp strictMono_id⟩ :
      ScheduledPreparedPosition source (D.n + D.k))
  obtain ⟨skip, bound, selected, matchedSteps⟩ := same.2.2
  refine ⟨matched, same.2.1, skip, bound, ?_, ?_⟩
  · intro hs
    exact ScheduledPreparedPosition.append_preserves_leading_selection (selected hs)
  · change List.Forall₂ _ (E.path.map oldStep ++ [⟨E, .narrow U W, id, id, strictMono_id⟩])
      ((ScheduledPreparedPosition.append D D.path (.narrow U' W') id id strictMono_id).drop skip)
    rw [ScheduledPreparedPosition.drop_leading_selection_append bound selected]
    apply forall₂_snoc
    · exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr matchedSteps)
    · refine ⟨p, sub, same.1, ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩, ?_, ?_, same.earlier, ?_⟩
      · right; right; right; right; right; left
        exact ⟨U, W, U', W', rfl, rfl, ordinary, free⟩
      · exact Eventually.of_forall fun _ => rfl
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl

/-- Matched cuts retain the original arrays and the literal
position chronology. Source: `04-calculus.tex:1121–1133`. -/
theorem chronological_narrow {sub : ℕ → ℕ} (same : p.Chronological sub)
    (ordinary : MapsTo (fun t => t ∘ p.ordinary) U' U)
    (free : MapsTo (fun x => x ∘ p.free) W' W) :
    (p.narrow oldCut newCut).Chronological sub := by
  exact p.chronological_narrow_of_stage oldCut newCut same ordinary free
    (p.sameStage_narrow oldCut newCut same.1 ordinary free)

#print axioms chronological_narrow

/-- The selected preimage cut appends to the recipe with the same
positive limiting germs and exact retained anchors.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:43–48,256–262`. -/
theorem reach_retested_narrow_chronological_zero {sub : ℕ → ℕ}
    (same : p.Chronological sub (fun _ _ g => g.zeroCoefficients))
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a)) :
    ∃ (V : Set (Space D.n)) (S : Set (Space D.k)) (cut : PreparedCut D.slots D.anchors V S),
      let out := p.narrow oldCut cut
      p.sameInsertion out ∧ out.Chronological sub (fun _ _ g => g.zeroCoefficients) := by
  obtain ⟨V, S, cut, ordinary, free, stage, names⟩ :=
    p.exists_narrow_retest oldCut same.1 same.2.1 hit
  exact ⟨V, S, cut, names, p.chronological_narrow_of_stage oldCut cut same ordinary free stage⟩

#print axioms reach_retested_narrow_chronological_zero

end ScheduledPreparedRetention

end Hilbert16.CleanRoom
