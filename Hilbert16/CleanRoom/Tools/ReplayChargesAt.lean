import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.ReplayInventoryModerate
import Hilbert16.CleanRoom.Tools.ReplayedMemberStaged
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.Retest.PrefixSupport
/-! # The charges of a staged raised replay at the hits of a later chart

A staged replay of a continuation without restrictions, whose running
comparisons have the insertion of the final comparison and are closed through
their stage before every staged operation once the start comparison is, pairs
every operation of the block with that of the replay. The charges of the block
are moderate at its hits; where the retained scales of a later chart, read on
the node map, are those of the block at matched anchors, every factor of the
replay is moderate there, in the scale of the block along the matching.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–83,118–131,233–289,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A change other than a restriction has no restriction among its operations. -/
theorem Change.instructions_not_restrict {m k : ℕ} (c : Change m k) (hc : ∀ l, c ≠ .restrict l) :
    ∀ i ∈ c.instructions, ∀ l, i ≠ Instruction.restrict l := by
  intro i hi l
  rintro rfl
  cases c <;> simp_all [Change.instructions, Replacement.thickness, Replacement.regular, Replacement.withFresh,
    Replacement.system, Replacement.promotion]

/-- The paired operations of a staged replay of a continuation without
restrictions, with the node map of the start comparison, closed before every
staged operation. -/
theorem Retention.StagedTrace.replay_positions {flag : Retention.StoreFlag} {X J I' J₁ K : Endpoint source} (R : Segment X J I')
    (G : Segment X J₁ K) {p : Retention J J₁} {out : Retention I' K} {c : ℕ → ℕ} {js : List Instruction}
    (trace : p.StagedTrace (fun strict => p.ClosedThrough c strict) out (I'.instructions.drop J.path.length) js)
    (instr : G.changes.flatMap Change.instructions = js) (passive : out.Passive) (noR : R.noRestriction)
    (same : out.sameInsertion p) (closed : ∃ strict, p.ClosedThrough c strict) :
    ∀ (t : ℕ) (x y : Instruction), (I'.instructions.drop J.path.length)[t]? = some x →
      (K.instructions.drop J₁.path.length)[t]? = some y →
      ∃ (U W : Endpoint source) (g : Retention U W), U = I'.atStep (J.path.length + t) ∧
        W = K.atStep (J₁.path.length + t) ∧ HEq g.node p.node ∧ g.step x y ∧
        (x.Staged → ∃ (s : ℕ → ℕ) (strict : Bool), g.ClosedThrough s strict) := by
  have hjs : K.instructions.drop J₁.path.length = js := by
    rw [← G.expands, ← show J₁.instructions.length = J₁.path.length from List.length_map _, List.drop_left,
      instr]
  have noI : ∀ i ∈ I'.instructions.drop J.path.length, ∀ l, i ≠ .restrict l := by
    intro i hi l
    rw [← R.expands, ← show J.instructions.length = J.path.length from List.length_map _, List.drop_left] at hi
    obtain ⟨d, hd, hid⟩ := List.mem_flatMap.mp hi
    exact d.instructions_not_restrict (fun l' e => noR l' (e ▸ hd)) i hid l
  intro t x y hx hy
  rw [hjs] at hy
  obtain ⟨U, W, g, hU, hW, ins, step, st⟩ := trace.step_at passive noI t x y hx hy
  refine ⟨U, W, g, hU, hW, ins.1.trans same.1.symm, step, fun hs => ?_⟩
  obtain ⟨strict, h⟩ := closed
  obtain ⟨s, hs'⟩ := (st hs).2.2 strict h
  exact ⟨s, strict, hs'⟩

namespace Segment

/-- The factors of a raised replay are moderate at the hits of a later chart
whose retained scales on the node map are those of the block at matched
anchors, in the scale of the block along the matching. -/
theorem replay_charges_at {X I V J K Z : Endpoint source} (B : Segment X I V) (C : Segment X J K)
    (p : Retention I J) {e δ : ℕ}
    (pairs : List.Forall₂ (RaisedReplay source e δ p.free) B.changes C.changes)
    (positions : ∀ (t : ℕ) (x y : Instruction), (V.instructions.drop I.path.length)[t]? = some x →
      (K.instructions.drop J.path.length)[t]? = some y →
      ∃ (U W : Endpoint source) (g : Retention U W), U = V.atStep (I.path.length + t) ∧
        W = K.atStep (J.path.length + t) ∧ HEq g.node p.node ∧ g.step x y ∧
        (x.Staged → ∃ (s : ℕ → ℕ) (strict : Bool), g.ClosedThrough s strict))
    (Q : Segment X J Z) {ρ : ℕ → ℝ} (charged : B.chargesAtHits ρ) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop)
    (scales : ∀ᶠ a in atTop, ∀ i, J.field.scale (Q.atStart (Z.anchors.point a)) (p.node i) =
      I.field.scale (B.atStart (V.anchors.point (σ a))) i) :
    ∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
      Factors.moderate γ (fun a => J.field.scale (Q.atStart (Z.anchors.point a))) (B.hitScale ρ ∘ σ) :=
  B.replay_inventory_moderate C p pairs positions Q fun ν hν =>
    (charged ν hν).transport p.node hσ scales

end Segment

#print axioms Change.instructions_not_restrict
#print axioms Retention.StagedTrace.replay_positions
#print axioms Segment.replay_charges_at

end Hilbert16.CleanRoom
