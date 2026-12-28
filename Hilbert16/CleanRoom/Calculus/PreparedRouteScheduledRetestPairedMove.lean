import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAppendRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthSlots
/-! # A common product through paired changes of ordinary variables -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

theorem Move.ordinary_input_eq {n l k : ℕ} {b : Space n} {c : Space l} (M : Move b c)
    (x : Space (l + k)) : packetOrdinaryInput (n := n) (k := k) (M.input k x) =
      M.ordinary (packetOrdinaryInput x) := by
  cases M with
  | affine b c L => exact funext (affinePacketInput_ordinary b c L x)
  | passive =>
    funext j
    simp [Move.input, Move.ordinary, packetOrdinaryInput, passiveInputProjection, passiveInputIndex,
      passiveOrdinaryProjection, coordinateSelector_apply]
  | «section» =>
    funext j
    simp [Move.input, Move.ordinary, Move.insert, packetOrdinaryInput]
    rfl

namespace ScheduledPreparedRetention

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {l l' : ℕ} {c : Space l} {c' : Space l'} {M : Move E.b c} {N : Move D.b c'}
  (old : Move.ScheduledPreparedMove M E.slots E.anchors)
  (new : Move.ScheduledPreparedMove N D.slots D.anchors)
  (σ : Fin l ↪ Fin l') (base : ∀ i, c' (σ i) = c i)

def afterPairedMove : ScheduledPreparedRetention (E.chain.move M old).endpoint
    (D.chain.move N new).endpoint where
  node := p.node
  free := p.free
  ordinary := σ
  slot := p.slot
  zero := p.zero
  base := base
  original := p.original
  originalFree := p.originalFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

local notation "out" => p.afterPairedMove old new σ base

theorem moved_free (a : ℕ) :
    packetFreeInput (new.regime.point a) = packetFreeInput (D.anchors.point (new.clock a)) := by
  change packetFreeInput (new.along.choose.point a) = _
  rw [new.along.choose_spec]
  exact funext (N.free_sample (D.anchors.point ∘ new.clock) a)

/-- Commuting changes of variables with matched samples preserve
the common real product, including the scale and scalar readings.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269`. -/
theorem matched_move {s : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (prior : p.SameStage (old.clock ∘ s) compare) (hs : StrictMono s)
    (hit : ∀ᶠ a in atTop, (out).project (new.regime.point a) = old.regime.point (s (new.clock a)))
    (commute : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x)) :
    (out).SameStage (s ∘ new.clock) (out).zeroCoefficients := by
  have physical : (out).SameStage (s ∘ new.clock) (fun _ => True) := by
    refine ⟨hs.comp new.strict, hit, new.strict.tendsto_atTop.eventually prior.clock, ?_, fun _ => trivial⟩
    obtain ⟨r, hr, room⟩ := prior.common
    obtain ⟨δ, hδ, ball⟩ := Metric.mem_nhds_iff.mp
      ((Move.ordinary_tendsto N).eventually (ball_mem_nhds D.b hr))
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [new.strict.tendsto_atTop.eventually room] with a ha
    obtain ⟨ε, positive, checks⟩ := ha
    refine ⟨ε, positive, fun x close free => ?_⟩
    have oldOrd : dist (D.field.ordinaryInput (N.input D.k x)) D.b < r :=
      lt_of_eq_of_lt (congrArg (fun v => dist v D.b) (Move.ordinary_input_eq (k := D.k) N x))
        (mem_ball.mp (ball (mem_ball.mpr close)))
    have oldFree : dist (D.field.freeInput (N.input D.k x))
        (D.field.freeInput (D.anchors.point (new.clock a))) < ε := by
      have sameInput : D.field.freeInput (N.input D.k x) = packetFreeInput (n := l') (k := D.k) x := funext (N.free x)
      rw [sameInput]
      change dist (packetFreeInput (n := l') (k := D.k) x) (packetFreeInput (D.anchors.point (new.clock a))) < ε
      rw [← moved_free new a]
      exact free
    obtain ⟨now, before, input, scales, values⟩ := checks (N.input D.k x) oldOrd oldFree
    have hx : x ∈ (new.slots 0).core.realDomain := ((new.pulled 0).2.1 x).mpr now
    have hy : (out).project x ∈ (old.slots 0).core.realDomain := by
      apply ((old.pulled 0).2.1 ((out).project x)).mpr
      rw [← commute x]
      exact before
    refine ⟨hx, hy, input.trans (congrArg E.chain.rootMap.map (commute x)), ?_, ?_⟩
    · intro i
      exact ((new.scalarMap 0).current_scale x hx (p.node i)).trans ((scales i).trans
        ((congrArg (fun z => E.field.scale z i) (commute x)).trans
          ((old.scalarMap 0).current_scale _ hy i).symm))
    · intro i
      have here : x ∈ (new.slots (p.slot i)).core.realDomain := (new.domains (p.slot i)).symm ▸ hx
      have there : (out).project x ∈ (old.slots i).core.realDomain := (old.domains i).symm ▸ hy
      exact ((new.scalarMap (p.slot i)).actual_pullback x here).trans ((values i).trans
        ((congrArg (E.slots i).value (commute x)).trans ((old.scalarMap i).actual_pullback _ there).symm))
  exact ⟨physical.strict, physical.anchors, physical.clock, physical.common, physical.zero_coefficients⟩

/-- The suffix maps at all earlier positions are retained even for
a section whose representative has moved in the ordinary variables.
Its free coordinates remain on the selected slice of the old product.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269,410–435`. -/
theorem chronological_move_of_stage {s : ℕ → ℕ} {compare : SlotComparison source}
    (prior : p.Chronological (old.clock ∘ s) compare)
    (stage : (out).SameStage (s ∘ new.clock) (compare _ _ (out)))
    (insert : p.sameInsertion (out))
    (instruction : p.step M.instruction N.instruction)
    (commute : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x)) :
    (out).Chronological (s ∘ new.clock) compare := by
  refine p.chronological_append_in_room (out) (M.input E.k) (N.input D.k)
    old.strict new.strict prior stage insert M.instruction N.instruction rfl rfl instruction
    (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => Eventually.of_forall commute)
    (Eventually.of_forall fun _ => (N.analytic _).continuousAt) ?_ ?_
  · have limit := N.ordinary_tendsto.comp new.regime.ordinary_converges
    exact limit.congr fun a => (N.ordinary_input_eq (new.regime.point a)).symm
  · exact Eventually.of_forall fun a =>
      (funext (N.free (new.regime.point a))).trans (moved_free new a)

/-- The passive coordinates in the two preceding and following charts
have identical initial values. The actual choice of a further clock
for the refined move is allowed to depend on the retained samples.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:254–269,387–400`. -/
theorem replayAt_move {R S : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention R S)
    {u v w : ℕ → ℕ} (hv : StrictMono v) (hw : StrictMono w)
    (ins : p.sameInsertion g)
    (prior : p.Chronological (old.clock ∘ (v ∘ w)) (fun _ _ h => h.zeroCoefficients))
    (keep : p.KeepsAddedAt S (u ∘ w) (old.clock ∘ v ∘ w))
    (insert : p.sameInsertion (out))
    (instruction : p.step M.instruction N.instruction)
    (commute : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x))
    (hit : ∀ a, (out).project (new.regime.point a) = old.regime.point (v (w (new.clock a))))
    (passive : ∀ a (i : Fin l') (j : Fin D.n), i.val = j.val → i.val < D.n - E.n →
      new.regime.point a (Fin.castAdd D.k i) = D.anchors.point (new.clock a) (Fin.castAdd D.k j)) :
    g.ReplayAt (E.chain.move M old).endpoint u v := by
  have matched := p.matched_move old new σ base prior.1 (hv.comp hw) (Eventually.of_forall hit) commute
  have whole := p.chronological_move_of_stage old new σ base prior matched insert instruction commute
  refine ⟨_, (out), w ∘ new.clock, hw.comp new.strict, ins.change insert,
    whole, hit, ⟨keep.1.1, fun q h fixed => keep.1.2 (new.clock ∘ q) h fixed⟩, fun a => ⟨(keep.2 (new.clock a)).1, ?_, ?_⟩⟩
  · intro i j eq fresh
    have small : i.val < D.n - E.n := lt_of_lt_of_eq fresh insert.2.2.2
    let l₀ : Fin D.n := ⟨i.val, lt_of_lt_of_le small (Nat.sub_le _ _)⟩
    exact (passive a i l₀ rfl small).trans ((keep.2 (new.clock a)).2.1 l₀ j eq small)
  · intro i j eq fresh
    exact (congrFun (moved_free new a) i).trans ((keep.2 (new.clock a)).2.2 i j eq fresh)

#print axioms Move.ordinary_input_eq
#print axioms moved_free
#print axioms matched_move
#print axioms chronological_move_of_stage
#print axioms replayAt_move

end ScheduledPreparedRetention
end Hilbert16.CleanRoom
