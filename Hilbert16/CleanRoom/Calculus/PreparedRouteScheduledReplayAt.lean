import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestReselection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedCopy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # A retested calculation at prescribed physical indices -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D R S : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  (g : ScheduledPreparedRetention R S) {u v : ℕ → ℕ}

/-- The initial chart is unchanged. The extra ordinary parameters and free inputs have the values
they had at the retested initial chart on this same clock. On every
further selection, fixation of the free coordinates in both histories
implies fixation in the replayed history.
Source: `04-calculus.tex:1121–1137`; `05-elimination.tex:254–269`. -/
def KeepsAddedAt (S : ScheduledPreparedEndpoint source) (u v : ℕ → ℕ) : Prop :=
  (D.chain.initial = S.chain.initial ∧
    ∀ q, S.chain.FixedFreeAlong (u ∘ q) → E.chain.FixedFreeAlong (v ∘ q) → D.chain.FixedFreeAlong q) ∧
  ∀ a, D.chain.index a = S.chain.index (u a) ∧
    (∀ (i : Fin D.n) (j : Fin S.n), i.val = j.val → i.val < D.n - E.n →
      D.anchors.point a (Fin.castAdd D.k i) = S.anchors.point (u a) (Fin.castAdd S.k j)) ∧
    ∀ (i : Fin D.k) (j : Fin S.k), i.val = j.val → i ∉ range p.free →
      D.anchors.point a (Fin.natAdd D.n i) = S.anchors.point (u a) (Fin.natAdd S.n j)

/-- Prescribe the old anchor clock and the initial retest clock
together. One further selection serves the entire finite history.
Source: `04-calculus.tex:1121–1137`; `05-elimination.tex:254–269,387–400`. -/
def ReplayAt (E : ScheduledPreparedEndpoint source) (u v : ℕ → ℕ) : Prop :=
  ∃ (D : ScheduledPreparedEndpoint source) (p : ScheduledPreparedRetention E D) (w : ℕ → ℕ),
    StrictMono w ∧ p.sameInsertion g ∧
      p.Chronological (v ∘ w) (fun _ _ h => h.zeroCoefficients) ∧
      (∀ a, p.project (D.anchors.point a) = E.anchors.point (v (w a))) ∧ p.KeepsAddedAt S (u ∘ w) (v ∘ w)

theorem sameInsertion.change {E' D' : ScheduledPreparedEndpoint source}
    {p : ScheduledPreparedRetention E D} {g : ScheduledPreparedRetention R S}
    {q : ScheduledPreparedRetention E' D'} (old : p.sameInsertion g) (new : p.sameInsertion q) :
    q.sameInsertion g :=
  ⟨old.1.trans new.1.symm, old.2.1.trans new.2.1.symm, old.2.2.1, old.2.2.2.trans new.2.2.2.symm⟩

theorem Passive.fresh {p : ScheduledPreparedRetention E D} (passive : p.Passive)
    {i : Fin D.n} (small : i.val < D.n - E.n) : i ∉ range p.ordinary := by
  rintro ⟨j, rfl⟩
  rw [passive.1] at small
  omega

/-- Use a tail at the initial position of the refined calculation to
turn the eventual projection into a literal hit. The old recipe is
unchanged. Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:254–269`. -/
theorem replayAt_of_chronological {w : ℕ → ℕ} (hw : StrictMono w)
    (ins : p.sameInsertion g)
    (paired : p.Chronological (v ∘ w) (fun _ _ h => h.zeroCoefficients))
    (keep : p.KeepsAddedAt S (u ∘ w) (v ∘ w)) : g.ReplayAt E u v := by
  obtain ⟨N, C, J, chart, points, clock, init, fixFree, whole, hit⟩ :=
    p.reselect_literal paired stable_zero strictMono_id
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  refine ⟨J.endpoint, p.selectedCopy J chart, w ∘ t, hw.comp ht,
    ⟨ins.1, ins.2.1, ins.2.2.1, ins.2.2.2⟩, whole, fun a => (hit a).1, ⟨init.trans keep.1.1,
      fun q h fixed => fixFree q (keep.1.2 (t ∘ q) h fixed)⟩, ?_⟩
  intro a
  refine ⟨(congrFun clock a).trans (keep.2 (t a)).1, ?_, ?_⟩
  · intro i j eq fresh
    change C.point a (Fin.castAdd D.k i) = _
    rw [points]
    exact (keep.2 (t a)).2.1 i j eq fresh
  · intro i j eq fresh
    change C.point a (Fin.natAdd D.n i) = _
    rw [points]
    exact (keep.2 (t a)).2.2 i j eq fresh

/-- At the retested initial chart the two physical clocks determine
the required subsequences. The inserted inputs are precisely the
primitive ones. Source: `04-calculus.tex:1121–1125`. -/
theorem replayAt_start {s : ℕ → ℕ} {compare : SlotComparison source}
    (prior : g.Chronological s compare) (hu : StrictMono u)
    (tick : ∀ a, S.chain.index (u a) = R.chain.index (v a)) :
    g.ReplayAt R u v := by
  have zero : g.Chronological s (fun _ _ h => h.zeroCoefficients) :=
    prior.of_stage_comparison fun _ _ _ _ stage => stage.zero_coefficients
  obtain ⟨N, C, J, chart, points, clock, init, fixFree, whole, hit⟩ := g.reselect_literal zero stable_zero hu
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have align : s ∘ (fun a => u (a + N)) = v ∘ t := by
    funext a
    apply R.chain.strict.injective
    exact (hit a).2.symm.trans ((congrFun clock a).trans (tick (t a)))
  rw [align] at whole
  refine ⟨J.endpoint, g.selectedCopy J chart, t, ht, ⟨HEq.rfl, HEq.rfl, prior.2.1, rfl⟩,
    whole, ?_, ⟨init, fun q h _ => fixFree q h⟩, ?_⟩
  · exact fun a => (hit a).1.trans (congrArg R.anchors.point (congrFun align a))
  · intro a
    refine ⟨congrFun clock a, ?_, ?_⟩
    · intro i j eq _
      change C.point a (Fin.castAdd S.k i) = _
      rw [points, show i = j from Fin.ext eq]
      rfl
    · intro i j eq _
      change C.point a (Fin.natAdd S.n i) = _
      rw [points, show i = j from Fin.ext eq]
      rfl

/-- Pull a prescribed selection back before the new step, and match
the old selection by the identity selection on the refined side.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:254–269`. -/
theorem replayAt_select {s : ℕ → ℕ} (hs : StrictMono s) (hv : StrictMono v)
    (prior : g.ReplayAt E u (s ∘ v)) : g.ReplayAt (E.selectAnchors s hs) u v := by
  obtain ⟨D, p, w, hw, ins, paired, hit, keep⟩ := prior
  obtain ⟨next, whole⟩ := p.reach_retested_selection_chronological_zero hs (hv.comp hw) paired
  exact ⟨D.selectAnchors id strictMono_id, p.selectAnchors hs strictMono_id,
    w, hw, ins.change next, whole, hit, keep⟩

#print axioms replayAt_of_chronological
#print axioms replayAt_start
#print axioms replayAt_select

end Hilbert16.CleanRoom.ScheduledPreparedRetention
