import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestNarrowChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPairedStore
/-! # Retaining inserted samples through restrictions and positive stores -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D R S : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention R S)
  {u v : ℕ → ℕ}

/-- Intersect the actual room with the retained preimage of the old
cut. The selected anchors are unchanged on both sides.
Source: `04-calculus.tex:223–241,1121–1133`. -/
theorem replayAt_narrow {U : Set (Space E.n)} {W : Set (Space E.k)}
    (cut : PreparedCut E.slots E.anchors U W)
    (prior : g.ReplayAt E u v) : g.ReplayAt (E.narrowTo U W cut) u v := by
  obtain ⟨D, p, w, hw, ins, paired, hit, keep⟩ := prior
  obtain ⟨U', W', new, next, whole⟩ :=
    p.reach_retested_narrow_chronological_zero cut paired hit
  exact ⟨D.narrowTo U' W' new, p.narrow cut new, w, hw, ins.change next, whole, hit, keep⟩

/-- A positive reading on the retested chart uses a further tail of
the prescribed matching. The two stored results occupy the appended
positions. Source: `04-calculus.tex:191–241,1121–1135`. -/
theorem replayAt_store (formation : Route.ScheduledPreparedFormationOn source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) (valid : Stage.wellFormed E.slots E.anchors f)
    (old : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
    (positive : (old.next.fields old.slot).Positive)
    (prior : g.ReplayAt E u (old.storedMap.subsequence ∘ v)) :
    g.ReplayAt (E.chain.absorb f valid old positive).endpoint u v := by
  obtain ⟨D, p, w, hw, ins, paired, hit, keep⟩ := prior
  have before : p.Chronological (old.storedMap.subsequence ∘ (v ∘ w))
      (fun _ _ h => h.zeroCoefficients) := paired
  obtain ⟨new, pos', next, whole⟩ :=
    p.reach_retested_store_chronological_zero f valid old positive before formation
  let out := p.afterPairedStores f valid old positive (before.1.admissible f valid) new pos'
  let s := new.storedMap.subsequence
  refine ⟨_, out, w ∘ s, hw.comp new.storedMap.strictMono, ins.change next, whole, ?_,
    ⟨keep.1.1, fun q h fixed => keep.1.2 (s ∘ q) h fixed⟩, ?_⟩
  · intro a
    change p.project (new.storedMap.anchors.point a) = old.storedMap.anchors.point (v (w (s a)))
    have eq : new.storedMap.anchors.point a = D.anchors.point (s a) := new.storedMap.exact_hit a
    rw [eq]
    exact (hit (s a)).trans (old.storedMap.exact_hit (v (w (s a)))).symm
  · intro a
    have eq : new.storedMap.anchors.point a = D.anchors.point (s a) := new.storedMap.exact_hit a
    refine ⟨(keep.2 (s a)).1, ?_, ?_⟩
    · intro i j same fresh
      change new.storedMap.anchors.point a (Fin.castAdd D.k i) = _
      rw [eq]
      exact (keep.2 (s a)).2.1 i j same fresh
    · intro i j same fresh
      change new.storedMap.anchors.point a (Fin.natAdd D.n i) = _
      rw [eq]
      exact (keep.2 (s a)).2.2 i j same fresh

end Hilbert16.CleanRoom.ScheduledPreparedRetention
