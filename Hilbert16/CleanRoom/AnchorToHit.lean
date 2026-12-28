import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StableComparison
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.TubeComparison
/-! # The three comparisons after the physical correction

Read the independent bounds at the indices of the actual final
anchors. On the smaller ball the old free inputs are unchanged.
In particular the trial variable is still independent, even when
the tube is read after insertion of the solved coordinates.
Source: `05-elimination.tex:319–332,383–400,425–435,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O U W U' W' : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {V : Segment X I E}
  {ρ : ℕ → ℝ} {pw order accuracy trial l l' q d d' : ℕ}
  {idx : Fin q → Fin (d + 1)} {idx' : Fin q → Fin (d' + 1)}

theorem inputsAtAnchor.to_hit (bound : R.inputsAtAnchor V U W ρ pw order accuracy)
    (init : I.Earlier O) (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) :
    R.compareAt V U W ρ pw order accuracy := by
  obtain ⟨old, new, p, proj, retain, lower, close⟩ := bound
  refine ⟨old, new, tail, p, proj, retain, lower, ?_⟩
  exact V.stable_comparison init hk stable start tail
    (U := {x | x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain})
    (f := proj.project ∘ I.inputAt W new)
    (g := J.inputAt U old ∘ p.project) close

theorem trialAtAnchor.to_hit (bound : R.trialAtAnchor V U W ρ pw order accuracy l l' idx idx')
    (init : I.Earlier O) (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) :
    R.compareTrial V U W ρ pw order accuracy l l' idx idx' := by
  obtain ⟨new, p, du, dw, hu, hw, retain, axes, close⟩ := bound
  refine ⟨new, tail, p, du, dw, hu, hw, retain, axes, ?_⟩
  exact V.stable_comparison init hk stable start tail
    (U := {x | x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain})
    (f := W.equations idx' hw) (g := U.equations idx hu ∘ p.project) close

theorem tubeAtAnchor.to_hit (bound : R.tubeAtAnchor V U U' W W' ρ pw trial order accuracy l l' idx idx')
    (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw)
    (before : O.Earlier W) (tail : W'.Earlier E) :
    R.graphTube V U U' W W' ρ pw trial order accuracy l l' idx idx' := by
  obtain ⟨old, lifted, start, p, after, du, dw, hu, hw, hp, ha, axes,
    c, t, K, hc, ht, hK, ev⟩ := bound
  refine ⟨old, lifted, start, tail, p, after, du, dw, hu, hw, hp, ha, axes,
    c / 2, t, K, half_pos hc, ht, hK, ?_⟩
  have tend := (Endpoint.indexAt_strictMono tail).tendsto_atTop
  filter_upwards [tend.eventually ev, V.stable_box hk stable (before.trans lifted) tail hc,
    V.stable_graph_freeze hk stable before lifted tail] with i hi ball freeze
  have clock : ρ (I.indexAt W' start (W'.indexAt E tail i)) = V.hitScale ρ i :=
    congrArg ρ (congrFun (Endpoint.indexAt_trans start tail) i).symm
  dsimp only at hi ⊢
  rw [clock, ← freeze] at hi
  exact fun y hy => hi y (ball hy)

#print axioms inputsAtAnchor.to_hit
#print axioms trialAtAnchor.to_hit
#print axioms tubeAtAnchor.to_hit

end Hilbert16.CleanRoom.LiftRequest
