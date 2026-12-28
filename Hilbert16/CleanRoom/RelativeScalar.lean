import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionBound
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableScalar
/-! # The relative comparison of a scalar multiplier at the selected hit

The fixed ordinary neighborhood uses the actual transverse
width of each point. On the independent ball the same formula
is differentiated after freezing the retained inputs. Both
estimates persist when the final hit moves.
Source: `05-elimination.tex:295–317,383–400,425–435,451–462,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O W U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {hk : I.k = O.k}
  {p : CommonInputs U W R.mode.fresh} {old : Space (U.n + U.k) → ℝ} {ν : Space W.m}
  {G : PacketFormula (W.d + 1) W.n W.m W.k}

def ordinaryRelative (R : LiftRequest X I L) (h : I.Earlier W)
    (p : CommonInputs U W R.mode.fresh) (accuracy : ℕ)
    (old : Space (U.n + U.k) → ℝ) (ν : Space W.m)
    (G : PacketFormula (W.d + 1) W.n W.m W.k) : Prop :=
  ∃ r ε K : ℝ, 0 < r ∧ 0 < ε ∧ 0 < K ∧
  ∀ᶠ i in atTop, ∀ x : Space (W.n + W.k), dist (W.field.ordinaryInput x) W.b < r →
    W.field.freeInput x = W.field.freeInput (W.anchors.point i) →
    let y := I.inputAt W h x
    let width := R.width.current I y ^ R.mode.power
    let correction := W.history.value G x
    let ideal := old (p.project x) / W.history.value (.monomial ν) x
    x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
    y ∈ I.field.core.realDomain ∧ 0 < width ∧ ε ≤ |correction| ∧ |correction| ≤ K ∧
    |correction - ideal| ≤ K * width ^ accuracy

set_option maxHeartbeats 1200000 in
theorem relative_of_comparison (init : I.Earlier O)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) (dim : I.k = W.k)
    (ordinary : R.ordinaryRelative (init.trans start) p accuracy old ν G)
    {δ : ℝ} (hd : 0 < δ)
    (room : RoomIn W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw
      (frozenSlice (fun j => Fin.cast dim (V.retention.free j)) W.anchors.point)
      ((W.field.core.realDomain ∩ (p.project ⁻¹' U.field.core.realDomain)) ∩
        {x | δ ≤ |W.history.value G x|}))
    (close : NearIn W.anchors.point (ρ ∘ I.indexAt W (init.trans start)) pw
      (frozenSlice (fun j => Fin.cast dim (V.retention.free j)) W.anchors.point)
      order accuracy (fun _ => W.history.value G)
      (fun _ x => old (p.project x) / W.history.value (.monomial ν) x))
    (units : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W (init.trans start)) i) :
    R.relative V p ρ pw order accuracy old ν G := by
  obtain ⟨s, ε, K, hs, he, hK, near⟩ := ordinary
  obtain ⟨c, M, hc, hM, far⟩ := V.stable_scalar init stable start tail dim room close units
  refine ⟨init.trans start, tail, s, min ε δ, max K M, hs, lt_min he hd,
    hK.trans_le (le_max_left _ _), ?_, c, hc, ?_⟩
  · filter_upwards [near] with i hi x hx fixed
    obtain ⟨here, there, inside, pos, low, high, error⟩ := hi x hx fixed
    exact ⟨here, there, inside, pos, (min_le_left _ _).trans low, high.trans (le_max_left _ _),
      error.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg pos.le _))⟩
  · have clock : V.hitScale ρ = (ρ ∘ I.indexAt W (init.trans start)) ∘ W.indexAt E tail :=
      congrArg (fun s => ρ ∘ s) (Endpoint.indexAt_trans (init.trans start) tail)
    have nonneg : ∀ᶠ i in atTop, 0 ≤ V.hitScale ρ i := by
      rw [clock]
      exact (Endpoint.indexAt_strictMono tail).tendsto_atTop.eventually units
    filter_upwards [far, nonneg] with i hi hp x hx
    obtain ⟨⟨⟨here, there⟩, low⟩, bound⟩ := hi x hx
    exact ⟨here, there, Real.exp_pos _, (min_le_right _ _).trans low,
      fun l hl => (bound l hl).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hp _))⟩

#print axioms relative_of_comparison

end Hilbert16.CleanRoom.LiftRequest
