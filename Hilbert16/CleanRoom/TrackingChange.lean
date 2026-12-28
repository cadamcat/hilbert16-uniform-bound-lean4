import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.TrackedRegime
/-! # Tracking through changes of the reference sequence

The free displacements of two successive tracking sequences add.
Consequently corrections tending to zero can be made or undone on the
reference sequence without moving the evaluation points. For ordinary
changes, the input map preserves tracking in the reverse direction.
Source: `05-elimination.tex:138–155,254–262,387–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n k : ℕ} {a t y : ℕ → Space (n + k)} {b : Space n} {s u : ℕ → ℕ}

theorem Tracks.trans (h : Tracks a b t s) (g : Tracks t b y u) :
    Tracks a b y (s ∘ u) := by
  refine ⟨h.1.comp g.1, g.2.1, fun ε hε => ?_⟩
  filter_upwards [g.2.2 _ (half_pos hε), g.1.eventually (h.2.2 _ (half_pos hε))] with i hy ht j
  exact lt_of_le_of_lt (abs_sub_le _ (t (u i) (Fin.natAdd n j)) _)
    ((add_lt_add (hy j) (ht j)).trans_eq (add_halves ε))

/-- The selected sequence tracks the original anchors exactly when it
tracks their vanishing adjustment. -/
theorem Tracks.adjust_iff {a' : ℕ → Space (n + k)} (small : Tendsto (fun i => a' i - a i) atTop (𝓝 0))
    (conv : Tendsto (fun i j => a i (Fin.castAdd k j)) atTop (𝓝 b))
    (conv' : Tendsto (fun i j => a' i (Fin.castAdd k j)) atTop (𝓝 b)) :
    Tracks a' b t s ↔ Tracks a b t s := by
  have fwd : Tracks a b a' id := by
    refine ⟨tendsto_id, conv', fun ε hε => ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp small ε hε] with i hi j
    have d := lt_of_le_of_lt (dist_le_pi_dist (a' i - a i) 0 (Fin.natAdd n j)) hi
    simpa only [Real.dist_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, id_eq] using d
  have rev : Tracks a' b a id := by
    refine ⟨tendsto_id, conv, fun ε hε => ?_⟩
    filter_upwards [fwd.2.2 ε hε] with i hi j
    rw [abs_sub_comm]
    exact hi j
  exact ⟨fun h => fwd.trans h, fun h => rev.trans h⟩

/-- Tracking a subsequence gives tracking at the composite indices. -/
theorem Tracks.of_subsequence (hs : Tendsto s atTop atTop) (h : Tracks (a ∘ s) b t u) :
    Tracks a b t (s ∘ u) := ⟨hs.comp h.1, h.2⟩

theorem Tracks.move_input {l : ℕ} {c : Space l} (M : Move b c) {t' : ℕ → Space (l + k)}
    (h : Tracks (M.sample k a) c t' s) : Tracks a b (M.input k ∘ t') s := by
  refine ⟨h.1, ?_, ?_⟩
  · cases M with
    | affine b c L =>
      have lim := (affineOrdinaryMap_analytic b c L c).continuousAt.tendsto.comp h.2.1
      rw [affineOrdinaryMap_base] at lim
      simpa only [Move.input, affinePacketInput_ordinary, Function.comp_def] using lim
    | @passive n q b r v hv =>
      refine tendsto_pi_nhds.mpr fun j => ?_
      simpa only [Function.comp_apply, Move.input, passiveInputProjection, coordinateSelector_apply,
        passiveInputIndex, Fin.addCases_left, Fin.append_left] using
        tendsto_pi_nhds.mp h.2.1 (Fin.castAdd q j)
    | «section» n =>
      refine tendsto_pi_nhds.mpr fun j => ?_
      induction j using Fin.lastCases with
      | last => simp only [Function.comp_apply, Move.input, Move.insert, Fin.append_left,
          Fin.snoc_last, Pi.zero_apply]; exact tendsto_const_nhds
      | cast j =>
        simpa only [Function.comp_apply, Move.input, Move.insert, Fin.append_left,
          Fin.snoc_castSucc, Pi.zero_apply] using tendsto_pi_nhds.mp h.2.1 j
  · intro ε hε
    filter_upwards [h.2.2 ε hε] with i hi j
    simpa only [Function.comp_apply, Move.input_free, Move.free_sample] using hi j

/-- An adjustment of the center anchors changes no slot or domain. -/
theorem SlotsTrack.adjust {TU : Type} {MU dU : ℕ} {GU : FlagSignature MU k}
    {YU : Fin (dU + 1) → RealPacketField TU GU n b}
    {BU BU' : PacketRegimeWitness (YU 0).core}
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    {σ : Fin n → Fin NW} {τF : Fin k → Fin KW} {k₁ : ℕ} {freeW : Fin k₁ → Fin KW}
    {ρ : ℕ → ℝ} {power budget r : ℕ} {γs : Fin r → Space MU}
    (h : SlotsTrack YU BU YW BW σ τF freeW ρ s power budget γs)
    (small : Tendsto (fun i => BU'.point i - BU.point i) atTop (𝓝 0)) :
    SlotsTrack YU BU' YW BW σ τF freeW ρ s power budget γs := by
  obtain ⟨τB, τM, tr, rest⟩ := h
  exact ⟨τB, τM, (Tracks.adjust_iff small BU.ordinary_converges BU'.ordinary_converges).mpr tr, rest⟩

#print axioms Tracks.trans
#print axioms Tracks.adjust_iff
#print axioms Tracks.of_subsequence
#print axioms Tracks.move_input
#print axioms SlotsTrack.adjust

end Hilbert16.CleanRoom
