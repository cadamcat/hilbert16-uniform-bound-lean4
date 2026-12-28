import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogRoom
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReverseTracking
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
/-! # The reverse Taylor error along ordinary variations

Use the positive ambient expression before substitution. At
transported points only the actual transverse coordinate must
be bounded by the current width. Every free input stays fixed
in the Taylor variable.
Source: `05-elimination.tex:264–281,439–474`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k accuracy depth : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E : Endpoint source}
  {w : ℕ → ℝ} (h : I.Earlier E)

theorem ordinary_reverse (f : PacketFormula (I.d + 1) I.n I.m I.k)
    (ok : (I.history.packet f).isSome) (pos : ((I.history.packet f).get ok).Positive)
    (j : Fin I.n) (center : I.b j = 0)
    (lim : Tendsto w atTop (𝓝 0)) (positive : ∀ᶠ i in atTop, 0 < w i)
    (size : ∃ K : ℝ, ∀ᶠ i in atTop, |I.inputAt E h (E.anchors.point i) (Fin.castAdd I.k j)| ≤ K * w i)
    (hd : accuracy < depth) :
    ∀ᶠ i in atTop,
      let x := I.inputAt E h (E.anchors.point i)
      let t := Fin.castAdd I.k j
      |reverseTaylor t depth (I.history.value f) x - I.history.value f (transverseCenter t x)| ≤
        w i ^ accuracy := by
  let u := I.inputAt E h ∘ E.anchors.point
  have room : RoomIn u w 1 (frozenSlice id u) I.field.core.realDomain :=
    ⟨1, one_pos, h.ordinaryBall_inside lim 1⟩
  have units := positive.and (lim.eventually (ge_mem_nhds one_pos))
  have sub := RoomIn.of_restriction_tracking (I.history.packet_result f (Option.some_get ok).symm).1
    I.anchors h.tracks_anchors room (units.mono fun _ hi => ⟨hi.1.le, hi.2⟩)
  have near := I.history.reverse_tracking f ok pos j center depth 0 (accuracy + 1) 1 le_rfl
    (by omega) (by omega) h.tracks_anchors le_rfl lim units _ sub (by simpa only [pow_one, Function.comp_apply] using size)
  rw [I.history.reverse_value] at near
  obtain ⟨c, K, hc, _, ev⟩ := near
  have small := lim.const_mul K
  rw [mul_zero] at small
  filter_upwards [ev, positive, small.eventually (ge_mem_nhds one_pos)] with i hi hp hs
  have mem : u i ∈ region u w 1 (frozenSlice id u) c i :=
    ⟨mem_ball_self (mul_pos hc (pow_pos hp _)), frozenSlice_anchor _ _ _⟩
  have zero := (hi _ mem).2.2 0 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_succ' (w i) accuracy, ← mul_assoc] at zero
  exact zero.trans (mul_le_of_le_one_left (pow_nonneg hp.le _) hs)

#print axioms ordinary_reverse

end Hilbert16.CleanRoom.Endpoint.Earlier
