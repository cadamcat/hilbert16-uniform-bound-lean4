import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledScaleWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.RawLogarithms
/-! # Nested good contours and later cuts

Work on one analytic correction of each scale. Its restriction to
an earlier level or a later left cut has the same values. A point
of the next level outside the preceding open wedge is in the new
band, even on the previous good contour.
Source: `03-separation.tex:115–147,270–294,435–481`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p q : Fin m}
  {a x : ℝ} {S : ℂ → ℂ} {z : ℂ} {s : Bool}

theorem good_mono (T : PacketTest F n b R) (s : Bool) {u : ℝ}
    (past : T.geometry.commonStart < u) (le : q ≤ p) :
    (T.geometry.room s q).good u ≤ (T.geometry.room s p).good u := by
  rcases eq_or_lt_of_le le with rfl|earlier
  · exact le_rfl
  have before := collar_edges_separated T.geometry s past earlier
  linarith [(T.geometry.room s q).collar_positive u (by rwa [T.geometry.common_start]),
    (T.geometry.room s p).collar_positive u (by rwa [T.geometry.common_start])]

theorem goodCut_mono (T : PacketTest F n b R) (level : q ≤ p) (late : a ≤ x) :
    goodCut T q x ⊆ goodCut T p a :=
  fun _ hz => ⟨⟨hz.1.1, fun s => (hz.1.2 s).trans_le (good_mono T s hz.1.1 level)⟩, late.trans_lt hz.2⟩

theorem WedgeCoordinate.later (h : WedgeCoordinate T p a S) (late : a ≤ x) :
    WedgeCoordinate T p x S := by
  have sub : goodCut T p x ⊆ goodCut T p a := goodCut_mono _ le_rfl late
  have inside := closure_mono sub
  obtain ⟨tilt, pos, angle⟩ := h.tilt
  exact ⟨h.regular.mono sub, fun j hj v hv => h.near j hj v (late.trans hv),
    fun _ hz => h.large _ (inside hz), fun _ hz => h.height _ (inside hz),
    fun _ hz => h.strip _ (inside hz), tilt, pos, fun _ hz => angle _ (inside hz)⟩

theorem wedgeSign_of_pos (pos : 0 < signedHeight s z) : wedgeSign z = s := by
  cases s <;> simp [wedgeSign, signedHeight, lateralSign] at pos ⊢ <;> linarith

theorem wedgeSign_on_edge (past : T.geometry.commonStart < z.re)
    (edge : signedHeight s z = (T.geometry.room s q).good z.re) : wedgeSign z = s :=
  wedgeSign_of_pos (edge.trans_gt ((T.geometry.room s q).collar_small _ (by rwa [T.geometry.common_start])).1)

theorem closedGood (past : T.geometry.commonStart < z.re)
    (top : signedHeight (wedgeSign z) z ≤ (T.geometry.room (wedgeSign z) p).good z.re) :
    ∀ s, signedHeight s z ≤ (T.geometry.room s p).good z.re := by
  intro t
  by_cases pos : 0 < signedHeight t z
  · rwa [← wedgeSign_of_pos pos]
  exact (not_lt.mp pos).trans
    ((T.geometry.room t p).collar_small _ (by rwa [T.geometry.common_start])).1.le

theorem nextBandOutside (next : q.val + 1 = p.val) (past : T.geometry.commonStart < z.re)
    (high : signedHeight (wedgeSign z) z ≤ (T.geometry.room (wedgeSign z) p).good z.re)
    (low : (T.geometry.room (wedgeSign z) q).good z.re ≤ signedHeight (wedgeSign z) z) :
    z ∈ (T.geometry.room (wedgeSign z) p).belowSide := by
  let t := wedgeSign z
  have started : (T.geometry.room t p).start < z.re := by rwa [T.geometry.common_start]
  have positive : 0 < p.val := by omega
  have prev : (⟨p.val - 1, by omega⟩ : Fin m) = q := Fin.ext (by simp only; omega)
  have entering := T.geometry.entering_boundary t p positive z.re past
  rw [prev] at entering
  have lower : (T.geometry.room t p).lower z.re < signedHeight t z := by
    rw [entering]
    exact (sub_lt_self _ ((T.geometry.room t q).collar_positive _ (by rwa [T.geometry.common_start]))).trans_le low
  obtain ⟨_, mid, top⟩ := (T.geometry.room t p).ordered _ started
  have collar := (T.geometry.room t p).collar_positive _ started
  have width := (T.geometry.room t p).side_positive _ started
  change signedHeight t z ≤ (T.geometry.room t p).good z.re at high
  change z ∈ (T.geometry.room t p).belowSide
  exact ⟨⟨started, lower, by linarith⟩, by linarith⟩

#print axioms goodCut_mono
#print axioms WedgeCoordinate.later
#print axioms nextBandOutside

end Hilbert16.CleanRoom.Route
