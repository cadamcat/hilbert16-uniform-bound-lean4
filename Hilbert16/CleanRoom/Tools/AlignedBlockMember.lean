import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.HitStartRoom
import Hilbert16.CleanRoom.Tools.MeasuredCenterNear
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.ReplayedCenterScale
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # A measured center over a block whose start is anchored at its hits

When the completed hits of a block, read on its start, are the anchors of the
start, three readings of the member coincide with readings at the start anchors.
The records of the block at its completed hits are the records of the start
anchors, so the record error of a measured center is the error at the start
anchors. A point of a realization with one added ordinary input is fixed by its
projection and its added input, so the floor at the completed hits with the added
input of an anchor of the realization is the floor at that anchor. And the room
about the final anchors gives the free room of the start along the hits, in any
width of which a power stays below the scale of the room.
Source: `05-elimination.tex:383–401,636–673,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

variable {X I V J E : Endpoint source}

/-- Over an aligned block the record error at the completed hits is the record
error at the start anchors. -/
theorem MeasuredCenterNear.start_error {i : Fin (X.d+1)} {B : Segment X I V}
    {plan : List (PendingStep I.m I.k)} {r e : ℕ} {refs : Fin r ↪ Fin (I.n+I.k)} {p : Retention I J}
    {hit : ℕ → ℕ} {w : StageWidth J} {M order accuracy : ℕ} {powers : Powers} {C : Segment X J E}
    {L : Layout C e r}
    (h : MeasuredCenterNear i B plan refs p (I.indexAt V B.earlier ∘ hit) hit w M order accuracy powers C L)
    (aligned : B.ReferenceAligned) (late : Tendsto (hit ∘ J.indexAt E C.earlier) atTop atTop) :
    L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => I.anchors.point ((I.indexAt V B.earlier ∘ hit) (J.indexAt E C.earlier a)) (refs j))
      accuracy := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, K, hK, err⟩ := h
  refine ⟨K, hK, ?_⟩
  filter_upwards [err, late.eventually aligned] with a ha hal
  have same : (fun j => I.inputAt V B.earlier (V.anchors.point (hit (J.indexAt E C.earlier a))) (refs j)) =
      (fun j => I.anchors.point ((I.indexAt V B.earlier ∘ hit) (J.indexAt E C.earlier a)) (refs j)) := by
    funext j
    change I.inputAt V B.earlier (V.anchors.point (hit (J.indexAt E C.earlier a))) (refs j) =
      I.anchors.point (I.indexAt V B.earlier (hit (J.indexAt E C.earlier a))) (refs j)
    exact congrFun hal (refs j)
  calc ‖L.record (E.anchors.point a) -
        (fun j => I.anchors.point ((I.indexAt V B.earlier ∘ hit) (J.indexAt E C.earlier a)) (refs j))‖
      = ‖L.record (E.anchors.point a) -
        (fun j => I.inputAt V B.earlier (V.anchors.point (hit (J.indexAt E C.earlier a))) (refs j))‖ := by
        rw [same]
    _ ≤ _ := ha

/-- A point of a passive comparison with one added ordinary input in front and
the same free inputs is fixed by its projection and its added input. -/
theorem Retention.point_eq_of_project {D : Endpoint source} (p : Retention I D) (pass : p.Passive)
    (hJ : D.n = I.n + 1) (hk : D.k = I.k) {y z : Space (D.n + D.k)} (proj : p.project y = p.project z)
    (added : y (Fin.castAdd D.k ⟨0, by omega⟩) = z (Fin.castAdd D.k ⟨0, by omega⟩)) : y = z := by
  have bij : Function.Bijective p.free :=
    (Fintype.bijective_iff_injective_and_card p.free).mpr ⟨p.free.injective, by simp [hk]⟩
  funext x
  refine Fin.addCases (fun j => ?_) (fun l => ?_) x
  · by_cases hj : j.val = 0
    · have e : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [e]
      exact added
    · have lt : j.val - 1 < I.n := by omega
      have pos : p.ordinary ⟨j.val - 1, lt⟩ = j := by
        apply Fin.ext
        rw [pass.1 ⟨j.val - 1, lt⟩]
        show D.n - I.n + (j.val - 1) = j.val
        omega
      have read := congrFun proj (Fin.castAdd I.k ⟨j.val - 1, lt⟩)
      simp only [Retention.project, Fin.append_left] at read
      rw [pos] at read
      exact read
  · obtain ⟨l', rfl⟩ := bij.2 l
    have read := congrFun proj (Fin.natAdd I.n l')
    simp only [Retention.project, Fin.append_right] at read
    exact read

/-- Over an aligned block, the floor of a realization at its anchors is its
floor at the completed hits with the added input of its anchors. -/
theorem Segment.aligned_floor (B : Segment X I V) (aligned : B.ReferenceAligned) {D : Endpoint source}
    {p : Retention I D} (pass : p.Passive) (hJ : D.n = I.n + 1) (hk : D.k = I.k) {v : ℕ → ℕ}
    (hv : Tendsto v atTop atTop) (hits : ∀ c, p.project (D.anchors.point c) = I.anchors.point
      ((I.indexAt V B.earlier ∘ v) c)) {δ : ℕ → ℝ} {w : StageWidth D}
    (half : ∀ᶠ c in atTop, δ c ≤ w.current D (D.anchors.point c)) :
    ∀ᶠ c in atTop, ∀ y : Space (D.n + D.k),
      p.project y = I.inputAt V B.earlier (V.anchors.point (v c)) →
      y (Fin.castAdd D.k ⟨0, by omega⟩) = D.anchors.point c (Fin.castAdd D.k ⟨0, by omega⟩) →
      δ c ≤ w.current D y := by
  filter_upwards [half, hv.eventually aligned] with c hc hal y proj added
  have proj' : p.project y = p.project (D.anchors.point c) := by
    rw [proj, hits c]
    exact hal
  rw [p.point_eq_of_project pass hJ hk proj' added]
  exact hc

/-- Over an aligned block, the room about the final anchors gives the free room
of the start along the hits in a width of which a power stays below the scale of
the room. -/
theorem Segment.aligned_startRoomAlong (B : Segment X I V) (aligned : B.ReferenceAligned) {ρ : ℕ → ℝ}
    (room : B.KeepsRoom ρ) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) {σ : ℕ → ℝ} {K : ℕ}
    (below : ∀ᶠ c in atTop, 0 ≤ σ c ∧ σ c ≤ 1 ∧ σ c ^ K ≤ B.hitScale ρ (v c)) :
    B.retention.StartRoomAlong (I.indexAt V B.earlier ∘ v) σ := by
  obtain ⟨c, power, hc, ev⟩ := room.startRoom_at_hits
  refine ⟨c, K * power, hc, ?_⟩
  filter_upwards [hv.eventually ev, hv.eventually aligned, below] with a ha hal hb u near fixed seg
  have anchor : I.anchors.point ((I.indexAt V B.earlier ∘ v) a) = B.atStart (V.anchors.point (v a)) :=
    hal.symm
  rw [anchor] at near fixed seg
  apply ha u _ fixed seg
  have scale : σ a ^ (K * power) ≤ B.hitScale ρ (v a) ^ power := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hb.1 _) hb.2.2 _
  calc dist u (I.field.freeInput (B.atStart (V.anchors.point (v a)))) < c * σ a ^ (K * power) := near
    _ ≤ c * B.hitScale ρ (v a) ^ power := mul_le_mul_of_nonneg_left scale hc.le

#print axioms MeasuredCenterNear.start_error
#print axioms Retention.point_eq_of_project
#print axioms Segment.aligned_floor
#print axioms Segment.aligned_startRoomAlong

end Hilbert16.CleanRoom
