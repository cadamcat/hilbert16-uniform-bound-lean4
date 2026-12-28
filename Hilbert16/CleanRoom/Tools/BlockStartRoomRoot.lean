import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorFreeNear
import Hilbert16.CleanRoom.Tools.BlockStartRoom
import Hilbert16.CleanRoom.Tools.FirstChartRoom
import Hilbert16.CleanRoom.Tools.PlanRealization
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # The room of a realization with only the original free inputs fixed

The power room of a realization at the end of a block is read from the power
room of the block start on any held family of its free inputs which contains
the original free inputs: the unit slice of the first chart holds once the
original free inputs are fixed, and the retained free inputs lie in the room
of the block start once the held family is fixed. With the original free
inputs alone held, the realization has the power room of the block start with
only its original free inputs fixed.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:84–98,598–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- An admitted realization of the end of a block has the power room of the
block with a held family of free inputs of the block start fixed, when the held
family contains the original free inputs. -/
theorem Retention.Admitted.room_of_block_held {I J : Endpoint source} {kH : ℕ} (held : Fin kH → Fin I.k)
    (orig : Fin k → Fin kH) (horig : ∀ i, held (orig i) = I.oldFree i)
    {p : Retention I J} {s : ℕ → ℕ} (adm : p.Admitted s) {ρ : ℕ → ℝ}
    (small : Tendsto ρ atTop (𝓝 0)) {pw : ℕ} (one : 1 ≤ pw)
    (block : RoomIn (I.anchors.point ∘ s) ρ pw (frozenSlice held (I.anchors.point ∘ s))
      I.field.core.realDomain) :
    RoomIn J.anchors.point ρ pw (frozenSlice (fun j => p.free (held j)) J.anchors.point)
      J.field.core.realDomain := by
  obtain ⟨ε, hε, near⟩ := p.room_near_anchors rfl J.first_k adm.cuts
  obtain ⟨c, hc, ev⟩ := block
  have h : J.first.Earlier J := J.first_earlier
  obtain ⟨hk', close⟩ := h.anchor_free_near
  obtain ⟨_, same⟩ := h.oldFree
  have closeAll : ∀ᶠ a in atTop, ∀ l : Fin J.k,
      |J.first.anchors.point (J.first.indexAt J h a) (Fin.natAdd J.first.n (Fin.cast hk'.symm l)) -
        J.anchors.point a (Fin.natAdd J.n l)| < 1/2 := by
    rw [eventually_all]
    intro l
    filter_upwards [Metric.tendsto_nhds.mp (close l) (1/2) (by norm_num)] with a ha
    rwa [Real.dist_eq, sub_zero] at ha
  have radius : Tendsto (fun a => c * ρ a ^ pw) atTop (𝓝 0) := by
    have h1 := (small.pow pw).const_mul c
    rwa [zero_pow (by omega : pw ≠ 0), mul_zero] at h1
  have fs : J.FirstSlice := J.firstSlice
  unfold Endpoint.FirstSlice at fs
  have slice := (Endpoint.indexAt_strictMono h).tendsto_atTop.eventually fs
  refine ⟨c, hc, ?_⟩
  filter_upwards [near, ev, closeAll, slice,
    radius.eventually (gt_mem_nhds (lt_min hε (by norm_num : (0 : ℝ) < 1/2)))]
    with a hnear hev hclose hslice hrad x hx
  obtain ⟨dx, frozen⟩ := hx
  have dx' : dist x (J.anchors.point a) < c * ρ a ^ pw := mem_ball.mp dx
  have tiny : dist x (J.anchors.point a) < min ε (1/2) := dx'.trans hrad
  have hit := adm.toReplays.hits a
  apply hnear x (tiny.trans_le (min_le_left _ _))
  · apply hslice
    · rw [dist_pi_lt_iff one_pos]
      intro j
      rw [Real.dist_eq]
      have e1 : |x (Fin.natAdd J.n (Fin.cast J.first_k j)) -
          J.anchors.point a (Fin.natAdd J.n (Fin.cast J.first_k j))| < 1/2 := by
        have d := dist_le_pi_dist x (J.anchors.point a) (Fin.natAdd J.n (Fin.cast J.first_k j))
        rw [Real.dist_eq] at d
        exact d.trans_lt (tiny.trans_le (min_le_right _ _))
      have e2 := hclose (Fin.cast J.first_k j)
      have cc : Fin.cast hk'.symm (Fin.cast J.first_k j) = j := Fin.ext rfl
      rw [cc, abs_sub_comm] at e2
      have tri := abs_sub_le (x (Fin.natAdd J.n (Fin.cast J.first_k j)))
        (J.anchors.point a (Fin.natAdd J.n (Fin.cast J.first_k j)))
        (J.first.anchors.point (J.first.indexAt J h a) (Fin.natAdd J.first.n j))
      change |x (Fin.natAdd J.n (Fin.cast J.first_k j)) -
        J.first.anchors.point (J.first.indexAt J h a) (Fin.natAdd J.first.n j)| < 1
      linarith
    · intro i
      have castOld : Fin.cast J.first_k (J.first.oldFree i) = J.oldFree i := same i
      have oj : J.oldFree i = p.free (held (orig i)) := by rw [horig i, p.oldFree i]
      change x (Fin.natAdd J.n (Fin.cast J.first_k (J.first.oldFree i))) =
        J.first.anchors.point (J.first.indexAt J h a) (Fin.natAdd J.first.n (J.first.oldFree i))
      rw [castOld, h.anchor_original_free a i, oj]
      exact frozen (orig i)
  · unfold Retention.FreeAdmitted
    let z : Space (I.n + I.k) :=
      Fin.append (I.field.ordinaryInput (p.project (J.anchors.point a))) (I.field.freeInput (p.project x))
    have zin : z ∈ region (I.anchors.point ∘ s) ρ pw (frozenSlice held (I.anchors.point ∘ s)) c a := by
      refine ⟨?_, ?_⟩
      · change z ∈ ball (I.anchors.point (s a)) (c * ρ a ^ pw)
        rw [← hit, mem_ball, dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg dx')]
        intro l
        refine Fin.addCases (fun o => ?_) (fun f => ?_) l
        · simp only [z, Fin.append_left, RealPacketField.ordinaryInput, dist_self]
          exact lt_of_le_of_lt dist_nonneg dx'
        · simp only [z, Fin.append_right, RealPacketField.freeInput, Retention.project]
          exact (dist_le_pi_dist x (J.anchors.point a) _).trans_lt dx'
      · intro j
        change z (Fin.natAdd I.n (held j)) = I.anchors.point (s a) (Fin.natAdd I.n (held j))
        rw [← hit]
        simp only [z, Fin.append_right, RealPacketField.freeInput, Retention.project]
        exact frozen j
    have free := ((I.field.core.real_domain_product z).mp (hev zin)).2
    have eqz : (fun j => z (Fin.natAdd I.n j)) = I.field.freeInput (p.project x) := by
      funext j
      simp only [z, Fin.append_right]
    rwa [eqz] at free

/-- An admitted realization of the end of a block has the power room of the
block start with only the original free inputs fixed, when the block start has
it. -/
theorem Retention.Admitted.room_of_block_root {I J : Endpoint source}
    {p : Retention I J} {s : ℕ → ℕ} (adm : p.Admitted s) {ρ : ℕ → ℝ}
    (small : Tendsto ρ atTop (𝓝 0)) {pw : ℕ} (one : 1 ≤ pw)
    (block : RoomIn (I.anchors.point ∘ s) ρ pw (frozenSlice I.oldFree (I.anchors.point ∘ s))
      I.field.core.realDomain) :
    RoomIn J.anchors.point ρ pw (frozenSlice J.oldFree J.anchors.point) J.field.core.realDomain := by
  have h := adm.room_of_block_held I.oldFree id (fun _ => rfl) small one block
  have e : (J.oldFree : Fin k → Fin J.k) = fun j => p.free (I.oldFree j) :=
    funext fun j => (p.oldFree j).symm
  rw [e]
  exact h

#print axioms Retention.Admitted.room_of_block_held
#print axioms Retention.Admitted.room_of_block_root

end Hilbert16.CleanRoom
