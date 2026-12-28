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
import Hilbert16.CleanRoom.Tools.FirstChartRoom
import Hilbert16.CleanRoom.Tools.PlanRealization
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The room of a realization with only the free inputs of the block start fixed

A realization of a chart at the end of a block contains, near its anchors,
every point whose free inputs lie in the unit slice of its first chart and
whose retained free inputs lie in the room of the block end. The unit slice
holds near the anchors once the original free inputs are fixed, since the
calculation moves the free inputs of its anchors only by corrections which tend
to zero; the retained free inputs lie in the room of the block end once the
free inputs of the block start are fixed, by the power room of the block. So
the realization has the power room of the block, with only the free inputs of
the block start fixed, and a power room in its own width when the logarithms of
the two widths are comparable.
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
block, with only the free inputs of the block start fixed. -/
theorem Retention.Admitted.room_of_block {Z I J : Endpoint source} {q : Retention Z I}
    {p : Retention I J} {s : ℕ → ℕ} (adm : p.Admitted s) {ρ : ℕ → ℝ}
    (small : Tendsto ρ atTop (𝓝 0)) {pw : ℕ} (one : 1 ≤ pw)
    (block : RoomIn (I.anchors.point ∘ s) ρ pw (frozenSlice q.free (I.anchors.point ∘ s))
      I.field.core.realDomain) :
    RoomIn J.anchors.point ρ pw (frozenSlice (fun j => p.free (q.free j)) J.anchors.point)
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
      have oj : J.oldFree i = p.free (q.free (Z.oldFree i)) := by rw [q.oldFree i, p.oldFree i]
      change x (Fin.natAdd J.n (Fin.cast J.first_k (J.first.oldFree i))) =
        J.first.anchors.point (J.first.indexAt J h a) (Fin.natAdd J.first.n (J.first.oldFree i))
      rw [castOld, h.anchor_original_free a i, oj]
      exact frozen (Z.oldFree i)
  · unfold Retention.FreeAdmitted
    let z : Space (I.n + I.k) :=
      Fin.append (I.field.ordinaryInput (p.project (J.anchors.point a))) (I.field.freeInput (p.project x))
    have zin : z ∈ region (I.anchors.point ∘ s) ρ pw (frozenSlice q.free (I.anchors.point ∘ s)) c a := by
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
        change z (Fin.natAdd I.n (q.free j)) = I.anchors.point (s a) (Fin.natAdd I.n (q.free j))
        rw [← hit]
        simp only [z, Fin.append_right, RealPacketField.freeInput, Retention.project]
        exact frozen j
    have free := ((I.field.core.real_domain_product z).mp (hev zin)).2
    have eqz : (fun j => z (Fin.natAdd I.n j)) = I.field.freeInput (p.project x) := by
      funext j
      simp only [z, Fin.append_right]
    rwa [eqz] at free

set_option maxHeartbeats 1000000 in
/-- A power room in one width is a power room in any smaller width whose
logarithm is comparable with it. -/
theorem RoomIn.of_comparable {N : ℕ} {a : ℕ → Space N} {ρ σ : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space N)} {U : Set (Space N)} (room : RoomIn a ρ pw slice U)
    (ρsmall : Tendsto ρ atTop (𝓝 0)) (ρpos : ∀ᶠ i in atTop, 0 < ρ i)
    (σsmall : Tendsto σ atTop (𝓝 0)) (σpos : ∀ᶠ i in atTop, 0 < σ i)
    (logs : ComparableLogs σ ρ) :
    ∃ pw' : ℕ, 1 ≤ pw' ∧ RoomIn a σ pw' slice U := by
  obtain ⟨c₁, K, hc₁, _, ev⟩ := logs
  obtain ⟨c, hc, sub⟩ := room
  let pw' := ⌈(pw : ℝ) / c₁⌉₊ + 1
  have hpw : (pw : ℝ) ≤ c₁ * pw' := by
    have h1 : (pw : ℝ) / c₁ ≤ ⌈(pw : ℝ) / c₁⌉₊ := Nat.le_ceil _
    have h2 : (⌈(pw : ℝ) / c₁⌉₊ : ℝ) ≤ (pw' : ℝ) := by
      change (⌈(pw : ℝ) / c₁⌉₊ : ℝ) ≤ ((⌈(pw : ℝ) / c₁⌉₊ + 1 : ℕ) : ℝ)
      push_cast
      linarith
    have h3 := (div_le_iff₀ hc₁).mp (h1.trans h2)
    linarith
  refine ⟨pw', Nat.le_add_left 1 _, c, hc, ?_⟩
  filter_upwards [sub, ev, ρpos, σpos, ρsmall.eventually (gt_mem_nhds one_pos),
    σsmall.eventually (gt_mem_nhds one_pos)] with i hsub hlog hρ hσ hρ1 hσ1 x hx
  apply hsub
  refine ⟨?_, hx.2⟩
  have le : σ i ^ pw' ≤ ρ i ^ pw := by
    have lρ : Real.log (ρ i) < 0 := Real.log_neg hρ hρ1
    have lσ : Real.log (σ i) < 0 := Real.log_neg hσ hσ1
    have base := hlog.1
    rw [abs_of_neg lρ, abs_of_neg lσ] at base
    have key : Real.log (σ i ^ pw') ≤ Real.log (ρ i ^ pw) := by
      rw [Real.log_pow, Real.log_pow]
      have a1 : (pw' : ℝ) * Real.log (σ i) ≤ (pw' : ℝ) * (c₁ * Real.log (ρ i)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have a2 : (pw' : ℝ) * (c₁ * Real.log (ρ i)) ≤ (pw : ℝ) * Real.log (ρ i) :=
        calc (pw' : ℝ) * (c₁ * Real.log (ρ i)) = (c₁ * pw') * Real.log (ρ i) := by ring
          _ ≤ (pw : ℝ) * Real.log (ρ i) := mul_le_mul_of_nonpos_right hpw lρ.le
      exact a1.trans a2
    exact (Real.log_le_log_iff (pow_pos hσ _) (pow_pos hρ _)).mp key
  exact lt_of_lt_of_le (mem_ball.mp hx.1) (mul_le_mul_of_nonneg_left le hc.le)

/-- Power rooms are read along any strictly increasing clock. -/
theorem RoomIn.along {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space N)} {U : Set (Space N)} (room : RoomIn a ρ pw slice U)
    {v : ℕ → ℕ} (hv : StrictMono v) : RoomIn (a ∘ v) (ρ ∘ v) pw (slice ∘ v) U := by
  obtain ⟨c, hc, sub⟩ := room
  exact ⟨c, hc, hv.tendsto_atTop.eventually sub⟩

#print axioms Retention.Admitted.room_of_block
#print axioms RoomIn.of_comparable
#print axioms RoomIn.along

end Hilbert16.CleanRoom
