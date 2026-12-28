import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorFreeNear
import Hilbert16.CleanRoom.Tools.BlockStartRoom
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.FirstChartRoom
import Hilbert16.CleanRoom.Tools.KeepsFromReads
import Hilbert16.CleanRoom.Tools.PlanRealization
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomWith
/-! # The start room of a realization and of a member over a section

An admitted realization of the end of a block has the start room of the block,
read through the realization: near its anchors, a point with the original free
inputs of the anchor lies in its free room once the retained free inputs of the
block start, along the segment from the anchor, lie in the free room of the
block start. Its room near the anchors is that of its first chart and of the
admitted free inputs of the block end (`Retention.room_near_anchors`); the unit
slice of the first chart holds near the anchors, since the calculation moves
the free inputs of its anchors only by corrections which tend to zero; the
admitted free inputs lie in the free room of the block end by its start room.

A comparison of two charts whose restrictions are selected copies of a block
start and of such a realization then has a start room: the restriction keeps
the free room near its anchors, and a selected copy has the same fields.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:84–98,598–605,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- An admitted realization of the end of a block has the start room of the
block along its clock. -/
theorem Retention.Admitted.startRoom_of_block {Z I J : Endpoint source} {q : Retention Z I}
    {p : Retention I J} {clock v : ℕ → ℕ} (adm : p.Admitted (clock ∘ v)) (hv : StrictMono v)
    {σ : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (small : Tendsto σ atTop (𝓝 0))
    (block : q.StartRoomAlong clock σ) :
    ∃ (c : ℝ) (power : ℕ), 0 < c ∧ ∀ᶠ a in atTop, ∀ u : Space J.k,
      dist u (J.field.freeInput (J.anchors.point a)) < c * σ (v a) ^ power →
      (∀ j, u (J.oldFree j) = J.field.freeInput (J.anchors.point a) (J.oldFree j)) →
      segment ℝ (fun j => J.field.freeInput (J.anchors.point a) (p.free (q.free j)))
        (fun j => u (p.free (q.free j))) ⊆ Z.field.core.freeDomain →
      u ∈ J.field.core.freeDomain := by
  obtain ⟨ε, hε, near⟩ := p.room_near_anchors rfl J.first_k adm.cuts
  obtain ⟨cB, pB, hcB, ev⟩ := block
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
  have radius : Tendsto (fun a => cB * σ (v a) ^ (pB + 1)) atTop (𝓝 0) := by
    have h1 := ((small.comp hv.tendsto_atTop).pow (pB + 1)).const_mul cB
    rwa [zero_pow (Nat.succ_ne_zero pB), mul_zero] at h1
  have fs : J.FirstSlice := J.firstSlice
  unfold Endpoint.FirstSlice at fs
  have slice := (Endpoint.indexAt_strictMono h).tendsto_atTop.eventually fs
  refine ⟨cB, pB + 1, hcB, ?_⟩
  filter_upwards [near, hv.tendsto_atTop.eventually ev, closeAll, slice,
    radius.eventually (gt_mem_nhds (lt_min hε (by norm_num : (0 : ℝ) < 1/2))),
    hv.tendsto_atTop.eventually (small.eventually (ge_mem_nhds one_pos))]
    with a hnear hev hclose hslice hrad hle u du frozen seg
  let x : Space (J.n + J.k) := Fin.append (J.field.ordinaryInput (J.anchors.point a)) u
  have xFree (j : Fin J.k) : x (Fin.natAdd J.n j) = u j := Fin.append_right _ _ _
  have xOrd (i : Fin J.n) : x (Fin.castAdd J.k i) = J.anchors.point a (Fin.castAdd J.k i) :=
    Fin.append_left _ _ _
  have powLe : σ (v a) ^ (pB + 1) ≤ σ (v a) ^ pB := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (nonneg _) _) hle
  have hpos : 0 < cB * σ (v a) ^ (pB + 1) := lt_of_le_of_lt dist_nonneg du
  have dx : dist x (J.anchors.point a) < cB * σ (v a) ^ (pB + 1) := by
    rw [dist_pi_lt_iff hpos]
    intro l
    refine Fin.addCases (fun o => ?_) (fun f => ?_) l
    · rw [xOrd, dist_self]
      exact hpos
    · rw [xFree]
      exact (dist_le_pi_dist u (J.field.freeInput (J.anchors.point a)) f).trans_lt du
  have tiny : dist x (J.anchors.point a) < min ε (1/2) := dx.trans hrad
  have freeX : (fun j => x (Fin.natAdd J.n j)) = u := funext xFree
  have hit := adm.toReplays.hits a
  have xin : x ∈ J.field.core.realDomain := by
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
        change x (Fin.natAdd J.n (Fin.cast J.first_k (J.first.oldFree i))) =
          J.first.anchors.point (J.first.indexAt J h a) (Fin.natAdd J.first.n (J.first.oldFree i))
        rw [castOld, h.anchor_original_free a i, xFree]
        exact frozen i
    · unfold Retention.FreeAdmitted
      have readFree (y : Space (J.n + J.k)) (j : Fin I.k) :
          I.field.freeInput (p.project y) j = y (Fin.natAdd J.n (p.free j)) := by
        simp only [RealPacketField.freeInput, Retention.project, Fin.append_right]
      have anchorI (j : Fin I.k) : I.field.freeInput (I.anchors.point ((clock ∘ v) a)) j =
          J.field.freeInput (J.anchors.point a) (p.free j) := by
        rw [← hit]
        exact readFree _ _
      apply hev
      · rw [dist_pi_lt_iff (lt_of_lt_of_le hpos (mul_le_mul_of_nonneg_left powLe hcB.le))]
        intro j
        rw [readFree, xFree]
        change dist (u (p.free j)) (I.field.freeInput (I.anchors.point ((clock ∘ v) a)) j) < _
        rw [anchorI]
        exact ((dist_le_pi_dist u (J.field.freeInput (J.anchors.point a)) (p.free j)).trans_lt du).trans_le
          (mul_le_mul_of_nonneg_left powLe hcB.le)
      · intro j
        rw [readFree, xFree]
        change u (p.free (I.oldFree j)) = I.field.freeInput (I.anchors.point ((clock ∘ v) a)) (I.oldFree j)
        rw [anchorI, p.oldFree j]
        exact frozen j
      · have e1 : (fun j => I.field.freeInput (I.anchors.point (clock (v a))) (q.free j)) =
            fun j => J.field.freeInput (J.anchors.point a) (p.free (q.free j)) :=
          funext fun j => anchorI (q.free j)
        have e2 : (fun j => I.field.freeInput (p.project x) (q.free j)) =
            fun j => u (p.free (q.free j)) := by
          funext j
          rw [readFree, xFree]
        have key : segment ℝ (fun j => I.field.freeInput (I.anchors.point (clock (v a))) (q.free j))
            (fun j => I.field.freeInput (p.project x) (q.free j)) ⊆ Z.field.core.freeDomain := by
          rw [e1, e2]
          exact seg
        exact key
  have free := ((J.field.core.real_domain_product x).mp xin).2
  rwa [freeX] at free

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- A comparison of two charts whose restrictions are selected copies of a
block start and of a realization has the start room of the realization: the
restriction keeps the free room near its anchors, and a selected copy has the
fields of the chart it copies. The constant and the power of the room are kept. -/
theorem Retention.startRoomWith_of_sections {Z Zl Za J Jl Ja : Endpoint source} {sel u : ℕ → ℕ}
    (hu : StrictMono u) (centerFields : Z.SelectedFields Zl sel) (secZ : SectionOf Za Zl)
    (lowerFields : J.SelectedFields Jl u) (secJ : SectionOf Ja Jl) (g : Retention Za Ja)
    {zclock : ℕ → ℕ} (index : ∀ i, sel i = zclock (u i)) {f : Fin Z.k → Fin J.k}
    (free : ∀ (j : Fin Za.k) (j' : Fin Z.k), j.val = j'.val → (g.free j).val = (f j').val)
    (base : ∀ᶠ b in atTop, ∀ j, J.field.freeInput (J.anchors.point b) (f j) =
      Z.field.freeInput (Z.anchors.point (zclock b)) j)
    {σ : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (le1 : ∀ᶠ a in atTop, σ a ≤ 1)
    {c : ℝ} {power : ℕ} (hc : 0 < c)
    (ev : ∀ᶠ b in atTop, ∀ w : Space J.k,
      dist w (J.field.freeInput (J.anchors.point b)) < c * σ b ^ power →
      (∀ j, w (J.oldFree j) = J.field.freeInput (J.anchors.point b) (J.oldFree j)) →
      segment ℝ (fun j => J.field.freeInput (J.anchors.point b) (f j)) (fun j => w (f j)) ⊆
        Z.field.core.freeDomain →
      w ∈ J.field.core.freeDomain) :
    g.StartRoomWith (σ ∘ u) c power := by
  obtain ⟨BZ, HZ, rfl, oldZ, pointsZ, -⟩ := centerFields
  obtain ⟨BJ, HJ, rfl, oldJ, pointsJ, -⟩ := lowerFields
  have hZ : Za.k = Z.k := secZ.2.1
  have hJ : Ja.k = J.k := secJ.2.1
  have keepZ := secZ.keepsFreeDomain hZ c
  obtain ⟨hkJ, oldJa⟩ := secJ.2.2.2.1.oldFree
  unfold Retention.StartRoomWith
  filter_upwards [hu.tendsto_atTop.eventually ev, hu.tendsto_atTop.eventually le1, keepZ,
    hu.tendsto_atTop.eventually base] with a hroom hle hkeep hbase w near frozen seg
  -- the anchors of the copies
  have anchorJ (j : Fin J.k) : Ja.field.freeInput (Ja.anchors.point a) (Fin.cast hJ.symm j) =
      J.field.freeInput (J.anchors.point (u a)) j := by
    have s := secJ.anchor_free a j
    rw [s]
    change BJ.point a (Fin.natAdd J.n j) = _
    rw [pointsJ]
    rfl
  have anchorZ (j : Fin Z.k) : Za.field.freeInput (Za.anchors.point a) (Fin.cast hZ.symm j) =
      Z.field.freeInput (Z.anchors.point (sel a)) j := by
    have s := secZ.anchor_free a j
    rw [s]
    change BZ.point a (Fin.natAdd Z.n j) = _
    rw [pointsZ]
    rfl
  let w' : Space J.k := fun j => w (Fin.cast hJ.symm j)
  have powLe : σ (u a) ^ power ≤ 1 := pow_le_one₀ (nonneg _) hle
  have distW : dist w' (J.field.freeInput (J.anchors.point (u a))) < c * σ (u a) ^ power := by
    have eqA : J.field.freeInput (J.anchors.point (u a)) =
        fun j => Ja.field.freeInput (Ja.anchors.point a) (Fin.cast hJ.symm j) := by
      funext j
      rw [anchorJ]
    rw [eqA, dist_comp_cast]
    exact near
  have frozenW (j) : w' (J.oldFree j) = J.field.freeInput (J.anchors.point (u a)) (J.oldFree j) := by
    have back : Fin.cast hJ.symm (J.oldFree j) = Ja.oldFree j := by
      apply Fin.ext
      have e := congrArg Fin.val (oldJa j)
      simp only [Fin.val_cast] at e ⊢
      rw [e]
      exact (congrArg Fin.val (DFunLike.congr_fun oldJ j)).symm
    change w (Fin.cast hJ.symm (J.oldFree j)) = _
    rw [back, frozen j, ← anchorJ, back]
  -- the retained free inputs through the comparison
  have gf (j : Fin Z.k) : g.free (Fin.cast hZ.symm j) = Fin.cast hJ.symm (f j) :=
    Fin.ext (free _ j rfl)
  have segZ : segment ℝ (fun j => J.field.freeInput (J.anchors.point (u a)) (f j)) (fun j => w' (f j)) ⊆
      Z.field.core.freeDomain := by
    rintro y ⟨α, β, hα, hβ, hαβ, rfl⟩
    let Y : Space Za.k := α • (fun i => Ja.field.freeInput (Ja.anchors.point a) (g.free i)) +
      β • (fun i => w (g.free i))
    have inZa : Y ∈ Za.field.core.freeDomain := seg ⟨α, β, hα, hβ, hαβ, rfl⟩
    have read (j : Fin Z.k) : (α • (fun j => J.field.freeInput (J.anchors.point (u a)) (f j)) +
        β • (fun j => w' (f j))) j = Y (Fin.cast hZ.symm j) := by
      simp only [Y, w', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [gf, anchorJ]
    have yEq : (α • (fun j => J.field.freeInput (J.anchors.point (u a)) (f j)) +
        β • (fun j => w' (f j))) = fun j => Y (Fin.cast hZ.symm j) := funext read
    rw [yEq]
    refine hkeep _ ?_ fun j => ?_
    · simpa only [Fin.cast_cast, Fin.cast_eq_self] using inZa
    · have hit : BZ.point a (Fin.natAdd Z.n j) = J.field.freeInput (J.anchors.point (u a)) (f j) := by
        rw [pointsZ]
        change Z.field.freeInput (Z.anchors.point (sel a)) j = _
        rw [index, hbase j]
      change |Y (Fin.cast hZ.symm j) - BZ.point a (Fin.natAdd Z.n j)| ≤ c
      rw [hit, ← read]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hα' : α = 1 - β := by linarith
      have dj : |w' (f j) - J.field.freeInput (J.anchors.point (u a)) (f j)| < c := by
        have d := dist_le_pi_dist w' (J.field.freeInput (J.anchors.point (u a))) (f j)
        rw [Real.dist_eq] at d
        exact d.trans_lt (distW.trans_le (mul_le_of_le_one_right hc.le powLe))
      calc |α * J.field.freeInput (J.anchors.point (u a)) (f j) + β * w' (f j) -
            J.field.freeInput (J.anchors.point (u a)) (f j)|
          = β * |w' (f j) - J.field.freeInput (J.anchors.point (u a)) (f j)| := by
            have eq : α * J.field.freeInput (J.anchors.point (u a)) (f j) + β * w' (f j) -
                J.field.freeInput (J.anchors.point (u a)) (f j) =
                β * (w' (f j) - J.field.freeInput (J.anchors.point (u a)) (f j)) := by
              rw [hα']
              ring
            rw [eq, abs_mul, abs_of_nonneg hβ]
        _ ≤ 1 * c := mul_le_mul (by linarith) dj.le (abs_nonneg _) zero_le_one
        _ = c := one_mul c
  have inJ : w' ∈ J.field.core.freeDomain := hroom w' distW frozenW segZ
  have inJa := secJ.2.2.2.1.free_mem hJ inJ
  have eqW : w = fun j => w' (Fin.cast hJ j) := by
    funext j
    change w j = w (Fin.cast hJ.symm (Fin.cast hJ j))
    rw [Fin.cast_cast, Fin.cast_eq_self]
  rw [eqW]
  exact inJa

/-- A comparison of two charts whose restrictions are selected copies of a
block start and of a realization has the start room of the realization. -/
theorem Retention.startRoom_of_sections {Z Zl Za J Jl Ja : Endpoint source} {sel u : ℕ → ℕ}
    (hu : StrictMono u) (centerFields : Z.SelectedFields Zl sel) (secZ : SectionOf Za Zl)
    (lowerFields : J.SelectedFields Jl u) (secJ : SectionOf Ja Jl) (g : Retention Za Ja)
    {zclock : ℕ → ℕ} (index : ∀ i, sel i = zclock (u i)) {f : Fin Z.k → Fin J.k}
    (free : ∀ (j : Fin Za.k) (j' : Fin Z.k), j.val = j'.val → (g.free j).val = (f j').val)
    (base : ∀ᶠ b in atTop, ∀ j, J.field.freeInput (J.anchors.point b) (f j) =
      Z.field.freeInput (Z.anchors.point (zclock b)) j)
    {σ : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (le1 : ∀ᶠ a in atTop, σ a ≤ 1)
    (room : ∃ (c : ℝ) (power : ℕ), 0 < c ∧ ∀ᶠ b in atTop, ∀ w : Space J.k,
      dist w (J.field.freeInput (J.anchors.point b)) < c * σ b ^ power →
      (∀ j, w (J.oldFree j) = J.field.freeInput (J.anchors.point b) (J.oldFree j)) →
      segment ℝ (fun j => J.field.freeInput (J.anchors.point b) (f j)) (fun j => w (f j)) ⊆
        Z.field.core.freeDomain →
      w ∈ J.field.core.freeDomain) :
    g.StartRoom (σ ∘ u) := by
  obtain ⟨c, power, hc, ev⟩ := room
  exact (Retention.startRoomWith_of_sections hu centerFields secZ lowerFields secJ g index free base
    nonneg le1 hc ev).startRoom hc

#print axioms Retention.Admitted.startRoom_of_block
#print axioms Retention.startRoomWith_of_sections
#print axioms Retention.startRoom_of_sections

end Hilbert16.CleanRoom
