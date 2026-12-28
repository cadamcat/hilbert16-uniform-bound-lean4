import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.KeepsFromReads
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomTransport
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The start room of an earlier stage through a lift which keeps its room

An earlier stage `W` of the end `I` of a block on the end `K` of a lift has the
start room of the block along the mapped clock, when the anchors of `W` hold the
free inputs of the anchors of `I`, the lift keeps its room in its hit scale, and
the start of the lift keeps the free domain of the chart of `W`. The free inputs
which the lift adds are read through the room of the lift; its hit scale is not
below a power of the floor of the block. Free rooms shrink along a history.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:84–98,598–605,793–816,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- An earlier stage of the end of a block on the end of a lift has the start
room of the block along the mapped clock, when the lift keeps its room in a
scale not below a power of the floor and the chart of the stage keeps the free
domain of the start of the lift. -/
theorem Retention.StartRoomAlong.of_later_block_room_along {X K W I W' U' : Endpoint source}
    {q : Retention X W} {B : Retention K I} {Bclock clock : ℕ → ℕ} (h : W.Earlier I) (hk : W.k = I.k)
    (freeAnchors : ∀ᶠ a in atTop, ∀ j : Fin W.k,
      W.field.freeInput (W.anchors.point (W.indexAt I h (clock a))) j =
        I.field.freeInput (I.anchors.point (clock a)) (Fin.cast hk j))
    (VV : Segment W' U' K) {ρ : ℕ → ℝ} (roomV : VV.KeepsRoom ρ) (hVi : StrictMono VV.index)
    (hitsV : ∀ᶠ c in atTop, ∀ j : Fin W'.k,
      W'.anchors.point (VV.index c) (Fin.natAdd W'.n j) = K.anchors.point c (Fin.natAdd K.n (VV.oldFree j)))
    (hXW : X.k = W'.k) (keep : X.KeepsFreeDomain W')
    (same : ∀ j : Fin X.k, (q.free j).val = (B.free (VV.oldFree (Fin.cast hXW j))).val)
    (hits : ∀ᶠ b in atTop, B.project (I.anchors.point b) = K.anchors.point (Bclock b))
    (hB : StrictMono Bclock) (hc : StrictMono clock)
    {σ σ' : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (le : ∀ᶠ a in atTop, σ a ≤ σ' a)
    (le1 : ∀ᶠ a in atTop, σ' a ≤ 1)
    (vis : ∃ N : ℕ, ∀ᶠ a in atTop, σ' a ^ N ≤ VV.hitScale ρ (Bclock (clock a)))
    (lower : B.StartRoomAlong clock σ') :
    q.StartRoomAlong (W.indexAt I h ∘ clock) σ := by
  obtain ⟨c, power, hc0, ev⟩ := lower
  obtain ⟨cV, pV, hcV, evV⟩ := roomV
  obtain ⟨N, visN⟩ := vis
  obtain ⟨_, oldWI⟩ := h.oldFree
  have hc'' : 0 < min (min c cV) 1 := lt_min (lt_min hc0 hcV) one_pos
  refine ⟨min (min c cV) 1, max power (N * pV), hc'', ?_⟩
  have tendBC : Tendsto (Bclock ∘ clock) atTop atTop := (hB.comp hc).tendsto_atTop
  filter_upwards [ev, le, le1, visN, freeAnchors, hc.tendsto_atTop.eventually hits,
    tendBC.eventually evV, tendBC.eventually hitsV,
    (hVi.comp (hB.comp hc)).tendsto_atTop.eventually (keep hXW 1)]
    with a hroom hle hle1 hvis hfree hhit hroomV hhitV hkeep u near frozen seg
  simp only [Function.comp_apply] at near frozen seg hroomV hhitV hkeep
  obtain ⟨Ia, hIa⟩ : ∃ Ia : Space I.k, Ia = I.field.freeInput (I.anchors.point (clock a)) := ⟨_, rfl⟩
  -- the stage anchor and the block end anchor
  have anchorW (j : Fin I.k) :
      W.field.freeInput (W.anchors.point (W.indexAt I h (clock a))) (Fin.cast hk.symm j) = Ia j := by
    rw [hfree, Fin.cast_cast, Fin.cast_eq_self, hIa]
  let u' : Space I.k := fun j => u (Fin.cast hk.symm j)
  -- the powers of the floor against the room of the block and the room of the lift
  have s0 : 0 ≤ σ' a := (nonneg a).trans hle
  have p1 : σ a ^ max power (N * pV) ≤ σ' a ^ power :=
    (pow_le_pow_left₀ (nonneg a) hle _).trans (pow_le_pow_of_le_one s0 hle1 (le_max_left _ _))
  have p2 : σ a ^ max power (N * pV) ≤ VV.hitScale ρ (Bclock (clock a)) ^ pV :=
    calc σ a ^ max power (N * pV) ≤ σ' a ^ max power (N * pV) := pow_le_pow_left₀ (nonneg a) hle _
      _ ≤ σ' a ^ (N * pV) := pow_le_pow_of_le_one s0 hle1 (le_max_right _ _)
      _ = (σ' a ^ N) ^ pV := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg s0 _) hvis pV
  have p3 : σ a ^ max power (N * pV) ≤ 1 := pow_le_one₀ (nonneg a) (hle.trans hle1)
  have pn : 0 ≤ σ a ^ max power (N * pV) := pow_nonneg (nonneg a) _
  have dEq : dist u' Ia = dist u (W.field.freeInput (W.anchors.point (W.indexAt I h (clock a)))) := by
    have eqA : Ia = fun j => W.field.freeInput (W.anchors.point (W.indexAt I h (clock a))) (Fin.cast hk.symm j) := by
      funext j
      rw [anchorW]
    rw [eqA, dist_comp_cast]
  have dlt : dist u' Ia < min (min c cV) 1 * σ a ^ max power (N * pV) := by
    rw [dEq]
    exact near
  have distU : dist u' Ia < c * σ' a ^ power :=
    dlt.trans_le (mul_le_mul ((min_le_left _ _).trans (min_le_left _ _)) p1 pn hc0.le)
  have distV : dist u' Ia < cV * VV.hitScale ρ (Bclock (clock a)) ^ pV :=
    dlt.trans_le (mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) p2 pn hcV.le)
  have dist1 : dist u' Ia < 1 :=
    dlt.trans_le (by simpa using mul_le_mul (min_le_right (min c cV) 1) p3 pn zero_le_one)
  have coord (j : Fin I.k) : |u' j - Ia j| ≤ dist u' Ia := by
    have d := dist_le_pi_dist u' Ia j
    rwa [Real.dist_eq] at d
  have frozenU (j) : u' (I.oldFree j) = Ia (I.oldFree j) := by
    have back : Fin.cast hk.symm (I.oldFree j) = W.oldFree j := by
      rw [← oldWI j, Fin.cast_cast, Fin.cast_eq_self]
    change u (Fin.cast hk.symm (I.oldFree j)) = _
    rw [back, frozen j, ← anchorW, back]
  -- the retained free inputs of the block
  have qB (i : Fin X.k) : Fin.cast hk (q.free i) = B.free (VV.oldFree (Fin.cast hXW i)) := Fin.ext (same i)
  have readK (j : Fin K.k) : K.anchors.point (Bclock (clock a)) (Fin.natAdd K.n j) = Ia (B.free j) := by
    have e := congrFun hhit (Fin.natAdd K.n j)
    simp only [Retention.project, Fin.append_right] at e
    rw [hIa]
    exact e.symm
  have readJ (i : Fin X.k) : W.field.freeInput (W.anchors.point (W.indexAt I h (clock a))) (q.free i) =
      Ia (B.free (VV.oldFree (Fin.cast hXW i))) := by
    rw [← qB i, ← anchorW, Fin.cast_cast, Fin.cast_eq_self]
  have readU (i : Fin X.k) : u (q.free i) = u' (B.free (VV.oldFree (Fin.cast hXW i))) := by
    change u (q.free i) = u (Fin.cast hk.symm (B.free (VV.oldFree (Fin.cast hXW i))))
    rw [← qB i, Fin.cast_cast, Fin.cast_eq_self]
  have segK : segment ℝ (fun j => Ia (B.free j)) (fun j => u' (B.free j)) ⊆ K.field.core.freeDomain := by
    rintro y ⟨α, β, hα, hβ, hαβ, hy⟩
    have yj (j : Fin K.k) : y j = Ia (B.free j) + β * (u' (B.free j) - Ia (B.free j)) := by
      rw [← hy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show α = 1 - β by linarith]
      ring
    apply hroomV
    · -- near the anchor of the end of the lift, in the room of the lift
      refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).2 fun j => ?_) distV
      change dist (y j) (K.anchors.point (Bclock (clock a)) (Fin.natAdd K.n j)) ≤ _
      rw [readK, yj, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hβ]
      calc β * |u' (B.free j) - Ia (B.free j)| ≤ 1 * |u' (B.free j) - Ia (B.free j)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ dist u' Ia := by rw [one_mul]; exact coord _
    · -- the old free inputs stay
      intro j
      change y (K.oldFree j) = K.anchors.point (Bclock (clock a)) (Fin.natAdd K.n (K.oldFree j))
      rw [yj, readK, B.oldFree j, frozenU, sub_self, mul_zero, add_zero]
    · -- the inputs retained through the lift stay in the free domain of its start
      rintro z ⟨α₁, β₁, hα₁, hβ₁, hαβ₁, hz⟩
      have zj (j : Fin W'.k) : z j =
          Ia (B.free (VV.oldFree j)) + (β₁ * β) * (u' (B.free (VV.oldFree j)) - Ia (B.free (VV.oldFree j))) := by
        rw [← hz]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change α₁ * K.anchors.point (Bclock (clock a)) (Fin.natAdd K.n (VV.oldFree j)) + β₁ * y (VV.oldFree j) = _
        rw [readK, yj, show α₁ = 1 - β₁ by linarith]
        ring
      have hββ : 0 ≤ β₁ * β := mul_nonneg hβ₁ hβ
      have hββ1 : β₁ * β ≤ 1 :=
        (mul_le_mul_of_nonneg_right (show β₁ ≤ 1 by linarith) hβ).trans (by linarith)
      apply hkeep
      · -- the point read on the chart of the active stage lies on the segment of the composite
        have inX := seg ⟨1 - β₁ * β, β₁ * β, by linarith, hββ, by ring, rfl⟩
        have e : (fun j => z (Fin.cast hXW j)) =
            (1 - β₁ * β) • (fun j => W.field.freeInput (W.anchors.point (W.indexAt I h (clock a))) (q.free j)) +
              (β₁ * β) • (fun j => u (q.free j)) := by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [zj, readJ, readU]
          ring
        rw [e]
        exact inX
      · intro j
        rw [zj, hhitV j, readK, add_sub_cancel_left, abs_mul, abs_of_nonneg hββ]
        calc β₁ * β * |u' (B.free (VV.oldFree j)) - Ia (B.free (VV.oldFree j))| ≤
            1 * |u' (B.free (VV.oldFree j)) - Ia (B.free (VV.oldFree j))| :=
              mul_le_mul_of_nonneg_right hββ1 (abs_nonneg _)
          _ ≤ 1 := by rw [one_mul]; exact (coord _).trans dist1.le
  have inI : u' ∈ I.field.core.freeDomain := by
    subst hIa
    exact hroom u' distU frozenU segK
  have inW := h.free_mem hk inI
  have eqU : u = fun j => u' (Fin.cast hk j) := by
    funext j
    change u j = u (Fin.cast hk.symm (Fin.cast hk j))
    rw [Fin.cast_cast, Fin.cast_eq_self]
  rw [eqU]
  exact inW

/-- `Retention.StartRoomAlong.of_later_block_room_along` when the anchors of the
stage hold the free inputs of the anchors of the end at all large indices. -/
theorem Retention.StartRoomAlong.of_later_block_room {X K W I W' U' : Endpoint source}
    {q : Retention X W} {B : Retention K I} {Bclock clock : ℕ → ℕ} (h : W.Earlier I) (hk : W.k = I.k)
    (freeAnchors : ∀ᶠ b in atTop, ∀ j : Fin W.k,
      W.field.freeInput (W.anchors.point (W.indexAt I h b)) j =
        I.field.freeInput (I.anchors.point b) (Fin.cast hk j))
    (VV : Segment W' U' K) {ρ : ℕ → ℝ} (roomV : VV.KeepsRoom ρ) (hVi : StrictMono VV.index)
    (hitsV : ∀ᶠ c in atTop, ∀ j : Fin W'.k,
      W'.anchors.point (VV.index c) (Fin.natAdd W'.n j) = K.anchors.point c (Fin.natAdd K.n (VV.oldFree j)))
    (hXW : X.k = W'.k) (keep : X.KeepsFreeDomain W')
    (same : ∀ j : Fin X.k, (q.free j).val = (B.free (VV.oldFree (Fin.cast hXW j))).val)
    (hits : ∀ᶠ b in atTop, B.project (I.anchors.point b) = K.anchors.point (Bclock b))
    (hB : StrictMono Bclock) (hc : StrictMono clock)
    {σ σ' : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (le : ∀ᶠ a in atTop, σ a ≤ σ' a)
    (le1 : ∀ᶠ a in atTop, σ' a ≤ 1)
    (vis : ∃ N : ℕ, ∀ᶠ a in atTop, σ' a ^ N ≤ VV.hitScale ρ (Bclock (clock a)))
    (lower : B.StartRoomAlong clock σ') :
    q.StartRoomAlong (W.indexAt I h ∘ clock) σ :=
  Retention.StartRoomAlong.of_later_block_room_along h hk (hc.tendsto_atTop.eventually freeAnchors) VV roomV
    hVi hitsV hXW keep same hits hB hc nonneg le le1 vis lower

#print axioms Retention.StartRoomAlong.of_later_block_room_along
#print axioms Retention.StartRoomAlong.of_later_block_room

end Hilbert16.CleanRoom
