import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.KeepsFromReads
import Hilbert16.CleanRoom.Tools.StartRoomAlong
/-! # The start room of an earlier stage from the start room of a later block

An earlier stage `W` of the end `I` of a block, whose anchors at the mapped
indices hold the free inputs of the anchors of `I`, has the start room of the
block along the mapped clock: free rooms shrink along a history, the block
start keeps the free room of an earlier chart near its anchors when nothing
between them cuts, and the retained free inputs of the stage are those of the
block. The floor may be any smaller one.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:84–98,598–605,645–647,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- An earlier stage of the end of a block has the start room of the block
along the mapped clock, with the free inputs retained as in the block. -/
theorem Retention.StartRoomAlong.of_later_block_along {X K W I : Endpoint source} {q : Retention X W}
    {B : Retention K I} {Bclock clock : ℕ → ℕ} (h : W.Earlier I) (hk : W.k = I.k)
    (freeAnchors : ∀ᶠ b in atTop, ∀ j : Fin W.k,
      W.field.freeInput (W.anchors.point (W.indexAt I h (clock b))) j =
        I.field.freeInput (I.anchors.point (clock b)) (Fin.cast hk j))
    (hXK : X.k = K.k) (keep : X.KeepsFreeDomain K)
    (same : ∀ j : Fin K.k, (q.free (Fin.cast hXK.symm j)).val = (B.free j).val)
    (hits : ∀ᶠ b in atTop, B.project (I.anchors.point b) = K.anchors.point (Bclock b))
    (hB : StrictMono Bclock) (hc : StrictMono clock)
    {σ σ' : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (le : ∀ᶠ a in atTop, σ a ≤ σ' a)
    (le1 : ∀ᶠ a in atTop, σ' a ≤ 1) (lower : B.StartRoomAlong clock σ') :
    q.StartRoomAlong (W.indexAt I h ∘ clock) σ := by
  obtain ⟨c, power, hc0, ev⟩ := lower
  obtain ⟨_, oldWI⟩ := h.oldFree
  refine ⟨c, power, hc0, ?_⟩
  filter_upwards [ev, le, le1, freeAnchors, hc.tendsto_atTop.eventually hits,
    (hB.comp hc).tendsto_atTop.eventually (keep hXK c)] with a hroom hle hle1 hfree hhit hkeep u near frozen seg
  -- the stage anchor and the block end anchor
  have anchorW (j : Fin I.k) : W.field.freeInput (W.anchors.point (W.indexAt I h (clock a))) (Fin.cast hk.symm j) =
      I.field.freeInput (I.anchors.point (clock a)) j := by
    rw [hfree, Fin.cast_cast, Fin.cast_eq_self]
  let u' : Space I.k := fun j => u (Fin.cast hk.symm j)
  have powLe : σ' a ^ power ≤ 1 := pow_le_one₀ ((nonneg a).trans hle) hle1
  have distU : dist u' (I.field.freeInput (I.anchors.point (clock a))) < c * σ' a ^ power := by
    have eqA : I.field.freeInput (I.anchors.point (clock a)) =
        fun j => W.field.freeInput (W.anchors.point (W.indexAt I h (clock a))) (Fin.cast hk.symm j) := by
      funext j
      rw [anchorW]
    rw [eqA, dist_comp_cast]
    exact near.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonneg a) hle power) hc0.le)
  have frozenU (j) : u' (I.oldFree j) = I.field.freeInput (I.anchors.point (clock a)) (I.oldFree j) := by
    have back : Fin.cast hk.symm (I.oldFree j) = W.oldFree j := by
      rw [← oldWI j, Fin.cast_cast, Fin.cast_eq_self]
    change u (Fin.cast hk.symm (I.oldFree j)) = _
    rw [back, frozen j, ← anchorW, back]
    rfl
  -- the retained free inputs of the block
  have qB (j : Fin K.k) : Fin.cast hk (q.free (Fin.cast hXK.symm j)) = B.free j := Fin.ext (same j)
  have readK (j : Fin K.k) : K.anchors.point (Bclock (clock a)) (Fin.natAdd K.n j) =
      I.field.freeInput (I.anchors.point (clock a)) (B.free j) := by
    have e := congrFun hhit (Fin.natAdd K.n j)
    simp only [Retention.project, Fin.append_right] at e
    exact e.symm
  have segK : segment ℝ (fun j => I.field.freeInput (I.anchors.point (clock a)) (B.free j))
      (fun j => u' (B.free j)) ⊆ K.field.core.freeDomain := by
    rintro y ⟨α, β, hα, hβ, hαβ, rfl⟩
    let Y : Space X.k := α • (fun i => W.field.freeInput (W.anchors.point (W.indexAt I h (clock a))) (q.free i)) +
      β • (fun i => u (q.free i))
    have inX : Y ∈ X.field.core.freeDomain := seg ⟨α, β, hα, hβ, hαβ, rfl⟩
    have read (j : Fin K.k) : (α • (fun j => I.field.freeInput (I.anchors.point (clock a)) (B.free j)) +
        β • (fun j => u' (B.free j))) j = Y (Fin.cast hXK.symm j) := by
      have back : Fin.cast hk.symm (B.free j) = q.free (Fin.cast hXK.symm j) := by
        rw [← qB j, Fin.cast_cast, Fin.cast_eq_self]
      simp only [Y, u', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [back, ← anchorW, back]
    have yEq : (α • (fun j => I.field.freeInput (I.anchors.point (clock a)) (B.free j)) +
        β • (fun j => u' (B.free j))) = fun j => Y (Fin.cast hXK.symm j) := funext read
    rw [yEq]
    refine hkeep _ ?_ fun j => ?_
    · simpa only [Fin.cast_cast, Fin.cast_eq_self] using inX
    · change |Y (Fin.cast hXK.symm j) - K.anchors.point (Bclock (clock a)) (Fin.natAdd K.n j)| ≤ c
      rw [readK, ← read]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hα' : α = 1 - β := by linarith
      have dj : |u' (B.free j) - I.field.freeInput (I.anchors.point (clock a)) (B.free j)| < c := by
        have d := dist_le_pi_dist u' (I.field.freeInput (I.anchors.point (clock a))) (B.free j)
        rw [Real.dist_eq] at d
        exact d.trans_lt (distU.trans_le (mul_le_of_le_one_right hc0.le powLe))
      calc |α * I.field.freeInput (I.anchors.point (clock a)) (B.free j) + β * u' (B.free j) -
            I.field.freeInput (I.anchors.point (clock a)) (B.free j)|
          = β * |u' (B.free j) - I.field.freeInput (I.anchors.point (clock a)) (B.free j)| := by
            have eq : α * I.field.freeInput (I.anchors.point (clock a)) (B.free j) + β * u' (B.free j) -
                I.field.freeInput (I.anchors.point (clock a)) (B.free j) =
                β * (u' (B.free j) - I.field.freeInput (I.anchors.point (clock a)) (B.free j)) := by
              rw [hα']
              ring
            rw [eq, abs_mul, abs_of_nonneg hβ]
        _ ≤ 1 * c := mul_le_mul (by linarith) dj.le (abs_nonneg _) zero_le_one
        _ = c := one_mul c
  have inI : u' ∈ I.field.core.freeDomain := hroom u' distU frozenU segK
  have inW := h.free_mem hk inI
  have eqU : u = fun j => u' (Fin.cast hk j) := by
    funext j
    change u j = u (Fin.cast hk.symm (Fin.cast hk j))
    rw [Fin.cast_cast, Fin.cast_eq_self]
  rw [eqU]
  exact inW

/-- An earlier stage of the end of a block has the start room of the block
along the mapped clock, with the free inputs retained as in the block. -/
theorem Retention.StartRoomAlong.of_later_block {X K W I : Endpoint source} {q : Retention X W}
    {B : Retention K I} {Bclock clock : ℕ → ℕ} (h : W.Earlier I) (hk : W.k = I.k)
    (freeAnchors : ∀ᶠ b in atTop, ∀ j : Fin W.k,
      W.field.freeInput (W.anchors.point (W.indexAt I h b)) j =
        I.field.freeInput (I.anchors.point b) (Fin.cast hk j))
    (hXK : X.k = K.k) (keep : X.KeepsFreeDomain K)
    (same : ∀ j : Fin K.k, (q.free (Fin.cast hXK.symm j)).val = (B.free j).val)
    (hits : ∀ᶠ b in atTop, B.project (I.anchors.point b) = K.anchors.point (Bclock b))
    (hB : StrictMono Bclock) (hc : StrictMono clock)
    {σ σ' : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (le : ∀ᶠ a in atTop, σ a ≤ σ' a)
    (le1 : ∀ᶠ a in atTop, σ' a ≤ 1) (lower : B.StartRoomAlong clock σ') :
    q.StartRoomAlong (W.indexAt I h ∘ clock) σ :=
  Retention.StartRoomAlong.of_later_block_along h hk (hc.tendsto_atTop.eventually freeAnchors) hXK keep same hits
    hB hc nonneg le le1 lower

#print axioms Retention.StartRoomAlong.of_later_block_along
#print axioms Retention.StartRoomAlong.of_later_block

end Hilbert16.CleanRoom
