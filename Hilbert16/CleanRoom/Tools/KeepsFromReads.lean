import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ReadsAlongSegment
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The room of a calculation from the room where its start reads

If the end of a calculation contains every nearby free point about which its start
reads, and the start contains the power ball of the star condition, then the end
contains that ball: about each point of the ball the start reads along the segment
from the hit, by analytic continuation from the readings near its anchors.
Source: `05-elimination.tex:84–98,223–229,383–400,495–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source}

/-- A segment inside an open set stays inside it when its far end moves a little. -/
theorem segment_eventually_subset {q : ℕ} {G : Set (Space q)} (hG : IsOpen G) {w v : Space q}
    (h : segment ℝ w v ⊆ G) : ∀ᶠ v' in 𝓝 v, segment ℝ w v' ⊆ G := by
  have compact : IsCompact (segment ℝ w v) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨δ, hδ, thick⟩ := compact.exists_thickening_subset_open hG h
  filter_upwards [ball_mem_nhds v hδ] with v' hv'
  rw [segment_eq_image']
  rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
  apply thick
  rw [mem_thickening_iff]
  refine ⟨w + θ • (v - w), ?_, ?_⟩
  · rw [segment_eq_image']
    exact ⟨θ, ⟨h0, h1⟩, rfl⟩
  · rw [dist_add_left, dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_nonneg h0]
    calc θ * dist v' v ≤ 1 * dist v' v := mul_le_mul_of_nonneg_right h1 dist_nonneg
      _ < δ := by rw [one_mul]; exact mem_ball.mp hv'

/-- A free point of a later chart is a free point of an earlier chart with the same
free inputs. -/
theorem Endpoint.Earlier.free_mem {D E : Endpoint source} (h : D.Earlier E) (hk : D.k = E.k)
    {v : Space E.k} (hv : v ∈ E.field.core.freeDomain) :
    (fun j => v (Fin.cast hk j)) ∈ D.field.core.freeDomain := by
  let x : Space (E.n + E.k) := Fin.append E.b v
  have hx : x ∈ E.field.core.realDomain := by
    refine (E.field.core.real_domain_product x).mpr ⟨?_, ?_⟩
    · have eq : (fun i => x (Fin.castAdd E.k i)) = E.b := by
        funext i
        simp [x, Fin.append_left]
      rw [eq]
      exact E.field.core.ordinary_contains
    · have eq : (fun j => x (Fin.natAdd E.n j)) = v := by
        funext j
        simp [x, Fin.append_right]
      rw [eq]
      exact hv
  have fr := ((D.field.core.real_domain_product _).mp (h.inside x hx)).2
  have eq : (fun j => D.inputAt E h x (Fin.natAdd D.n j)) = fun j => v (Fin.cast hk j) := by
    funext j
    rw [h.read_free hk x j]
    simp [x, Fin.append_right]
  rw [← eq]
  exact fr

namespace Segment

/-- Near the completed hits the free room of the start contains the power ball of
the star condition. -/
def StartRoom (C : Segment X I E) (ρ : ℕ → ℝ) : Prop :=
  ∃ (c : ℝ) (power : ℕ), 0 < c ∧ ∀ᶠ a in atTop, ∀ x : Space E.k,
    dist x (E.field.freeInput (E.anchors.point a)) < c * C.hitScale ρ a ^ power →
    (∀ j, x (E.oldFree j) = E.field.freeInput (E.anchors.point a) (E.oldFree j)) →
    segment ℝ (fun j => E.field.freeInput (E.anchors.point a) (C.oldFree j)) (fun j => x (C.oldFree j)) ⊆
      X.field.core.freeDomain → (fun j => x (Fin.cast C.sameFree j)) ∈ I.field.core.freeDomain

/-- The start reads about a free point when it reads near an anchor and the segment
from a free point with the anchor's retained free inputs stays in both free rooms. -/
theorem readsNear_of_segment (V : Segment X I E) {r ε : ℝ} {a : ℕ}
    (anc : ∀ x ∈ I.field.core.realDomain, dist (I.field.ordinaryInput x) I.b < r →
      (∀ j, dist (I.field.freeInput x (V.retention.free j))
        (I.field.freeInput (I.anchors.point a) (V.retention.free j)) < ε) → V.retention.reads x)
    (hε : 0 < ε) {w v : Space I.k} (start : w ∈ I.field.core.freeDomain)
    (retained : ∀ j, w (V.retention.free j) = I.field.freeInput (I.anchors.point a) (V.retention.free j))
    (seg : ∀ᶠ v' in 𝓝 v, segment ℝ w v' ⊆
      {u | u ∈ I.field.core.freeDomain ∧ (fun j => u (V.retention.free j)) ∈ X.field.core.freeDomain}) :
    V.ReadsNear r v := by
  unfold ReadsNear
  filter_upwards [seg] with v' hseg y hy hord hfree
  let x : Space (I.n + I.k) := Fin.append (I.field.ordinaryInput y) w
  have xo : I.field.ordinaryInput x = I.field.ordinaryInput y := by
    funext j
    simp [x, RealPacketField.ordinaryInput, Fin.append_left]
  have xf : I.field.freeInput x = w := by
    funext j
    simp [x, RealPacketField.freeInput, Fin.append_right]
  have yo : I.field.ordinaryInput y ∈ I.field.core.ordinaryDomain :=
    ((I.field.core.real_domain_product y).mp hy).1
  have hx : x ∈ I.field.core.realDomain := by
    refine (I.field.core.real_domain_product x).mpr ⟨?_, ?_⟩
    · change I.field.ordinaryInput x ∈ I.field.core.ordinaryDomain
      rw [xo]
      exact yo
    · change I.field.freeInput x ∈ I.field.core.freeDomain
      rw [xf]
      exact start
  have c₁ : ∀ᶠ z in 𝓝 x, z ∈ I.field.core.realDomain := I.field.core.realDomain_open.mem_nhds hx
  have c₂ : ∀ᶠ z in 𝓝 x, dist (I.field.ordinaryInput z) I.b < r := by
    have cont : Continuous fun z : Space (I.n + I.k) => I.field.ordinaryInput z :=
      continuous_pi fun i => continuous_apply _
    have at0 : I.field.ordinaryInput x ∈ ball I.b r := by
      rw [mem_ball, xo]
      exact hord
    exact cont.continuousAt.eventually_mem (isOpen_ball.mem_nhds at0)
  have c₃ : ∀ᶠ z in 𝓝 x, ∀ j, dist (I.field.freeInput z (V.retention.free j))
      (I.field.freeInput (I.anchors.point a) (V.retention.free j)) < ε := by
    refine eventually_all.mpr fun j => ?_
    have cont : Continuous fun z : Space (I.n + I.k) => I.field.freeInput z (V.retention.free j) :=
      continuous_apply _
    have at0 : I.field.freeInput x (V.retention.free j) ∈
        ball (I.field.freeInput (I.anchors.point a) (V.retention.free j)) ε := by
      rw [mem_ball, xf, retained j, dist_self]
      exact hε
    exact cont.continuousAt.eventually_mem (isOpen_ball.mem_nhds at0)
  have near : ∀ᶠ z in 𝓝 x, V.retention.reads z := by
    filter_upwards [c₁, c₂, c₃] with z h₁ h₂ h₃
    exact anc z h₁ h₂ h₃
  have readx : V.retention.reads x := near.self_of_nhds
  refine V.retention.reads_of_free_segment near (xo.symm) ⟨?_, ?_⟩ ?_
  · rw [xo]
    exact yo
  · exact ((X.field.core.real_domain_product _).mp readx.1).1
  · rw [xf, hfree]
    exact hseg

set_option maxHeartbeats 1000000 in
/-- The room of the end from the room where the start reads, the power ball of the
start, and the retained free inputs of the hits read at the anchors of the start. -/
theorem keepsRoom_of_readsRoom (V : Segment X I E) {ρ : ℕ → ℝ} (room : V.ReadsRoom)
    (start : V.StartRoom ρ) (unit : ∀ᶠ a in atTop, 0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1)
    (anchors : ∀ᶠ a in atTop, ∀ j, E.field.freeInput (E.anchors.point a) (V.oldFree j) =
      I.field.freeInput (I.anchors.point (I.indexAt E V.earlier a)) (V.retention.free j)) :
    V.KeepsRoom ρ := by
  obtain ⟨r, s, _, hs, anc, room⟩ := room
  obtain ⟨c, power, hc, startRoom⟩ := start
  refine ⟨min c s, power, lt_min hc hs, ?_⟩
  have ht := (Endpoint.indexAt_strictMono V.earlier).tendsto_atTop
  filter_upwards [room, startRoom, unit, anchors, ht.eventually anc] with a hR hS hu hA hAnc x near frozen seg
  obtain ⟨ε, hε, f⟩ := hAnc
  set Aa : Space E.k := E.field.freeInput (E.anchors.point a) with hAa
  have powLe : V.hitScale ρ a ^ power ≤ 1 := pow_le_one₀ hu.1.le hu.2
  have powNonneg : 0 ≤ V.hitScale ρ a ^ power := pow_nonneg hu.1.le _
  have along : ∀ y ∈ segment ℝ Aa x,
      dist y Aa < min c s * V.hitScale ρ a ^ power ∧
      (∀ j, y (E.oldFree j) = Aa (E.oldFree j)) ∧
      segment ℝ (fun j => Aa (V.oldFree j)) (fun j => y (V.oldFree j)) ⊆ X.field.core.freeDomain := by
    rintro y ⟨α, β, hα, hβ, hαβ, rfl⟩
    have hα' : α = 1 - β := by linarith
    refine ⟨?_, fun j => ?_, ?_⟩
    · have eq : α • Aa + β • x - Aa = β • (x - Aa) := by
        rw [hα', sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ, ← dist_eq_norm]
      calc β * dist x Aa ≤ 1 * dist x Aa := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < _ := by rw [one_mul]; exact near
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [frozen j, ← add_mul, hαβ, one_mul]
    · refine ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) ?_).trans seg
      refine ⟨α, β, hα, hβ, hαβ, ?_⟩
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have small : ∀ y, dist y Aa < min c s * V.hitScale ρ a ^ power →
      dist y Aa < c * V.hitScale ρ a ^ power ∧ dist y Aa < s := by
    intro y hy
    refine ⟨hy.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) powNonneg), ?_⟩
    calc dist y Aa < min c s * V.hitScale ρ a ^ power := hy
      _ ≤ s * 1 := mul_le_mul (min_le_right _ _) powLe powNonneg hs.le
      _ = s := mul_one s
  have inStart : ∀ y ∈ segment ℝ Aa x, (fun j => y (Fin.cast V.sameFree j)) ∈ I.field.core.freeDomain := by
    intro y hy
    obtain ⟨d, fr, sg⟩ := along y hy
    exact hS y (small y d).1 fr sg
  have xin := right_mem_segment ℝ Aa x
  refine hR x (small x (along x xin).1).2 (inStart x xin) ?_
  let G : Set (Space I.k) :=
    {u | u ∈ I.field.core.freeDomain ∧ (fun j => u (V.retention.free j)) ∈ X.field.core.freeDomain}
  have hG : IsOpen G := I.field.core.freeDomain_open.inter
    (X.field.core.freeDomain_open.preimage (continuous_pi fun j => continuous_apply _))
  have segG : segment ℝ (fun j => Aa (Fin.cast V.sameFree j)) (fun j => x (Fin.cast V.sameFree j)) ⊆ G := by
    rintro u ⟨α, β, hα, hβ, hαβ, rfl⟩
    have mem : α • Aa + β • x ∈ segment ℝ Aa x := ⟨α, β, hα, hβ, hαβ, rfl⟩
    obtain ⟨_, _, sg⟩ := along _ mem
    refine ⟨inStart _ mem, sg (right_mem_segment ℝ _ _)⟩
  exact readsNear_of_segment V f hε (inStart Aa (left_mem_segment ℝ Aa x)) (fun j => hA j)
    (segment_eventually_subset hG segG)

#print axioms segment_eventually_subset
#print axioms Endpoint.Earlier.free_mem
#print axioms readsNear_of_segment
#print axioms keepsRoom_of_readsRoom

end Segment

end Hilbert16.CleanRoom
