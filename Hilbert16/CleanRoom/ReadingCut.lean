import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadingNeighborhood
import Hilbert16.CleanRoom.ReadingProduct
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
/-! # Restriction to the product with the retained readings

Select the common tail and restrict all slots to the same product.
The available power exponent is unchanged because the new restriction
contains a fixed neighborhood on the original free slice.
Source: `04-calculus.tex:223–241,1107–1137`, `05-elimination.tex:383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n f pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {ρ : ℕ → ℝ}

theorem RoomIn.cut_of_fixed_radius {a : ℕ → Space (n + k)} {s : ℕ → ℕ}
    {free : Fin f → Fin k} {U W : Set (Space (n + k))} {δ : ℝ}
    (room : RoomIn a ρ pw (frozenSlice free a) U)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (pos : 0 < δ)
    (cut : ∀ᶠ i in atTop, ∀ x ∈ U, dist x (a i) < δ → x ∈ frozenSlice free a i → x ∈ W)
    (large : Tendsto s atTop atTop) :
    RoomIn (a ∘ s) (ρ ∘ s) pw (frozenSlice free (a ∘ s)) W := by
  suffices RoomIn a ρ pw (frozenSlice free a) W from this.reindex large
  obtain ⟨c, hc, ev⟩ := room
  have hp := lt_min hc pos
  refine ⟨min c δ, hp, ?_⟩
  filter_upwards [ev, cut, unit] with i hi test hρ x hx
  refine test x (hi (mem_region_of_le (pow_nonneg hρ.1.le _) (min_le_left _ _) hx)) ?_ hx.2
  exact (mem_ball.mp hx.1).trans_le
    ((mul_le_of_le_one_right hp.le (pow_le_one₀ hρ.1.le hρ.2)).trans (min_le_right _ _))

theorem Segment.reading_cut (V : Segment X I E) (calculus : Packages.FormulaPacketClosure source)
    (fixed : ∀ᶠ t in atTop, ∀ j,
      V.atStart (E.anchors.point t) (Fin.natAdd I.n (V.retention.free j)) =
        I.anchors.point (I.indexAt E V.earlier t) (Fin.natAdd I.n (V.retention.free j)))
    (room : RoomIn E.anchors.point ρ pw (frozenSlice V.oldFree E.anchors.point)
      E.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∃ (s : ℕ → ℕ) (U : Set (Space E.n)) (W : Set (Space E.k)),
      StrictMono s ∧ Stage.cuttable E.slots U W ∧
      (∀ a, E.anchors.point (s a) ∈ productSet U W) ∧
      (∀ x ∈ productSet U W, V.retention.reads (V.atStart x)) ∧
      RoomIn (E.anchors.point ∘ s) (ρ ∘ s) pw (frozenSlice V.oldFree (E.anchors.point ∘ s))
        (productSet U W) ∧
      ∃ σ r : ℝ, 0 < σ ∧ 0 < r ∧
      (∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ I.field.core.realDomain, dist (I.field.ordinaryInput x) I.b < r →
        (∀ j, dist (I.field.freeInput x (V.retention.free j))
          (I.field.freeInput (I.anchors.point a) (V.retention.free j)) < ε) → V.retention.reads x) ∧
      ∀ᶠ t in atTop, ∀ v ∈ E.field.core.freeDomain,
        dist v (E.field.freeInput (E.anchors.point t)) < σ →
        (∀ᶠ v' in 𝓝 (fun j => v (Fin.cast V.sameFree j)), ∀ y ∈ I.field.core.realDomain,
          dist (I.field.ordinaryInput y) I.b < r → I.field.freeInput y = v' → V.retention.reads y) →
        v ∈ W := by
  obtain ⟨c, r, hc, hr, anchors, ordinary, tail⟩ := V.readings_near_at fixed
  obtain ⟨U, W, δ, inside, reads, pos, cut, hδ, inU, charW⟩ :=
    product_reading_room_at E.anchors V.oldFree (fun x => V.retention.reads (V.atStart x)) c hc tail
  have rc : ∀ᶠ t in atTop, ∀ v ∈ E.field.core.freeDomain,
      dist v (E.field.freeInput (E.anchors.point t)) < δ →
      (∀ᶠ v' in 𝓝 (fun j => v (Fin.cast V.sameFree j)), ∀ y ∈ I.field.core.realDomain,
        dist (I.field.ordinaryInput y) I.b < r → I.field.freeInput y = v' → V.retention.reads y) →
      v ∈ W := by
    have ord : ∀ᶠ t in atTop, dist (E.field.ordinaryInput (E.anchors.point t)) E.b < δ :=
      E.anchors.ordinary_converges.eventually (ball_mem_nhds _ pos)
    filter_upwards [ordinary, ord] with t hord ho v hv near rd
    apply charW v hv
    have cont : Tendsto (fun v' : Space E.k => fun j => v' (Fin.cast V.sameFree j)) (𝓝 v)
        (𝓝 (fun j => v (Fin.cast V.sameFree j))) :=
      (continuous_pi fun j => continuous_apply _).tendsto v
    filter_upwards [cont.eventually rd, ball_mem_nhds v pos, E.field.core.freeDomain_open.mem_nhds hv]
      with v' h₁ h₂ h₃ x hxU hxv
    have hx : x ∈ E.field.core.realDomain :=
      (E.field.core.real_domain_product x).mpr ⟨(inU _ hxU).1, by
        change packetFreeInput x ∈ E.field.core.freeDomain
        rw [hxv]
        exact h₃⟩
    have close : dist x (E.anchors.point t) < c := by
      rw [dist_pi_lt_iff hc]
      intro l
      refine Fin.addCases (fun i => ?_) (fun j => ?_) l
      · have d₁ := dist_le_pi_dist (packetOrdinaryInput x) E.b i
        have d₂ := dist_le_pi_dist (E.field.ordinaryInput (E.anchors.point t)) E.b i
        have o := (inU _ hxU).2
        change dist (packetOrdinaryInput x i) (E.field.ordinaryInput (E.anchors.point t) i) < c
        calc dist (packetOrdinaryInput x i) (E.field.ordinaryInput (E.anchors.point t) i)
            ≤ dist (packetOrdinaryInput x i) (E.b i) + dist (E.field.ordinaryInput (E.anchors.point t) i) (E.b i) :=
              dist_triangle_right _ _ _
          _ < 2 * δ + δ := add_lt_add (d₁.trans_lt o) (d₂.trans_lt ho)
          _ = c := by rw [hδ]; ring
      · have d₁ := dist_le_pi_dist v' v j
        have d₂ := dist_le_pi_dist v (E.field.freeInput (E.anchors.point t)) j
        have e : x (Fin.natAdd E.n j) = v' j := congrFun hxv j
        change dist (x (Fin.natAdd E.n j)) (E.field.freeInput (E.anchors.point t) j) < c
        rw [e]
        calc dist (v' j) (E.field.freeInput (E.anchors.point t) j)
            ≤ dist (v' j) (v j) + dist (v j) (E.field.freeInput (E.anchors.point t) j) := dist_triangle _ _ _
          _ < δ + δ := add_lt_add (d₁.trans_lt (mem_ball.mp h₂)) (d₂.trans_lt near)
          _ ≤ c := by rw [hδ]; linarith
    apply h₁ (V.atStart x) (V.earlier.inside x hx) (hord x hx close)
    funext j
    change V.atStart x (Fin.natAdd I.n j) = v' (Fin.cast V.sameFree j)
    rw [Segment.atStart, V.earlier.read_free V.sameFree]
    exact congrFun hxv (Fin.cast V.sameFree j)
  have hits : ∀ᶠ i in atTop, E.anchors.point i ∈ productSet U W := by
    filter_upwards [cut] with i test
    exact test _ (E.anchors.admissible i) (by simpa) (fun _ => rfl)
  obtain ⟨N, tail⟩ := eventually_atTop.mp hits
  let s := fun i : ℕ => i + N
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h _
  have points (i : ℕ) : E.anchors.point (s i) ∈ productSet U W := tail _ (Nat.le_add_left _ _)
  have narrow := (calculus.1 (E.history.subsequence s hs).endpoint).2.2 U W inside points
  exact ⟨s, U, W, hs, narrow, points, reads, room.cut_of_fixed_radius unit pos cut hs.tendsto_atTop,
    δ, r, pos, hr, anchors, rc⟩

#print axioms RoomIn.cut_of_fixed_radius
#print axioms Segment.reading_cut

end Hilbert16.CleanRoom
