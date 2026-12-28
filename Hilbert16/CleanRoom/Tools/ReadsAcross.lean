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
import Hilbert16.CleanRoom.PrefixNear
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadingCut
import Hilbert16.CleanRoom.ReadingProduct
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
/-! # Retained readings across the free inputs outside a chosen family

A retest reads the retained chart near the anchors. Across the free inputs
outside a chosen family it reads it at every value in a power box about the
anchor values, the chosen ones near the anchor; the whole family needs only the
readings of the start. The neighbourhood of the readings at the anchors of the
end follows as it does from the readings of the start.
Source: `05-elimination.tex:84–98,233–245,254–262,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

namespace Retention

/-- The retained readings at every value of the retained free inputs in a
power box about the anchor values, the chosen ones near the anchor. -/
def ReadsAcross (p : Retention X I) {kF : ℕ} (fr : Fin kF → Fin X.k) (w : ℕ → ℝ) (π : ℕ) : Prop :=
  ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
    ∀ x ∈ I.field.core.realDomain, dist (I.field.ordinaryInput x) I.b < r →
    (∀ j, dist (I.field.freeInput x (p.free (fr j)))
      (I.field.freeInput (I.anchors.point a) (p.free (fr j))) < ε) →
    (∀ j, dist (I.field.freeInput x (p.free j))
      (I.field.freeInput (I.anchors.point a) (p.free j)) < c * w a ^ π) →
    p.reads x

/-- With the whole family held, the readings of a start suffice. -/
theorem Starts.readsAcross_id {p : Retention X I} {s : ℕ → ℕ} (start : p.Starts s) (w : ℕ → ℝ) (π : ℕ) :
    p.ReadsAcross id w π := by
  obtain ⟨r, hr, read⟩ := start.readings
  refine ⟨r, 1, hr, one_pos, read.mono fun a h => ?_⟩
  obtain ⟨ε, hε, applyAt⟩ := h
  exact ⟨ε, hε, fun x hx ord near _ => applyAt x hx ord near⟩

/-- Readings across a family give readings near the anchors. -/
theorem ReadsAcross.readings {p : Retention X I} {kF : ℕ} {fr : Fin kF → Fin X.k} {w : ℕ → ℝ} {π : ℕ}
    (across : p.ReadsAcross fr w π) (pos : ∀ᶠ a in atTop, 0 < w a) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ I.field.core.realDomain, dist (I.field.ordinaryInput x) I.b < r →
      (∀ j, dist (I.field.freeInput x (p.free j))
        (I.field.freeInput (I.anchors.point a) (p.free j)) < ε) → p.reads x := by
  obtain ⟨r, c, hr, hc, ev⟩ := across
  refine ⟨r, hr, ?_⟩
  filter_upwards [ev, pos] with a ha hw
  obtain ⟨ε, hε, applyAt⟩ := ha
  have box : 0 < c * w a ^ π := mul_pos hc (pow_pos hw π)
  refine ⟨min ε (c * w a ^ π), lt_min hε box, fun x hx ord near => applyAt x hx ord
    (fun j => (near (fr j)).trans_le (min_le_left _ _)) (fun j => (near j).trans_le (min_le_right _ _))⟩

end Retention

namespace Segment

theorem readings_near_at_across (V : Segment X I E) {kF : ℕ} {fr : Fin kF → Fin X.k}
    {w : ℕ → ℝ} {π : ℕ} (across : V.retention.ReadsAcross fr w π) (pos : ∀ᶠ a in atTop, 0 < w a)
    (fixed : ∀ᶠ t in atTop, ∀ j,
      V.atStart (E.anchors.point t) (Fin.natAdd I.n (V.retention.free j)) =
        I.anchors.point (I.indexAt E V.earlier t) (Fin.natAdd I.n (V.retention.free j))) :
    ∃ c r c₀ : ℝ, 0 < c ∧ 0 < r ∧ 0 < c₀ ∧
      (∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ I.field.core.realDomain, dist (I.field.ordinaryInput x) I.b < r →
        (∀ j, dist (I.field.freeInput x (V.retention.free j))
          (I.field.freeInput (I.anchors.point a) (V.retention.free j)) < ε) → V.retention.reads x) ∧
      (∀ᶠ t in atTop, ∀ x ∈ E.field.core.realDomain, dist x (E.anchors.point t) < c →
        dist (I.field.ordinaryInput (V.atStart x)) I.b < r) ∧
      (∀ᶠ t in atTop, ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ E.field.core.realDomain, dist x (E.anchors.point t) < c →
        (∀ j, dist (E.field.freeInput x (V.oldFree j))
          (E.field.freeInput (E.anchors.point t) (V.oldFree j)) < ε) →
        V.retention.reads (V.atStart x)) ∧
      ∀ᶠ t in atTop, ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ E.field.core.realDomain, dist x (E.anchors.point t) < c →
        (∀ j, dist (E.field.freeInput x (V.oldFree (fr j)))
          (E.field.freeInput (E.anchors.point t) (V.oldFree (fr j))) < ε) →
        (∀ j, dist (E.field.freeInput x (V.oldFree j))
          (E.field.freeInput (E.anchors.point t) (V.oldFree j)) < c₀ * w (I.indexAt E V.earlier t) ^ π) →
        V.retention.reads (V.atStart x) := by
  obtain ⟨r, c₀, hr, hc₀, raw⟩ := across
  have read := Retention.ReadsAcross.readings ⟨r, c₀, hr, hc₀, raw⟩ pos
  obtain ⟨r', hr', read'⟩ := read
  obtain ⟨c, hc, near⟩ := V.earlier.near_anchors (half_pos hr)
  have ht := (Endpoint.indexAt_strictMono V.earlier).tendsto_atTop
  have limits : ∀ᶠ a in atTop, dist (I.field.ordinaryInput (I.anchors.point a)) I.b < r / 2 :=
    I.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hr))
  have ordinary : ∀ᶠ t in atTop, ∀ x ∈ E.field.core.realDomain, dist x (E.anchors.point t) < c →
      dist (I.field.ordinaryInput (V.atStart x)) I.b < r := by
    filter_upwards [ht.eventually limits, near] with t lim close x hx small
    have le : dist (I.field.ordinaryInput (V.atStart x))
        (I.field.ordinaryInput (I.anchors.point (I.indexAt E V.earlier t))) ≤
        dist (V.atStart x) (I.anchors.point (I.indexAt E V.earlier t)) :=
      (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist _ _ (Fin.castAdd I.k i)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (le.trans_lt (close x hx small)) lim).trans_eq (add_halves r))
  have freeAt (t : ℕ) (eq : ∀ j, V.atStart (E.anchors.point t) (Fin.natAdd I.n (V.retention.free j)) =
        I.anchors.point (I.indexAt E V.earlier t) (Fin.natAdd I.n (V.retention.free j)))
      (x : Space (E.n + E.k)) (j : Fin X.k) :
      dist (I.field.freeInput (V.atStart x) (V.retention.free j))
        (I.field.freeInput (I.anchors.point (I.indexAt E V.earlier t)) (V.retention.free j)) =
      dist (E.field.freeInput x (V.oldFree j)) (E.field.freeInput (E.anchors.point t) (V.oldFree j)) := by
    change dist (V.atStart x (Fin.natAdd I.n (V.retention.free j)))
      (I.anchors.point _ (Fin.natAdd I.n (V.retention.free j))) = _
    rw [← eq, atStart, V.earlier.read_free V.sameFree, V.earlier.read_free V.sameFree]
    rfl
  have readAll : ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ I.field.core.realDomain, dist (I.field.ordinaryInput x) I.b < r →
      (∀ j, dist (I.field.freeInput x (V.retention.free j))
        (I.field.freeInput (I.anchors.point a) (V.retention.free j)) < ε) → V.retention.reads x := by
    filter_upwards [raw, pos] with a ha hw
    obtain ⟨ε, hε, applyAt⟩ := ha
    have box : 0 < c₀ * w a ^ π := mul_pos hc₀ (pow_pos hw π)
    exact ⟨min ε (c₀ * w a ^ π), lt_min hε box, fun x hx ord close => applyAt x hx ord
      (fun j => (close (fr j)).trans_le (min_le_left _ _)) (fun j => (close j).trans_le (min_le_right _ _))⟩
  refine ⟨c, r, c₀, hc, hr, hc₀, readAll, ordinary, ?_, ?_⟩
  · filter_upwards [fixed, ht.eventually readAll, ordinary] with t eq h ord
    obtain ⟨ε, hε, applyAt⟩ := h
    refine ⟨ε, hε, fun x hx small free => applyAt _ (V.earlier.inside _ hx) (ord x hx small) fun j => ?_⟩
    rw [freeAt t eq x j]
    exact free j
  · filter_upwards [fixed, ht.eventually raw, ordinary] with t eq h ord
    obtain ⟨ε, hε, applyAt⟩ := h
    refine ⟨ε, hε, fun x hx small held box => applyAt _ (V.earlier.inside _ hx) (ord x hx small)
      (fun j => ?_) (fun j => ?_)⟩
    · rw [freeAt t eq x (fr j)]
      exact held j
    · rw [freeAt t eq x j]
      exact box j

theorem reading_cut_across (V : Segment X I E) (calculus : Packages.FormulaPacketClosure source)
    {kF : ℕ} {fr : Fin kF → Fin X.k} {w : ℕ → ℝ} {π pw : ℕ} {ρ : ℕ → ℝ}
    (across : V.retention.ReadsAcross fr w π) (posW : ∀ᶠ a in atTop, 0 < w a)
    (scale : ρ = w ∘ I.indexAt E V.earlier) (large : π ≤ pw)
    (fixed : ∀ᶠ t in atTop, ∀ j,
      V.atStart (E.anchors.point t) (Fin.natAdd I.n (V.retention.free j)) =
        I.anchors.point (I.indexAt E V.earlier t) (Fin.natAdd I.n (V.retention.free j)))
    (room : RoomIn E.anchors.point ρ pw (frozenSlice (fun j => V.oldFree (fr j)) E.anchors.point)
      E.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∃ (s : ℕ → ℕ) (U : Set (Space E.n)) (W : Set (Space E.k)),
      StrictMono s ∧ Stage.cuttable E.slots U W ∧
      (∀ a, E.anchors.point (s a) ∈ productSet U W) ∧
      (∀ x ∈ productSet U W, V.retention.reads (V.atStart x)) ∧
      RoomIn (E.anchors.point ∘ s) (ρ ∘ s) pw (frozenSlice (fun j => V.oldFree (fr j)) (E.anchors.point ∘ s))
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
  obtain ⟨c, r, c₀, hc, hr, hc₀, anchors, ordinary, tail, acrossE⟩ :=
    V.readings_near_at_across across posW fixed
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
  have ordA : ∀ᶠ t in atTop, dist (E.field.ordinaryInput (E.anchors.point t)) E.b < δ :=
    E.anchors.ordinary_converges.eventually (ball_mem_nhds _ pos)
  have selRoom : RoomIn E.anchors.point ρ pw (frozenSlice (fun j => V.oldFree (fr j)) E.anchors.point)
      (productSet U W) := by
    obtain ⟨cR, hcR, evR⟩ := room
    have hδ2 : 0 < δ / 2 := half_pos pos
    let c₁ := min (min cR (c₀ / 2)) (δ / 2)
    have hc₁ : 0 < c₁ := lt_min (lt_min hcR (half_pos hc₀)) hδ2
    refine ⟨c₁, hc₁, ?_⟩
    have idx := (Endpoint.indexAt_strictMono V.earlier).tendsto_atTop
    filter_upwards [evR, cut, acrossE, unit, ordA, idx.eventually posW] with t hR hcut hA hu ho hw x hx
    have hρ : 0 ≤ ρ t ^ pw := pow_nonneg hu.1.le pw
    have hreal : x ∈ E.field.core.realDomain :=
      hR (mem_region_of_le hρ ((min_le_left _ _).trans (min_le_left _ _)) hx)
    have rad : c₁ * ρ t ^ pw ≤ δ / 2 :=
      (mul_le_of_le_one_right hc₁.le (pow_le_one₀ hu.1.le hu.2)).trans (min_le_right _ _)
    have near : dist x (E.anchors.point t) < δ / 2 := (mem_ball.mp hx.1).trans_le rad
    have prod := (E.field.core.real_domain_product x).mp hreal
    have prodA := (E.field.core.real_domain_product _).mp (E.anchors.admissible t)
    -- the ordinary part lies in U: compare with the point carrying the free inputs of the anchor
    let xt : Space (E.n + E.k) := Fin.append (packetOrdinaryInput x) (packetFreeInput (E.anchors.point t))
    have xtReal : xt ∈ E.field.core.realDomain := by
      refine (E.field.core.real_domain_product xt).mpr ⟨?_, ?_⟩
      · change (fun j => xt (Fin.castAdd E.k j)) ∈ _
        simp only [xt, Fin.append_left]
        exact prod.1
      · change (fun j => xt (Fin.natAdd E.n j)) ∈ _
        simp only [xt, Fin.append_right]
        exact prodA.2
    have xtNear : dist xt (E.anchors.point t) < δ := by
      rw [dist_pi_lt_iff pos]
      intro l
      refine Fin.addCases (fun i => ?_) (fun j => ?_) l
      · simp only [xt, Fin.append_left]
        exact (dist_le_pi_dist x _ (Fin.castAdd E.k i)).trans_lt (near.trans (half_lt_self pos))
      · simp only [xt, Fin.append_right]
        change dist (E.anchors.point t (Fin.natAdd E.n j)) (E.anchors.point t (Fin.natAdd E.n j)) < δ
        rw [dist_self]
        exact pos
    have xtSlice : xt ∈ frozenSlice V.oldFree E.anchors.point t := by
      intro j
      simp only [xt, Fin.append_right]
      rfl
    have inUW := hcut xt xtReal xtNear xtSlice
    have ordU : (fun j => x (Fin.castAdd E.k j)) ∈ U := by
      have e := inUW.1
      simp only [xt, Fin.append_left] at e
      exact e
    refine ⟨ordU, ?_⟩
    -- the free part lies in W: the start reads at every nearby free point
    obtain ⟨ε, hε, applyA⟩ := hA
    have box : 0 < c₀ * w (I.indexAt E V.earlier t) ^ π := mul_pos hc₀ (pow_pos hw π)
    let η := min (min ε (c₀ * w (I.indexAt E V.earlier t) ^ π / 2)) (δ / 2)
    have hη : 0 < η := lt_min (lt_min hε (half_pos box)) hδ2
    have freeX : (fun j => x (Fin.natAdd E.n j)) ∈ E.field.core.freeDomain := prod.2
    refine charW _ freeX ?_
    filter_upwards [ball_mem_nhds _ hη, E.field.core.freeDomain_open.mem_nhds freeX] with v' hv' hvD y hyU hyv
    have yReal : y ∈ E.field.core.realDomain :=
      (E.field.core.real_domain_product y).mpr ⟨(inU _ hyU).1, by
        change packetFreeInput y ∈ E.field.core.freeDomain
        rw [hyv]
        exact hvD⟩
    have coord (j : Fin E.k) : dist (y (Fin.natAdd E.n j)) (E.anchors.point t (Fin.natAdd E.n j)) <
        η + dist x (E.anchors.point t) := by
      have e : y (Fin.natAdd E.n j) = v' j := congrFun hyv j
      rw [e]
      calc dist (v' j) (E.anchors.point t (Fin.natAdd E.n j))
          ≤ dist (v' j) (x (Fin.natAdd E.n j)) + dist (x (Fin.natAdd E.n j)) (E.anchors.point t (Fin.natAdd E.n j)) :=
            dist_triangle _ _ _
        _ < η + dist x (E.anchors.point t) :=
            add_lt_add_of_lt_of_le ((dist_le_pi_dist v' _ j).trans_lt (mem_ball.mp hv'))
              (dist_le_pi_dist x _ _)
    have scaleT : ρ t = w (I.indexAt E V.earlier t) := congrFun scale t
    refine applyA y yReal ?_ (fun j => ?_) (fun j => ?_)
    · rw [dist_pi_lt_iff hc]
      intro l
      refine Fin.addCases (fun i => ?_) (fun j => ?_) l
      · have d₁ := dist_le_pi_dist (packetOrdinaryInput y) E.b i
        have d₂ := dist_le_pi_dist (E.field.ordinaryInput (E.anchors.point t)) E.b i
        have o := (inU _ hyU).2
        change dist (packetOrdinaryInput y i) (E.field.ordinaryInput (E.anchors.point t) i) < c
        calc dist (packetOrdinaryInput y i) (E.field.ordinaryInput (E.anchors.point t) i)
            ≤ dist (packetOrdinaryInput y i) (E.b i) + dist (E.field.ordinaryInput (E.anchors.point t) i) (E.b i) :=
              dist_triangle_right _ _ _
          _ < 2 * δ + δ := add_lt_add (d₁.trans_lt o) (d₂.trans_lt ho)
          _ = c := by rw [hδ]; ring
      · calc dist (y (Fin.natAdd E.n j)) (E.anchors.point t (Fin.natAdd E.n j))
            < η + dist x (E.anchors.point t) := coord j
          _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_right _ _) near.le
          _ ≤ c := by rw [hδ]; linarith
    · have held : x (Fin.natAdd E.n (V.oldFree (fr j))) = E.anchors.point t (Fin.natAdd E.n (V.oldFree (fr j))) :=
        hx.2 j
      have e : y (Fin.natAdd E.n (V.oldFree (fr j))) = v' (V.oldFree (fr j)) := congrFun hyv _
      change dist (y (Fin.natAdd E.n (V.oldFree (fr j)))) (E.anchors.point t (Fin.natAdd E.n (V.oldFree (fr j)))) < ε
      rw [e, ← held]
      exact ((dist_le_pi_dist v' _ (V.oldFree (fr j))).trans_lt (mem_ball.mp hv')).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))
    · change dist (y (Fin.natAdd E.n (V.oldFree j))) (E.anchors.point t (Fin.natAdd E.n (V.oldFree j))) <
        c₀ * w (I.indexAt E V.earlier t) ^ π
      have pw_le : ρ t ^ pw ≤ ρ t ^ π := pow_le_pow_of_le_one hu.1.le hu.2 large
      calc dist (y (Fin.natAdd E.n (V.oldFree j))) (E.anchors.point t (Fin.natAdd E.n (V.oldFree j)))
          < η + dist x (E.anchors.point t) := coord _
        _ ≤ c₀ * w (I.indexAt E V.earlier t) ^ π / 2 + c₀ / 2 * ρ t ^ pw :=
            add_le_add ((min_le_left _ _).trans (min_le_right _ _))
              ((mem_ball.mp hx.1).le.trans (mul_le_mul_of_nonneg_right
                ((min_le_left _ _).trans (min_le_right _ _)) hρ))
        _ ≤ c₀ * w (I.indexAt E V.earlier t) ^ π / 2 + c₀ / 2 * ρ t ^ π :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left pw_le (half_pos hc₀).le)
        _ = c₀ * w (I.indexAt E V.earlier t) ^ π := by rw [scaleT]; ring
  exact ⟨s, U, W, hs, narrow, points, reads, selRoom.reindex hs.tendsto_atTop,
    δ, r, pos, hr, anchors, rc⟩

end Segment

#print axioms Retention.Starts.readsAcross_id
#print axioms Retention.ReadsAcross.readings
#print axioms Segment.readings_near_at_across
#print axioms Segment.reading_cut_across

end Hilbert16.CleanRoom
