import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AlignedSectionReferences
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.KeepsFromReads
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The free room of a copied start

The start of a lift is the section of a copy of the start of a response. Its free
room contains the power ball of the star condition about its anchors: the copy has
the fields of the start of the response, the anchors of the copy are the starts of
the hits of the response, and the free room of the end of the response contains
that ball by its room. Source: `05-elimination.tex:84–98,233–262,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Near the anchors of the start, its free room contains the power ball of the
star condition: free points with the original free inputs of the anchor whose
retained free inputs are joined to those of the anchor inside the old free room. -/
def Retention.StartRoom {W U : Endpoint source} (q : Retention W U) (σ : ℕ → ℝ) : Prop :=
  ∃ (c : ℝ) (power : ℕ), 0 < c ∧ ∀ᶠ a in atTop, ∀ u : Space U.k,
    dist u (U.field.freeInput (U.anchors.point a)) < c * σ a ^ power →
    (∀ j, u (U.oldFree j) = U.field.freeInput (U.anchors.point a) (U.oldFree j)) →
    segment ℝ (fun j => U.field.freeInput (U.anchors.point a) (q.free j)) (fun j => u (q.free j)) ⊆
      W.field.core.freeDomain → u ∈ U.field.core.freeDomain

theorem dist_comp_cast {a c : ℕ} (h : a = c) (f g : Space c) :
    dist (fun j : Fin a => f (Fin.cast h j)) (fun j => g (Fin.cast h j)) = dist f g := by
  subst h
  rfl

theorem embedding_val_at_cast {a c a' c' : ℕ} {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'}
    (ha : a = a') (hc : c = c') (h : HEq f g) (i : Fin a) (j : Fin a') (hij : i.val = j.val) :
    (f i).val = (g j).val := by
  subst ha
  subst hc
  cases h
  obtain rfl : i = j := Fin.ext hij
  rfl

/-- The free inputs of the anchors of a section are those of the anchors of the
restriction. -/
theorem SectionOf.anchor_free {V J : Endpoint source} (sec : SectionOf V J) (a : ℕ) (j : Fin J.k) :
    V.field.freeInput (V.anchors.point a) (Fin.cast sec.2.1.symm j) =
      J.field.freeInput (J.anchors.point a) j := by
  have h := sec.anchor_inclusion a (Fin.natAdd J.n j)
  rw [SectionOf.index_id sec] at h
  have inc : sec.inclusion (Fin.natAdd J.n j) = Fin.natAdd V.n (Fin.cast sec.2.1.symm j) := by
    unfold SectionOf.inclusion
    rw [Fin.addCases_right]
  rw [inc] at h
  exact h

/-- A restriction keeps the free room near its anchors. -/
theorem SectionOf.keepsFreeDomain {V J : Endpoint source} (sec : SectionOf V J) : V.KeepsFreeDomain J := by
  refine sec.2.2.2.1.keepsFreeDomain ?_
  rw [sec.2.2.2.2, List.drop_left]
  intro i hi
  rw [List.mem_singleton] at hi
  subst hi
  simp [Instruction.noCut]

set_option maxHeartbeats 2000000 in
/-- The start room of a section of a copy of the start of a response, from the room
of the response. -/
theorem Retention.startRoom_of_copy {J K E' W W' U' K' : Endpoint source}
    (Wr : Segment J K E') (hitsWr : Wr.Hits) {ρ : ℕ → ℝ} (room : Wr.KeepsRoom ρ)
    (units : ∀ᶠ a in atTop, 0 < Wr.hitScale ρ a ∧ Wr.hitScale ρ a ≤ 1)
    {c : ℕ → ℕ} (hc : StrictMono c)
    (refI : K.FieldsAt K' (Wr.atStart ∘ E'.anchors.point ∘ c) (K.indexAt E' Wr.earlier ∘ c))
    (secU : SectionOf U' K') (sect : SectionOf W J) {x' : ℕ → Space (W.n + W.k)} {t' : ℕ → ℕ}
    (Wref : W.FieldsAt W' x' t') (q : Retention W' U') (free : HEq q.free Wr.retention.free) :
    q.StartRoom (Wr.hitScale ρ ∘ c) := by
  obtain ⟨BK, HK, rfl, oldK, pointK, -⟩ := refI
  obtain ⟨BW, HW, rfl, -, -, -⟩ := Wref
  obtain ⟨cr, pr, hcr, roomE⟩ := room
  refine ⟨cr, pr, hcr, ?_⟩
  -- sizes
  have hUK : U'.k = K.k := secU.2.1
  have hUE : U'.k = E'.k := hUK.trans Wr.sameFree
  have hWJ : W.k = J.k := sect.2.1
  -- the old free inputs
  obtain ⟨hk₁, old₁⟩ := secU.2.2.2.1.oldFree
  obtain ⟨hk₂, old₂⟩ := Wr.earlier.oldFree
  have oldEq (j) : Fin.cast hUE (U'.oldFree j) = E'.oldFree j := by
    apply Fin.ext
    have e₁ := congrArg Fin.val (old₁ j)
    have e₂ := congrArg Fin.val (old₂ j)
    simp only [Fin.val_cast] at e₁ e₂ ⊢
    rw [e₁, ← e₂]
    exact congrArg Fin.val (DFunLike.congr_fun oldK j)
  -- the retained free inputs
  have freeEq (i : Fin W.k) : Fin.cast hUE (q.free i) = Wr.oldFree (Fin.cast hWJ i) := by
    apply Fin.ext
    simp only [Fin.val_cast, Segment.oldFree]
    exact embedding_val_at_cast hWJ hUK free i (Fin.cast hWJ i) rfl
  -- the anchors of the start are the starts of the hits of the response
  have anchorEq (a : ℕ) (j : Fin E'.k) :
      U'.field.freeInput (U'.anchors.point a) (Fin.cast hUE.symm j) =
        E'.field.freeInput (E'.anchors.point (c a)) j := by
    have s := secU.anchor_free a (Fin.cast Wr.sameFree.symm j)
    have cast₁ : Fin.cast secU.2.1.symm (Fin.cast Wr.sameFree.symm j) = Fin.cast hUE.symm j :=
      Fin.ext rfl
    rw [cast₁] at s
    rw [s]
    change BK.point a (Fin.natAdd K.n (Fin.cast Wr.sameFree.symm j)) = _
    rw [pointK]
    change Wr.atStart (E'.anchors.point (c a)) (Fin.natAdd K.n (Fin.cast Wr.sameFree.symm j)) = _
    rw [Segment.atStart, Wr.earlier.read_free Wr.sameFree]
    change E'.anchors.point (c a) (Fin.natAdd E'.n (Fin.cast Wr.sameFree (Fin.cast Wr.sameFree.symm j))) =
      E'.anchors.point (c a) (Fin.natAdd E'.n j)
    rw [Fin.cast_cast, Fin.cast_eq_self]
  -- the old free room near the old anchors
  have keepW := sect.keepsFreeDomain hWJ cr
  have hidx : StrictMono (Wr.index ∘ c) := hitsWr.strict.comp hc
  filter_upwards [hc.tendsto_atTop.eventually roomE, hc.tendsto_atTop.eventually units,
    hidx.tendsto_atTop.eventually keepW] with a hR hu hK u near frozen seg
  let e : Space E'.k := fun j => u (Fin.cast hUE.symm j)
  have distE : dist e (E'.field.freeInput (E'.anchors.point (c a))) < cr * Wr.hitScale ρ (c a) ^ pr := by
    have eqA : E'.field.freeInput (E'.anchors.point (c a)) =
        fun j => U'.field.freeInput (U'.anchors.point a) (Fin.cast hUE.symm j) := by
      funext j
      rw [anchorEq]
    show dist (fun j => u (Fin.cast hUE.symm j)) _ < _
    rw [eqA, dist_comp_cast]
    exact near
  have frozenE (j) : e (E'.oldFree j) = E'.field.freeInput (E'.anchors.point (c a)) (E'.oldFree j) := by
    have back : Fin.cast hUE.symm (E'.oldFree j) = U'.oldFree j := by
      rw [← oldEq j, Fin.cast_cast, Fin.cast_eq_self]
    show u (Fin.cast hUE.symm (E'.oldFree j)) = _
    rw [back, frozen j, ← anchorEq, back]
  have powLe : Wr.hitScale ρ (c a) ^ pr ≤ 1 := pow_le_one₀ hu.1.le hu.2
  have segE : segment ℝ (fun j => E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j))
      (fun j => e (Wr.oldFree j)) ⊆ J.field.core.freeDomain := by
    rintro y ⟨α, β, hα, hβ, hαβ, rfl⟩
    -- the corresponding point of the old segment of the start
    let Y : Space W.k := α • (fun i => U'.field.freeInput (U'.anchors.point a) (q.free i)) +
      β • (fun i => u (q.free i))
    have inW : Y ∈ W.field.core.freeDomain := seg ⟨α, β, hα, hβ, hαβ, rfl⟩
    have read (j : Fin J.k) : (α • (fun j => E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j)) +
        β • (fun j => e (Wr.oldFree j))) j = Y (Fin.cast hWJ.symm j) := by
      have fe := freeEq (Fin.cast hWJ.symm j)
      rw [Fin.cast_cast, Fin.cast_eq_self] at fe
      simp only [Y, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← fe, ← anchorEq, Fin.cast_cast, Fin.cast_eq_self]
      rfl
    have yEq : (α • (fun j => E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j)) +
        β • (fun j => e (Wr.oldFree j))) = fun j => Y (Fin.cast hWJ.symm j) := funext read
    rw [yEq]
    refine hK _ ?_ fun j => ?_
    · simpa only [Fin.cast_cast, Fin.cast_eq_self] using inW
    · -- distance to the old anchor
      have hit : J.anchors.point (Wr.index (c a)) (Fin.natAdd J.n j) =
          E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j) := by
        change J.field.freeInput (J.anchors.point (Wr.index (c a))) j = _
        rw [← hitsWr.exact_hit (c a), hitsWr.explicit _ (E'.anchors.admissible (c a)) j]
      change |Y (Fin.cast hWJ.symm j) - J.anchors.point ((Wr.index ∘ c) a) (Fin.natAdd J.n j)| ≤ cr
      rw [Function.comp_apply, hit, ← read]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hα' : α = 1 - β := by linarith
      have dj : |e (Wr.oldFree j) - E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j)| < cr := by
        have d := dist_le_pi_dist e (E'.field.freeInput (E'.anchors.point (c a))) (Wr.oldFree j)
        rw [Real.dist_eq] at d
        exact d.trans_lt (distE.trans_le (mul_le_of_le_one_right hcr.le powLe))
      calc |α * E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j) + β * e (Wr.oldFree j) -
            E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j)|
          = β * |e (Wr.oldFree j) - E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j)| := by
            have eq : α * E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j) + β * e (Wr.oldFree j) -
                E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j) =
                β * (e (Wr.oldFree j) - E'.field.freeInput (E'.anchors.point (c a)) (Wr.oldFree j)) := by
              rw [hα']
              ring
            rw [eq, abs_mul, abs_of_nonneg hβ]
        _ ≤ 1 * cr := mul_le_mul (by linarith) dj.le (abs_nonneg _) zero_le_one
        _ = cr := one_mul cr
  have inE : e ∈ E'.field.core.freeDomain := hR e distE frozenE segE
  have inK := Wr.earlier.free_mem Wr.sameFree inE
  have inU := secU.2.2.2.1.free_mem secU.2.1 inK
  have eqU : u = fun j => e (Fin.cast Wr.sameFree (Fin.cast secU.2.1 j)) := by
    funext j
    show u j = u (Fin.cast hUE.symm (Fin.cast Wr.sameFree (Fin.cast secU.2.1 j)))
    exact congrArg u (Fin.ext rfl)
  rw [eqU]
  exact inU

namespace Segment

variable {X I E : Endpoint source}

/-- The retained coordinates of the starts of the hits are those of the anchors of
the start: the free inputs of the hits on the old free inputs are read at the
anchors of the start. -/
theorem anchors_of_retained (V : Segment X I E) {a : ℕ}
    (retained : V.retention.project (I.anchors.point (I.indexAt E V.earlier a)) =
      V.retention.project (V.atStart (E.anchors.point a))) (j : Fin X.k) :
    E.field.freeInput (E.anchors.point a) (V.oldFree j) =
      I.field.freeInput (I.anchors.point (I.indexAt E V.earlier a)) (V.retention.free j) := by
  have h := congrFun retained (Fin.natAdd X.n j)
  simp only [Retention.project, Fin.append_right] at h
  change E.anchors.point a (Fin.natAdd E.n (V.oldFree j)) =
    I.anchors.point (I.indexAt E V.earlier a) (Fin.natAdd I.n (V.retention.free j))
  rw [h, Segment.atStart, V.earlier.read_free V.sameFree]
  rfl

set_option maxHeartbeats 1000000 in
/-- The start room of a calculation whose hits start power close to the anchors of
the start, exactly in the retained coordinates, from the room of the start in a
scale bounded below by a power of the scale of the calculation. -/
theorem startRoom_of_moves (V : Segment X I E) {ρ σ : ℕ → ℝ} {c₀ κ K : ℝ} {p₀ L accuracy : ℕ}
    (hc₀ : 0 < c₀) (hκ : 0 < κ) (hK : 0 < K)
    (room₀ : ∀ᶠ a in atTop, ∀ u : Space I.k,
      dist u (I.field.freeInput (I.anchors.point a)) < c₀ * σ a ^ p₀ →
      (∀ j, u (I.oldFree j) = I.field.freeInput (I.anchors.point a) (I.oldFree j)) →
      segment ℝ (fun j => I.field.freeInput (I.anchors.point a) (V.retention.free j))
        (fun j => u (V.retention.free j)) ⊆ X.field.core.freeDomain → u ∈ I.field.core.freeDomain)
    (hacc : L * p₀ + 1 ≤ accuracy)
    (near : ∀ᶠ a in atTop, dist (I.anchors.point (I.indexAt E V.earlier a)) (V.atStart (E.anchors.point a)) ≤
      K * V.hitScale ρ a ^ accuracy)
    (retained : ∀ᶠ a in atTop, V.retention.project (I.anchors.point (I.indexAt E V.earlier a)) =
      V.retention.project (V.atStart (E.anchors.point a)))
    (scale : ∀ᶠ a in atTop, κ * V.hitScale ρ a ^ L ≤ σ (I.indexAt E V.earlier a))
    (unit : ∀ᶠ a in atTop, 0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1)
    (tends : Tendsto (V.hitScale ρ) atTop (𝓝 0)) :
    V.StartRoom ρ := by
  refine ⟨1, L * p₀ + 1, one_pos, ?_⟩
  have t₂ : Tendsto (fun a => (1 + K) * V.hitScale ρ a) atTop (𝓝 0) := by
    simpa using tends.const_mul (1 + K)
  have small := t₂.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c₀ * κ ^ p₀))
  have ht := (Endpoint.indexAt_strictMono V.earlier).tendsto_atTop
  filter_upwards [ht.eventually room₀, near, retained, scale, unit, small]
    with a hR hn hr hs hu hsm x dx frozen seg
  set s := V.hitScale ρ a with hsdef
  set a' := I.indexAt E V.earlier a with ha'
  have readFree (j : Fin I.k) : V.atStart (E.anchors.point a) (Fin.natAdd I.n j) =
      E.field.freeInput (E.anchors.point a) (Fin.cast V.sameFree j) :=
    V.earlier.read_free V.sameFree _ j
  have proj (y : Space (I.n + I.k)) (i : Fin X.k) :
      V.retention.project y (Fin.natAdd X.n i) = y (Fin.natAdd I.n (V.retention.free i)) := by
    simp only [Retention.project, Fin.append_right]
  -- the distance to the anchor of the start
  have d₁ : dist (fun j => x (Fin.cast V.sameFree j))
      (fun j => E.field.freeInput (E.anchors.point a) (Fin.cast V.sameFree j)) =
      dist x (E.field.freeInput (E.anchors.point a)) := dist_comp_cast V.sameFree _ _
  have d₂ : dist (fun j => E.field.freeInput (E.anchors.point a) (Fin.cast V.sameFree j))
      (I.field.freeInput (I.anchors.point a')) ≤ K * s ^ accuracy := by
    refine (dist_pi_le_iff (mul_nonneg hK.le (pow_nonneg hu.1.le _))).mpr fun j => ?_
    rw [← readFree, dist_comm]
    exact (dist_le_pi_dist (I.anchors.point a') (V.atStart (E.anchors.point a)) (Fin.natAdd I.n j)).trans hn
  have powAcc : s ^ accuracy ≤ s ^ (L * p₀ + 1) := pow_le_pow_of_le_one hu.1.le hu.2 hacc
  have total : dist (fun j => x (Fin.cast V.sameFree j)) (I.field.freeInput (I.anchors.point a')) <
      c₀ * σ a' ^ p₀ := by
    have split := dist_triangle (fun j => x (Fin.cast V.sameFree j))
      (fun j => E.field.freeInput (E.anchors.point a) (Fin.cast V.sameFree j))
      (I.field.freeInput (I.anchors.point a'))
    rw [d₁] at split
    have hσ : (κ * s ^ L) ^ p₀ ≤ σ a' ^ p₀ := pow_le_pow_left₀ (mul_nonneg hκ.le (pow_nonneg hu.1.le _)) hs p₀
    have spos : 0 ≤ s ^ (L * p₀) := pow_nonneg hu.1.le _
    calc dist (fun j => x (Fin.cast V.sameFree j)) (I.field.freeInput (I.anchors.point a'))
        ≤ dist x (E.field.freeInput (E.anchors.point a)) + K * s ^ accuracy := split.trans (by linarith)
      _ < 1 * s ^ (L * p₀ + 1) + K * s ^ (L * p₀ + 1) := by
          have := mul_le_mul_of_nonneg_left powAcc hK.le
          linarith
      _ = ((1 + K) * s) * s ^ (L * p₀) := by ring
      _ ≤ (c₀ * κ ^ p₀) * s ^ (L * p₀) := mul_le_mul_of_nonneg_right hsm.le spos
      _ = c₀ * (κ * s ^ L) ^ p₀ := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ c₀ * σ a' ^ p₀ := mul_le_mul_of_nonneg_left hσ hc₀.le
  -- the original free inputs
  obtain ⟨hk, oldE⟩ := V.earlier.oldFree
  have frozen' (j) : (fun j => x (Fin.cast V.sameFree j)) (I.oldFree j) =
      I.field.freeInput (I.anchors.point a') (I.oldFree j) := by
    have e₁ : Fin.cast V.sameFree (I.oldFree j) = E.oldFree j := oldE j
    have retain := congrFun hr (Fin.natAdd X.n (X.oldFree j))
    rw [proj, proj, V.retention.oldFree j] at retain
    change x (Fin.cast V.sameFree (I.oldFree j)) = I.anchors.point a' (Fin.natAdd I.n (I.oldFree j))
    rw [e₁, frozen j, retain, readFree, e₁]
  -- the retained segment
  have startEq : (fun j => I.field.freeInput (I.anchors.point a') (V.retention.free j)) =
      fun j => E.field.freeInput (E.anchors.point a) (V.oldFree j) := by
    funext j
    exact (V.anchors_of_retained hr j).symm
  have seg' : segment ℝ (fun j => I.field.freeInput (I.anchors.point a') (V.retention.free j))
      (fun j => (fun j => x (Fin.cast V.sameFree j)) (V.retention.free j)) ⊆ X.field.core.freeDomain := by
    rw [startEq]
    exact seg
  exact hR _ total frozen' seg'

/-- The room of the end of a calculation from the room where its start reads, when
its hits start power close to the anchors of a start with a room. -/
theorem keepsRoom_of_moves (V : Segment X I E) {ρ σ : ℕ → ℝ} {c₀ κ K : ℝ} {p₀ L accuracy : ℕ}
    (reads : V.ReadsRoom) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hK : 0 < K)
    (room₀ : ∀ᶠ a in atTop, ∀ u : Space I.k,
      dist u (I.field.freeInput (I.anchors.point a)) < c₀ * σ a ^ p₀ →
      (∀ j, u (I.oldFree j) = I.field.freeInput (I.anchors.point a) (I.oldFree j)) →
      segment ℝ (fun j => I.field.freeInput (I.anchors.point a) (V.retention.free j))
        (fun j => u (V.retention.free j)) ⊆ X.field.core.freeDomain → u ∈ I.field.core.freeDomain)
    (hacc : L * p₀ + 1 ≤ accuracy)
    (near : ∀ᶠ a in atTop, dist (I.anchors.point (I.indexAt E V.earlier a)) (V.atStart (E.anchors.point a)) ≤
      K * V.hitScale ρ a ^ accuracy)
    (retained : ∀ᶠ a in atTop, V.retention.project (I.anchors.point (I.indexAt E V.earlier a)) =
      V.retention.project (V.atStart (E.anchors.point a)))
    (scale : ∀ᶠ a in atTop, κ * V.hitScale ρ a ^ L ≤ σ (I.indexAt E V.earlier a))
    (unit : ∀ᶠ a in atTop, 0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1)
    (tends : Tendsto (V.hitScale ρ) atTop (𝓝 0)) :
    V.KeepsRoom ρ :=
  V.keepsRoom_of_readsRoom reads
    (V.startRoom_of_moves hc₀ hκ hK room₀ hacc near retained scale unit tends) unit
    (retained.mono fun _ h j => V.anchors_of_retained h j)

end Segment

namespace InductionCases

/-- The samples of a unit are bounded below by a fixed multiple of the power of the
center scale. -/
theorem unit_center_lower_CopiedStartRoom (E : Endpoint source) (i : Fin (E.d+1)) (l : ℕ) (hl : 0 < l)
    (unit : E.UnitAt i) (nz : ¬ (E.slots i).core.tree.array.IsZero) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ a in atTop, κ * centerScale E i nz l a ^ (2*l) ≤ |E.samples i a| := by
  obtain ⟨c, hc, lim⟩ := E.unit_quotient i unit nz
  have pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨‖c‖ / 2, half_pos pos, ?_⟩
  filter_upwards [lim.norm.eventually (lt_mem_nhds (half_lt_self pos))] with a ha
  have positive : 0 < E.field.monomial (E.firstExponent i nz) (E.anchors.point a) := Real.exp_pos _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos positive] at ha
  rw [centerScale_pow E i nz hl]
  exact ((lt_div_iff₀ positive).mp ha).le

end InductionCases

#print axioms Retention.startRoom_of_copy
#print axioms InductionCases.unit_center_lower_CopiedStartRoom
#print axioms Segment.anchors_of_retained
#print axioms Segment.startRoom_of_moves
#print axioms Segment.keepsRoom_of_moves

end Hilbert16.CleanRoom
