import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Transport
/-! # The stores and the room of an active block

Every store of a retested start writes a name of the old chart, so a
retested start has no quiet store. Near its anchors along a clock, a chart
contains every point whose free inputs are those of the anchor and whose
ordinary inputs lie in a small ball; and an earlier chart of a history
contains the power room of a later chart, read about its own anchors, when
the two charts hold the same free inputs at the anchors: free rooms shrink
along a history and ordinary rooms are open.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,598–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A stored formula reads the names before the store: its arity is the new name. -/
theorem ActualStep.store_arity {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i)
    {d N M K : ℕ} {f : PacketFormula d N M K} (hi : i = .absorb f) : d = U.d + 1 := by
  cases h with
  | absorb U f₀ adm ok pos can =>
    cases hi
    rfl
  | move U M _ _ => exact False.elim (M.instruction_ne_store f hi)
  | solve => cases hi
  | adjust => cases hi
  | narrow => cases hi
  | select => cases hi

/-- Every name stored along a history is a name of its end. -/
theorem Endpoint.store_arity_le (J : Endpoint source) {c : Position source (J.n+J.k)} (hc : c ∈ J.path)
    {d N M K : ℕ} {f : PacketFormula d N M K} (hf : c.instruction = .absorb f) : d ≤ J.d := by
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem hc
  have read : J.instructions[j]? = some c.instruction := by
    simp [Endpoint.instructions, ← eq]
    exact ⟨_, List.getElem?_eq_getElem hj, rfl⟩
  have act := J.each_actual j _ read
  have arity := act.store_arity hf
  have next := act.names_absorb hf
  have le := (J.atStep_earlier (j+1)).d_le
  omega

/-- The name stored at a position of a history is the next name of the
chart before it. -/
theorem Endpoint.store_arity_at (J : Endpoint source) {c : Position source (J.n+J.k)} (hc : c ∈ J.path)
    {d N M K : ℕ} {f : PacketFormula d N M K} (hf : c.instruction = .absorb f) : d = c.before.d + 1 := by
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem hc
  have read : J.instructions[j]? = some c.instruction := by
    simp [Endpoint.instructions, ← eq]
    exact ⟨_, List.getElem?_eq_getElem hj, rfl⟩
  have act := J.each_actual j _ read
  have arity := act.store_arity hf
  have before : J.atStep j = c.before := by
    simp [Endpoint.atStep, List.getElem?_eq_getElem hj, eq]
  rw [before] at arity
  exact arity

/-- An operation replayed by a store is a store. -/
theorem Retention.step_absorb_of_new {E D : Endpoint source} {p : Retention E D} {i j : Instruction}
    (h : p.step i j) {d N M K : ℕ} {f : PacketFormula d N M K} (hj : j = .absorb f) :
    ∃ (d' N' M' K' : ℕ) (f' : PacketFormula d' N' M' K'), i = .absorb f' := by
  subst hj
  rcases h with ⟨f₀,hi,_⟩ | ⟨_,_,_,_,_,bad,_⟩ | ⟨_,_,_,bad⟩ | ⟨_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,bad,_,_⟩ | ⟨_,bad⟩ | ⟨_,bad⟩
  · exact ⟨_,_,_,_,f₀,hi⟩
  all_goals cases bad

private theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ y ∈ l₂, ∃ x ∈ l₁, R x y
  | _, _, .nil, y, h => by simp at h
  | _, _, .cons r rest, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, by simp, r⟩
    · obtain ⟨x, hx, r'⟩ := forall₂_mem_right rest y h
      exact ⟨x, by simp [hx], r'⟩

/-- A retested start stores only names of the old chart: every store of its
history is the replay of an old store at the name of that store, and the
operations in front are selections. -/
theorem Segment.RetestsStagesPlain.noQuietStores {Z I V : Endpoint source} {B : Segment Z I V}
    (stages : B.RetestsStagesPlain) : B.retention.NoQuietStores := by
  intro y hy quiet
  obtain ⟨_, named⟩ := quiet
  revert named
  cases hi : y.instruction with
  | @absorb d N M K f =>
    intro named
    exfalso
    apply named
    have arity := I.store_arity_at hy hi
    rcases stages with ⟨eq, hid, _⟩ | ⟨skip, front, whole, _, _⟩
    · subst eq
      have hB : B.retention = Retention.identity Z := eq_of_heq hid
      have le := Z.store_arity_le hy hi
      refine ⟨⟨d, by omega⟩, ?_⟩
      rw [hB]
      rfl
    · rw [← List.take_append_drop skip I.path] at hy
      rcases List.mem_append.mp hy with early | late
      · rw [front y early] at hi
        cases hi
      · obtain ⟨x, _, step⟩ := forall₂_mem_right whole y late
        obtain ⟨_, _, _, _, stp, _, stored, _⟩ := step
        obtain ⟨_, _, _, _, f', hx⟩ := Retention.step_absorb_of_new stp hi
        rw [hx] at stored
        obtain ⟨j, _, hj⟩ := stored
        exact ⟨j, hj.trans arity.symm⟩
  | affine => intro _; rfl
  | passive => intro _; rfl
  | restrict => intro _; rfl
  | solve => intro _; rfl
  | narrow => intro _; rfl
  | select => intro _; rfl
  | adjust => intro _; rfl

/-- Near its anchors along a clock, a chart contains every point which holds
all free inputs of the anchor and whose ordinary inputs are within a radius
of at most a fixed size. -/
theorem Endpoint.room_frozen_all (X : Endpoint source) {k₀ : ℕ} (fr : Fin k₀ → Fin X.k)
    (onto : Function.Surjective fr) {clock : ℕ → ℕ} (hc : StrictMono clock) {ρ : ℕ → ℝ}
    (pos : ∀ a, 0 ≤ ρ a) (small : ∀ a, ρ a ≤ 1) :
    RoomIn (X.anchors.point ∘ clock) ρ 1 (frozenSlice fr (X.anchors.point ∘ clock))
      X.field.core.realDomain := by
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp
    (X.field.core.ordinaryDomain_open.mem_nhds X.field.core.ordinary_contains)
  refine ⟨r/2, half_pos hr, ?_⟩
  filter_upwards [hc.tendsto_atTop.eventually
    (X.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hr)))] with a near x hx
  obtain ⟨dx, frozen⟩ := hx
  have dx' : dist x (X.anchors.point (clock a)) < r/2 * ρ a ^ 1 := mem_ball.mp dx
  have bound : r/2 * ρ a ^ 1 ≤ r/2 := by
    rw [pow_one]
    exact mul_le_of_le_one_right (half_pos hr).le (small a)
  apply (X.field.core.real_domain_product _).mpr
  constructor
  · apply ball
    apply mem_ball.mpr
    have d : dist (fun j => x (Fin.castAdd X.k j)) (fun j => X.anchors.point (clock a) (Fin.castAdd X.k j)) ≤
        dist x (X.anchors.point (clock a)) :=
      (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.castAdd _ j)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (d.trans_lt (dx'.trans_le bound)) (mem_ball.mp near)).trans_eq (add_halves r))
  · have eq : (fun j => x (Fin.natAdd X.n j)) = fun j => X.anchors.point (clock a) (Fin.natAdd X.n j) := by
      funext j
      obtain ⟨i, rfl⟩ := onto j
      exact frozen i
    rw [eq]
    exact ((X.field.core.real_domain_product _).mp (X.anchors.admissible (clock a))).2

set_option backward.isDefEq.respectTransparency false in
/-- An earlier chart of a history contains the power room of a later chart,
read about its own anchors, when the two charts hold the same free inputs at
the anchors along the clock: free rooms shrink along a history, and the
ordinary room is open about the ordinary limit. -/
theorem Endpoint.Earlier.room_of_later_along {W I : Endpoint source} (h : W.Earlier I) (hk : W.k = I.k)
    {clock : ℕ → ℕ}
    (freeAnchors : ∀ᶠ a in atTop, ∀ j : Fin W.k,
      W.field.freeInput (W.anchors.point (W.indexAt I h (clock a))) j =
        I.field.freeInput (I.anchors.point (clock a)) (Fin.cast hk j))
    {k₀ k₁ : ℕ} (frW : Fin k₀ → Fin W.k) (frI : Fin k₁ → Fin I.k)
    (same : ∀ j' : Fin k₁, ∃ j : Fin k₀, (frW j).val = (frI j').val)
    (hc : StrictMono clock) {ρ ρ' : ℕ → ℝ} (pos : ∀ a, 0 < ρ a) (small : ∀ a, ρ a ≤ 1)
    (le : ∀ᶠ a in atTop, ρ a ≤ ρ' a) {pw : ℕ}
    (room : RoomIn (I.anchors.point ∘ clock) ρ' pw (frozenSlice frI (I.anchors.point ∘ clock))
      I.field.core.realDomain) :
    RoomIn (W.anchors.point ∘ (W.indexAt I h ∘ clock)) ρ pw
      (frozenSlice frW (W.anchors.point ∘ (W.indexAt I h ∘ clock))) W.field.core.realDomain := by
  obtain ⟨c, hc0, ev⟩ := room
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp
    (W.field.core.ordinaryDomain_open.mem_nhds W.field.core.ordinary_contains)
  refine ⟨min c (r/2), lt_min hc0 (half_pos hr), ?_⟩
  have tend : Tendsto (W.indexAt I h ∘ clock) atTop atTop :=
    ((Endpoint.indexAt_strictMono h).comp hc).tendsto_atTop
  filter_upwards [ev, le, freeAnchors,
    tend.eventually (W.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hr)))]
    with a inside hle hfree near x hx
  obtain ⟨dx, frozen⟩ := hx
  have dx' : dist x (W.anchors.point (W.indexAt I h (clock a))) < min c (r/2) * ρ a ^ pw := mem_ball.mp dx
  have powle : ρ a ^ pw ≤ 1 := pow_le_one₀ (pos a).le (small a)
  have anchorFree (j : Fin I.k) : I.anchors.point (clock a) (Fin.natAdd I.n j) =
      W.anchors.point (W.indexAt I h (clock a)) (Fin.natAdd W.n (Fin.cast hk.symm j)) := by
    have e := hfree (Fin.cast hk.symm j)
    change W.anchors.point (W.indexAt I h (clock a)) (Fin.natAdd W.n (Fin.cast hk.symm j)) =
      I.anchors.point (clock a) (Fin.natAdd I.n (Fin.cast hk (Fin.cast hk.symm j))) at e
    rw [Fin.cast_cast, Fin.cast_eq_self] at e
    exact e.symm
  apply (W.field.core.real_domain_product _).mpr
  constructor
  · apply ball
    apply mem_ball.mpr
    have d : dist (fun j => x (Fin.castAdd W.k j))
        (fun j => W.anchors.point (W.indexAt I h (clock a)) (Fin.castAdd W.k j)) ≤
        dist x (W.anchors.point (W.indexAt I h (clock a))) :=
      (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.castAdd _ j)
    have bound : min c (r/2) * ρ a ^ pw ≤ r/2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (pos a).le _)).trans
        (mul_le_of_le_one_right (half_pos hr).le powle)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (d.trans_lt (dx'.trans_le bound)) (mem_ball.mp near)).trans_eq (add_halves r))
  · let v : Space I.k := fun j => x (Fin.natAdd W.n (Fin.cast hk.symm j))
    let y : Space (I.n + I.k) := Fin.append (fun i => I.anchors.point (clock a) (Fin.castAdd I.k i)) v
    have yFree (j : Fin I.k) : y (Fin.natAdd I.n j) = v j := Fin.append_right _ _ _
    have yOrd (i : Fin I.n) : y (Fin.castAdd I.k i) = I.anchors.point (clock a) (Fin.castAdd I.k i) :=
      Fin.append_left _ _ _
    have R : 0 < c * ρ' a ^ pw := mul_pos hc0 (pow_pos ((pos a).trans_le hle) _)
    have yI : y ∈ I.field.core.realDomain := by
      apply inside
      refine ⟨?_, ?_⟩
      · apply mem_ball.mpr
        apply (dist_pi_lt_iff R).mpr
        intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · change dist (y (Fin.castAdd I.k i)) (I.anchors.point (clock a) (Fin.castAdd I.k i)) < _
          rw [yOrd, dist_self]
          exact R
        · change dist (y (Fin.natAdd I.n j)) (I.anchors.point (clock a) (Fin.natAdd I.n j)) < _
          rw [yFree, anchorFree]
          calc dist (v j) (W.anchors.point (W.indexAt I h (clock a)) (Fin.natAdd W.n (Fin.cast hk.symm j)))
              ≤ dist x (W.anchors.point (W.indexAt I h (clock a))) :=
                dist_le_pi_dist x (W.anchors.point (W.indexAt I h (clock a))) (Fin.natAdd W.n (Fin.cast hk.symm j))
            _ < min c (r/2) * ρ a ^ pw := dx'
            _ ≤ c * ρ' a ^ pw := mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ (pos a).le hle pw)
                (pow_nonneg (pos a).le _) hc0.le
      · intro j'
        obtain ⟨j, hj⟩ := same j'
        have castEq : Fin.cast hk.symm (frI j') = frW j := Fin.ext hj.symm
        change y (Fin.natAdd I.n (frI j')) = I.anchors.point (clock a) (Fin.natAdd I.n (frI j'))
        rw [yFree, anchorFree]
        change x (Fin.natAdd W.n (Fin.cast hk.symm (frI j'))) =
          W.anchors.point (W.indexAt I h (clock a)) (Fin.natAdd W.n (Fin.cast hk.symm (frI j')))
        rw [castEq]
        exact frozen j
    have freeI := ((I.field.core.real_domain_product _).mp yI).2
    have hv : (fun j => y (Fin.natAdd I.n j)) = v := funext yFree
    rw [hv] at freeI
    have sub := h.free_subset_cast hk freeI
    have back : (fun j : Fin W.k => v (Fin.cast hk j)) = fun j => x (Fin.natAdd W.n j) := by
      funext j
      change x (Fin.natAdd W.n (Fin.cast hk.symm (Fin.cast hk j))) = x (Fin.natAdd W.n j)
      rw [Fin.cast_cast, Fin.cast_eq_self]
    rw [back] at sub
    exact sub

/-- An earlier chart of a history contains the power room of a later chart,
read about its own anchors, when the two charts hold the same free inputs at
the anchors. -/
theorem Endpoint.Earlier.room_of_later {W I : Endpoint source} (h : W.Earlier I) (hk : W.k = I.k)
    (freeAnchors : ∀ᶠ a in atTop, ∀ j : Fin W.k,
      W.field.freeInput (W.anchors.point (W.indexAt I h a)) j =
        I.field.freeInput (I.anchors.point a) (Fin.cast hk j))
    {k₀ k₁ : ℕ} (frW : Fin k₀ → Fin W.k) (frI : Fin k₁ → Fin I.k)
    (same : ∀ j' : Fin k₁, ∃ j : Fin k₀, (frW j).val = (frI j').val)
    {clock : ℕ → ℕ} (hc : StrictMono clock) {ρ ρ' : ℕ → ℝ} (pos : ∀ a, 0 < ρ a) (small : ∀ a, ρ a ≤ 1)
    (le : ∀ᶠ a in atTop, ρ a ≤ ρ' a) {pw : ℕ}
    (room : RoomIn (I.anchors.point ∘ clock) ρ' pw (frozenSlice frI (I.anchors.point ∘ clock))
      I.field.core.realDomain) :
    RoomIn (W.anchors.point ∘ (W.indexAt I h ∘ clock)) ρ pw
      (frozenSlice frW (W.anchors.point ∘ (W.indexAt I h ∘ clock))) W.field.core.realDomain :=
  h.room_of_later_along hk (hc.tendsto_atTop.eventually freeAnchors) frW frI same hc pos small le room

/-- Two embeddings of free inputs related by an equality of types take the
same values. -/
theorem free_val_of_heq {a a' c c' : ℕ} (ha : a = a') (hc : c = c') {f : Fin a ↪o Fin c}
    {g : Fin a' ↪o Fin c'} (h : HEq f g) (j : Fin a) : (g (Fin.cast ha j)).val = (f j).val := by
  subst ha hc
  rw [← eq_of_heq h]
  rfl

#print axioms ActualStep.store_arity
#print axioms Endpoint.store_arity_le
#print axioms Endpoint.store_arity_at
#print axioms Retention.step_absorb_of_new
#print axioms Segment.RetestsStagesPlain.noQuietStores
#print axioms Endpoint.room_frozen_all
#print axioms Endpoint.Earlier.room_of_later_along
#print axioms Endpoint.Earlier.room_of_later
#print axioms free_val_of_heq

end Hilbert16.CleanRoom
