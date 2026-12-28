import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RestrictionTube
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The slices of the free room about the anchors, from cuts which keep them

When every explicit cut of a history keeps the slices about its anchors, every
stage holds the slices of one fixed radius about the free inputs of its anchors
in its free room, with its original free inputs those of the anchor. The first
chart holds the unit slices; a store restricts the free room only cofinally,
which keeps every box of a fixed radius about the anchors; a move keeps the free
room and the free inputs of the anchors; a solve keeps every box of a fixed
radius about the anchors; a correction moves the free inputs of the anchors by
offsets which tend to zero and keeps the original ones; and a cut which keeps
the slices of the room before it keeps a smaller slice. So the chart has the
power room about its anchors with only its original free inputs fixed.
Source: `05-elimination.tex:110–115,387–400,624–626`, `04-calculus.tex:223–241,1121–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

private theorem Origin.unitSliceFree {U : Type} {M K N : ℕ} {G : FlagSignature M K}
    {c : Space N} {X : RealPacketField U G N c} {B : PacketRegimeWitness X.core}
    (O : Origin source X B) :
    ∀ᶠ a in atTop, ∀ x : Space K, dist x (X.freeInput (B.point a)) < 1 →
      (∀ j, x (O.oldFree j) = X.freeInput (B.point a) (O.oldFree j)) → x ∈ X.core.freeDomain := by
  cases O with
  | initial positive _ =>
    refine Eventually.of_forall fun a x _ same => ?_
    have eq : x = (prepareUniform P source.1.uniform).freeInput (A.point a) := funext same
    rw [eq]
    exact ((P.core.real_domain_product _).mp (A.admissible a)).2
  | expanded positive S free allowed ok =>
    let test := Refinement.tested source S free ok
    let shift : ℕ → ℕ := fun a => a + test.2.2.2.2.2.2.2.choose
    have hs : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
    have points := test.2.2.2.2.2.2.2.choose_spec.choose_spec.1
    have room := Refinement.tested_slice source S free ok
    filter_upwards [hs.tendsto_atTop.eventually room] with a ha x near same
    have eq : (Refinement.field source S free ok).freeInput
        ((Refinement.anchors source S free ok).point a) =
        fun j => S.flag.sequence.scale (shift a) (S.signature.freeNode j) := by
      change packetFreeInput (test.2.2.2.2.2.2.2.choose_spec.choose.point a) = _
      rw [points a]
      funext j
      simp [Refinement.point, packetFreeInput, shift]
    rw [eq] at near same
    exact ha x near same

private theorem abs_sub_le_of_dist {k : ℕ} {v w : Space k} {R : ℝ} (h : dist v w < R) (i : Fin k) :
    |v i - w i| ≤ R := by
  have d := dist_le_pi_dist v w i
  rw [Real.dist_eq] at d
  exact d.trans h.le

set_option maxHeartbeats 1000000 in
/-- When every explicit cut keeps the slices about its anchors, every stage of
a finite history holds the slices of one fixed radius about the free inputs of
its anchors in its free room. -/
theorem StageChain.slices_of_cuts {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) (cuts : H.cutsKeepSlices) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ a in atTop,
      sliceBox free ((Y 0).freeInput (B.point a)) R ⊆ (Y 0).core.freeDomain := by
  induction H with
  | start O eq =>
    rw [eq]
    exact ⟨1, one_pos, O.unitSliceFree.mono fun a ha v hv => ha v hv.1 hv.2⟩
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    obtain ⟨R, hR, ev⟩ := ih cuts
    refine ⟨R, hR, ?_⟩
    have keep := restriction_keeps_tube (Stage.store_restriction Y B f ok r can) B R
    have shift : Tendsto (fun a => a + (Stage.store_tail Y B f ok r can).choose) atTop atTop :=
      tendsto_add_atTop_nat _
    filter_upwards [shift.eventually ev, shift.eventually keep] with a h₁ h₂ v hv
    exact h₂ v (h₁ hv) (abs_sub_le_of_dist hv.1)
  | @move _ _ l _ _ _ Y B H M ok points ih =>
    obtain ⟨R, hR, ev⟩ := ih cuts
    refine ⟨R, hR, ev.mono fun a ha v hv => ?_⟩
    have e : (M.slots Y ok 0).freeInput (points.choose.point a) = (Y 0).freeInput (B.point a) := by
      funext i
      change points.choose.point a (Fin.natAdd l i) = B.point a (Fin.natAdd _ i)
      rw [points.choose_spec, M.free_sample]
    refine M.freeDomain_subset ok (ha ⟨?_, ?_⟩)
    · rw [← e]
      exact hv.1
    · intro i
      rw [hv.2 i, e]
  | @implicit _ n' _ q _ _ Y B H idx r reg ok s strict along ih =>
    obtain ⟨R, hR, ev⟩ := ih cuts
    refine ⟨R, hR, ?_⟩
    have near := ((Stage.solveWithRaws Y B idx r reg).get ok).free_near B R
    filter_upwards [strict.tendsto_atTop.eventually ev, strict.tendsto_atTop.eventually near]
      with a h₁ h₂ v hv
    have e : (((Stage.solveWithRaws Y B idx r reg).get ok).scalar 0).freeInput (along.choose.point a) =
        (Y 0).freeInput (B.point (s a)) := by
      funext i
      change along.choose.point a (Fin.natAdd n' i) = B.point (s a) (Fin.natAdd (n' + q) i)
      rw [along.choose_spec]
      simp only [eraseGraphState, Fin.append_right]
    have hv' : v ∈ sliceBox free ((Y 0).freeInput (B.point (s a))) R := by
      rw [← e]
      exact hv
    exact h₂ v (h₁ hv') (abs_sub_le_of_dist hv'.1)
  | @adjust _ n' _ _ Y B H offset small fixed ok ih =>
    obtain ⟨R, hR, ev⟩ := ih cuts
    refine ⟨R / 2, half_pos hR, ?_⟩
    have off : ∀ᶠ a in atTop, dist (offset a) 0 < R / 2 :=
      (Metric.tendsto_nhds.mp small) (R / 2) (half_pos hR)
    filter_upwards [ev, off] with a h₁ h₂ v hv
    have pt : ok.choose.point a = B.point a + offset a := congrFun ok.choose_spec a
    have hoff : ∀ i, |offset a i| < R / 2 := fun i => by
      have := dist_le_pi_dist (offset a) 0 i
      rw [Real.dist_eq, Pi.zero_apply, sub_zero] at this
      exact this.trans_lt h₂
    have move : dist ((Y 0).freeInput (ok.choose.point a)) ((Y 0).freeInput (B.point a)) < R / 2 := by
      refine (dist_pi_lt_iff (half_pos hR)).mpr fun i => ?_
      change dist (ok.choose.point a (Fin.natAdd n' i)) (B.point a (Fin.natAdd n' i)) < R / 2
      rw [pt, Real.dist_eq]
      change |B.point a (Fin.natAdd n' i) + offset a (Fin.natAdd n' i) - B.point a (Fin.natAdd n' i)| < R / 2
      simpa using hoff (Fin.natAdd n' i)
    apply h₁
    refine ⟨?_, fun i => ?_⟩
    · calc dist v ((Y 0).freeInput (B.point a))
          ≤ dist v ((Y 0).freeInput (ok.choose.point a)) +
            dist ((Y 0).freeInput (ok.choose.point a)) ((Y 0).freeInput (B.point a)) := dist_triangle _ _ _
        _ < R / 2 + R / 2 := add_lt_add hv.1 move
        _ = R := add_halves R
    · rw [hv.2 i]
      change ok.choose.point a (Fin.natAdd n' (free i)) = B.point a (Fin.natAdd n' (free i))
      rw [pt]
      simp only [Pi.add_apply, fixed, add_zero]
  | narrow H U W h points ih =>
    obtain ⟨R, hR, ev⟩ := ih cuts.1
    obtain ⟨R', hR', ev'⟩ := cuts.2
    refine ⟨min R R', lt_min hR hR', ?_⟩
    filter_upwards [ev, ev'] with a h₁ h₂ v hv
    exact h₂ ⟨h₁ (sliceBox_mono (min_le_left _ _) hv), sliceBox_mono (min_le_right _ _) hv⟩
  | subsequence H s strict ih =>
    obtain ⟨R, hR, ev⟩ := ih cuts
    exact ⟨R, hR, strict.tendsto_atTop.eventually ev⟩

/-- A chart whose explicit cuts keep the slices about their anchors holds the
slices of one fixed radius about the free inputs of its anchors in its free
room. -/
theorem Endpoint.slices_of_cuts (E : Endpoint source) (cuts : E.history.chain.cutsKeepSlices) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ a in atTop,
      sliceBox E.oldFree (E.field.freeInput (E.anchors.point a)) R ⊆ E.field.core.freeDomain := by
  rcases E with ⟨Tag, M, K, N, d, G, c, Y, B, ⟨oldFree, H⟩⟩
  exact H.slices_of_cuts cuts

/-- Near its anchors along a clock, a chart whose explicit cuts keep the slices
contains every point which holds the original free inputs of the anchor and
whose inputs are within a radius of at most a fixed size: the power room with
only the original free inputs fixed. -/
theorem Endpoint.room_frozen_root (X : Endpoint source) (cuts : X.history.chain.cutsKeepSlices)
    {clock : ℕ → ℕ} (hc : StrictMono clock) {ρ : ℕ → ℝ}
    (pos : ∀ a, 0 ≤ ρ a) (small : ∀ a, ρ a ≤ 1) :
    RoomIn (X.anchors.point ∘ clock) ρ 1 (frozenSlice X.oldFree (X.anchors.point ∘ clock))
      X.field.core.realDomain := by
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp
    (X.field.core.ordinaryDomain_open.mem_nhds X.field.core.ordinary_contains)
  obtain ⟨R, hR, slices⟩ := X.slices_of_cuts cuts
  refine ⟨min (r/2) R, lt_min (half_pos hr) hR, ?_⟩
  filter_upwards [hc.tendsto_atTop.eventually
    (X.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hr))),
    hc.tendsto_atTop.eventually slices] with a near room x hx
  obtain ⟨dx, frozen⟩ := hx
  have dx' : dist x (X.anchors.point (clock a)) < min (r/2) R * ρ a ^ 1 := mem_ball.mp dx
  have bound : min (r/2) R * ρ a ^ 1 ≤ min (r/2) R := by
    rw [pow_one]
    exact mul_le_of_le_one_right (lt_min (half_pos hr) hR).le (small a)
  have close := dx'.trans_le bound
  apply (X.field.core.real_domain_product _).mpr
  constructor
  · apply ball
    apply mem_ball.mpr
    have d : dist (fun j => x (Fin.castAdd X.k j)) (fun j => X.anchors.point (clock a) (Fin.castAdd X.k j)) ≤
        dist x (X.anchors.point (clock a)) :=
      (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.castAdd _ j)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (d.trans_lt (close.trans_le (min_le_left _ _))) (mem_ball.mp near)).trans_eq
        (add_halves r))
  · apply room
    refine ⟨?_, fun i => ?_⟩
    · have d : dist (fun j => x (Fin.natAdd X.n j)) (X.field.freeInput (X.anchors.point (clock a))) ≤
          dist x (X.anchors.point (clock a)) :=
        (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.natAdd _ j)
      exact d.trans_lt (close.trans_le (min_le_right _ _))
    · exact frozen i

#print axioms StageChain.slices_of_cuts
#print axioms Endpoint.slices_of_cuts
#print axioms Endpoint.room_frozen_root

end Hilbert16.CleanRoom
