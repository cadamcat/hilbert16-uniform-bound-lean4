import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
/-! A successor has the side of its served request.
Source: 03-separation.tex:43–54,91–112,142–147,191–205; 04-calculus.tex:34–77. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.Calculation Hilbert16.CleanRoom.RateFamilyPreparation
open Hilbert16.FlagContours Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
open Hilbert16.InversePackets.DatumEstimates
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open scoped Topology BigOperators
open private geometry_value from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C Out : PacketCore Tag F n b}
  {R W : PacketRequest m n k b}

variable {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)}

theorem contextTests_insideOlderBands_withWeight {ι : Type}
    (old : ControlledPacketTests F b R ι) (A : ControlledPacketTests F b W ι)
    (angular : A.InAngularRooms) (flags : ∀ i, PacketFlagEvaluation C (A.test i))
    (starts : ∀ i, (old.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart)
    (enter : ∀ i sign (j : Fin m) u, 0 < j.val → (A.test i).geometry.commonStart < u →
      ((old.test i).geometry.room sign j).lower u ≤ ((A.test i).geometry.room sign j).lower u)
    (clear : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).side u + ((A.test i).geometry.room sign j).sideWidth u <
        ((old.test i).geometry.room sign j).upper u) :
    ∃ B : ControlledPacketTests F b W ι, ∃ E : ∀ i, PacketFlagEvaluation C (B.test i),
      B.InAngularRooms ∧ RoomComparisonReadback A B ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((old.test i).geometry.room sign j).domain) ∧
      (∀ i, SamePacketPath (A.test i) (B.test i) ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor ∧
        (B.test i).geometry.commonStart = (A.test i).geometry.commonStart ∧
        (E i).lift = (flags i).lift ∧ (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good) ∧
      (∀ N, OrdinaryTaylorControl A N → Nonempty (OrdinaryTaylorControl B N)) ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).collarWidth = ((A.test i).geometry.room sign j).collarWidth) ∧
      ∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower ∧ (B.test i).path = (A.test i).path ∧
        (B.test i).ordinary = (A.test i).ordinary ∧ (B.test i).geometry.sideWeight = (A.test i).geometry.sideWeight := by
  choose G start det side power epsilon constant error order logPower buffer rooms using fun i =>
    (A.test i).geometry.exists_rooms_inside_older (old.test i).geometry (starts i) (enter i) (clear i)
  obtain ⟨B, tests, threshold, _, taylor⟩ := Hilbert16.CleanRoom.ControlledPacketTests.onSubgeometry A G
    (fun i => (start i).ge) (fun i sign j => (rooms i sign j).1) det side epsilon order error logPower A.commonBound
    (fun i => (constant i).trans_le ((A.geometry_bound i).trans (le_max_left _ _)))
    A.bufferBound (fun i => (buffer i).trans_le (A.buffer_bound i))
  have read (i : ι) {U : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → U) :
      f (B.test i).geometry = f (G i) := geometry_value (tests i).1 (tests i).2.2.1 f
  have same (i : ι) : SamePacketPath (A.test i) (B.test i) := by
    unfold SamePacketPath
    rw [(tests i).1, (tests i).2.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have domains (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain :=
    (read i (fun g => (g.room sign j).domain)).symm ▸ (rooms i sign j).1
  let E (i : ι) : PacketFlagEvaluation C (B.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (flags i)
      (funext (PacketTest.SameInputs.input_eq (same i))) (domains i)
      (fun sign j l z => by rw [read i (fun g => (g.determination sign j).background z l), det i])
      (fun sign j l z => by rw [read i (fun g => (g.determination sign j).logarithm l z), det i])
  have readback : RoomComparisonReadback A B := ⟨threshold, domains, fun i sign j z _ => by
    rw [read i (fun g => (g.determination sign j).logarithm j z), det i],
    fun i => ((read i (fun g => g.sidePower)).trans (power i)).le⟩
  have older (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((old.test i).geometry.room sign j).domain :=
    (read i (fun g => (g.room sign j).domain)).symm ▸ (rooms i sign j).2.1
  have sameStart (i : ι) : (B.test i).geometry.commonStart = (A.test i).geometry.commonStart :=
    (read i (fun g => g.commonStart)).trans (start i)
  have anchor (i : ι) : (B.test i).workingAnchor = (A.test i).workingAnchor := by
    rw [(tests i).2.2.2, start i, (A.test i).geometry_backstep]
    ring
  refine ⟨B, E, ?_, readback, older, fun i => ⟨same i, anchor i, sameStart i, rfl,
    (read i (fun g => g.epsilon)).trans (epsilon i),
    fun sign j => (read i (fun g => (g.room sign j).good)).trans (rooms i sign j).2.2.1⟩, taylor,
    fun i sign j => (read i (fun g => (g.room sign j).collarWidth)).trans (rooms i sign j).2.2.2.2.2.1,
    fun i => ⟨(read i (fun g => g.sidePower)).trans (power i), (tests i).1, (tests i).2.1, (read i (fun g => g.sideWeight)).trans (side i)⟩⟩
  obtain ⟨p, weight, h⟩ := angular
  refine ⟨p, weight, fun i => ?_⟩
  have original := h i
  refine ⟨fun j => (read i (fun g => g.epsilon j)).trans ((congrFun (epsilon i) j).trans (original.1 j)),
    (read i (fun g => g.sideWeight)).trans ((side i).trans original.2.1), ?_, ?_, ?_⟩
  · intro sign j u after
    rw [(B.test i).geometry.common_start sign j, sameStart i, ← (A.test i).geometry.common_start sign j] at after
    obtain ⟨upper, width⟩ := original.2.2.1 sign j u after
    rw [read i (fun g => (g.room sign j).side u), read i (fun g => (g.room sign j).sideWidth u),
      read i (fun g => (g.room sign j).upper u), read i (fun g => g.constant), read i (fun g => g.bufferPower),
      (rooms i sign j).2.2.2.1, (rooms i sign j).2.2.2.2.1, constant i, buffer i, (tests i).1]
    exact ⟨((rooms i sign j).2.2.2.2.2.2.2 u).trans upper, width⟩
  · rw [read i (fun g => g.sidePower), read i (fun g => g.bufferPower), power i, buffer i]
    exact original.2.2.2.1
  · intro sign j root u after
    rw [(B.test i).geometry.common_start sign j, sameStart i, ← (A.test i).geometry.common_start sign j] at after
    rw [read i (fun g => (g.room sign j).lower u), (tests i).1]
    exact (original.2.2.2.2 sign j root u after).trans ((rooms i sign j).2.2.2.2.2.2.1 u)

set_option maxHeartbeats 3000000 in
theorem LaterTests.exists_cut_inside_on_tail_withWeight {joins : Finset (Fin m)} {delay : ℝ} {old : ControlledPacketTests F b R ℕ}
    {mark : ∀ i, PacketFlagEvaluation Out (old.test i)} {A : ControlledPacketTests F b W ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (same : SameFrame C Out)
    (L : LaterTests joins old mark A seed delay) (angular : A.InAngularRooms) (forward : old.UniformClockFreeThresholds)
    (far : Tendsto (fun i => (old.test i).workingAnchor) atTop atTop)
    (sideMargin : ∀ i, (old.test i).geometry.sideWeight + 1 ≤ (A.test i).geometry.sideWeight)
    (power : ∀ i, (A.test i).geometry.sidePower ≤ (old.test i).geometry.sidePower)
    (width : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      2 * ((A.test i).geometry.room sign j).sideWidth u ≤ ((old.test i).geometry.room sign j).sideWidth u)
    (collar : ∀ i sign j, j ∈ joins → ∀ u, (A.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).collarWidth u ≤ ((old.test i).geometry.room sign j).collarWidth u)
    (smaller : ∀ i j, j ∉ joins → 2 * (A.test i).geometry.epsilon j ≤ (old.test i).geometry.epsilon j) :
    ∃ (N : ℕ) (B : ControlledPacketTests F b W ℕ) (seed' : ∀ i, PacketFlagEvaluation C (B.test i)),
      LaterTests joins (old.reindex fun q => q + N) (fun i => mark (i + N)) B seed' (delay + 0) ∧ B.InAngularRooms ∧
      RoomComparisonReadback (A.reindex fun q => q + N) B ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((old.test (i + N)).geometry.room sign j).domain) ∧
      (∀ i, SamePacketPath (A.test (i + N)) (B.test i) ∧ (A.test (i + N)).workingAnchor ≤ (B.test i).workingAnchor ∧
        (seed' i).lift = (seed (i + N)).lift ∧ (B.test i).geometry.epsilon = (A.test (i + N)).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test (i + N)).geometry.room sign j).good) ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).collarWidth = ((A.test (i + N)).geometry.room sign j).collarWidth) ∧
      ∀ i, (B.test i).geometry.sidePower = (A.test (i + N)).geometry.sidePower ∧
        (B.test i).path = (A.test (i + N)).path ∧ (B.test i).ordinary = (A.test (i + N)).ordinary ∧
        (B.test i).geometry.sideWeight = (A.test (i + N)).geometry.sideWeight := by
  obtain ⟨H, numerical, comparisons⟩ := earlierSideComparison_threshold old
  have clockFree : H.ClockFree := fun e used => (numerical e used).clockFree
  have names (e : RateExpression m × ℝ) (used : e ∈ H.comparisons) := (numerical e used).mem_threshold old
  obtain ⟨NH, ready⟩ := forward H clockFree names (R.backstep + 1) le_rfl
  obtain ⟨uOld, smallOld⟩ := eventually_atTop.mp
    (old.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  obtain ⟨uNew, smallNew⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨Nf, hNf⟩ := eventually_atTop.mp (far.eventually (eventually_ge_atTop (max uOld uNew + R.backstep)))
  let N := max NH Nf
  let d : ℝ := 0
  have dPositive : 0 ≤ d := le_rfl
  obtain ⟨B, flags, LB, rooms, readB, cuts⟩ :=
    (L.reindexTail N).cut (inAngularRooms_reindex angular fun q => q + N) d dPositive
  have bounds (i : ℕ) (sign : Bool) (u : ℝ) (past : (B.test i).geometry.commonStart < u) :
      let T := old.test (i + N)
      let U := B.test i
      ∀ j : Fin m,
        (0 < j.val → (T.geometry.room sign j).lower u ≤ (U.geometry.room sign j).lower u) ∧
        (U.geometry.room sign j).lower u < (T.geometry.room sign j).side u ∧
        atHeight sign u ((U.geometry.room sign j).good u) ∈ (T.geometry.room sign j).domain ∧
        (U.geometry.room sign j).side u + (U.geometry.room sign j).sideWidth u < (T.geometry.room sign j).upper u := by
    dsimp only
    let T := old.test (i + N)
    let U := B.test i
    have cutI := (cuts i).2.2
    have oldPast : T.geometry.commonStart < u := (LB.starts i).trans_lt past
    have alignedPast : (A.test (i + N)).geometry.commonStart < u :=
      ((le_add_of_nonneg_right dPositive).trans_eq cutI.start.symm).trans_lt past
    have after : T.geometry.commonStart + d ≤ u := by
      have h : T.geometry.commonStart + d ≤ (A.test (i + N)).geometry.commonStart + d := by
        linarith only [L.starts (i + N)]
      exact (h.trans_eq cutI.start.symm).trans past.le
    have cutT := T.geometry_backstep
    have numericalReady : H.Ready T.path u := by
      apply ready (i + N) ((le_max_left _ _).trans (Nat.le_add_left _ _)) u
      change T.workingAnchor - (R.backstep + 1) ≤ u
      dsimp only [d] at after
      linarith
    have afterFloor : max uOld uNew ≤ u := by
      have anchor := hNf (i + N) ((le_max_right _ _).trans (Nat.le_add_left _ _))
      change max uOld uNew + R.backstep ≤ T.workingAnchor at anchor
      dsimp only [d] at after
      linarith
    have oldErr : T.geometry.error.value u ≤ 1 / 100 :=
      (old.geometry_error_bound (i + N) u (T.geometry_backstep ▸ oldPast.le)).trans
        (smallOld u ((le_max_left _ _).trans afterFloor)).le
    have newErr : U.geometry.error.value u ≤ 1 := by
      rw [cutI.error]
      exact (A.geometry_error_bound (i + N) u ((A.test (i + N)).geometry_backstep ▸ alignedPast.le)).trans
        (smallNew u ((le_max_right _ _).trans afterFloor)).le
    have p : U.geometry.sidePower ≤ T.geometry.sidePower := cutI.sidePower.trans_le (power (i + N))
    have margin : T.geometry.sideWeight + 1 ≤ U.geometry.sideWeight :=
      (sideMargin (i + N)).trans_eq cutI.sideWeight.symm
    have sideWidths j : 2 * (U.geometry.room sign j).sideWidth u ≤ (T.geometry.room sign j).sideWidth u := by
      rw [congrFun (cutI.rooms sign j).2.2.2.2.2 u]
      exact width (i + N) sign j u alignedPast
    have collarWidths (j : Fin m) (held : j ∈ joins) :
        (U.geometry.room sign j).collarWidth u ≤ (T.geometry.room sign j).collarWidth u := by
      rw [congrFun (cutI.rooms sign j).2.2.2.2.1 u]
      exact collar (i + N) sign j held u alignedPast
    have smallerAngles (j : Fin m) (unheld : j ∉ joins) : 2 * U.geometry.epsilon j ≤ T.geometry.epsilon j := by
      rw [cutI.epsilon]
      exact smaller (i + N) j unheld
    obtain ⟨log, cosine, scales, paid⟩ := comparisons (i + N) sign u oldPast numericalReady
    exact earlierBand_boundaries_from_sideComparisons T.geometry U.geometry sign u oldPast past
      (fun j positive covered => LB.entering same i sign j u positive past collarWidths smallerAngles
        covered (oldErr.trans (by norm_num)))
      (LB.sides same i sign u past margin p oldErr (by
        have oldAt : ((old.reindex fun q => q + N).test i).geometry.error.value u ≤ 1 / 100 := oldErr
        linarith only [oldAt, newErr]) log cosine scales sideWidths paid)
  obtain ⟨E, final, angularE, readE, inside, kept, _, collarWidth, powers⟩ :=
    contextTests_insideOlderBands_withWeight (old.reindex fun q => q + N) B rooms flags LB.starts
    (fun i sign j u positive past => (bounds i sign u past j).1 positive)
    (fun i sign j u past => (bounds i sign u past j).2.2.2)
  refine ⟨N, E, final, ⟨fun i => concatenatePath (LB.path i) (kept i).1,
    fun i => (LB.starts i).trans_eq (kept i).2.2.1.symm, fun i => (kept i).2.1.trans_le (LB.anchors i),
    fun i => (kept i).2.2.2.1.trans (LB.lifts i),
    fun i j held => (congrFun (kept i).2.2.2.2.1 j).trans (LB.angles i j held),
    fun i sign j held u past => (congrFun ((kept i).2.2.2.2.2 sign j) u).trans
      (LB.contours i sign j held u ((kept i).2.2.1 ▸ past))⟩, angularE, readB.trans readE, inside, fun i => ?_,
    fun i sign j => (collarWidth i sign j).trans ((cuts i).2.2.rooms sign j).2.2.2.2.1,
    fun i => ⟨(powers i).1.trans (cuts i).2.2.sidePower, (powers i).2.1.trans (cuts i).2.2.path,
      (powers i).2.2.1.trans (cuts i).2.2.ordinary, (powers i).2.2.2.trans (cuts i).2.2.sideWeight⟩⟩
  have cutI := (cuts i).2.2
  exact ⟨concatenatePath (cuts i).1 (kept i).1,
    ((le_add_of_nonneg_right dPositive).trans_eq cutI.anchor.symm).trans_eq (kept i).2.1.symm,
    (kept i).2.2.2.1.trans (cuts i).2.1, (kept i).2.2.2.2.1.trans cutI.epsilon,
    fun sign j => ((kept i).2.2.2.2.2 sign j).trans (cutI.rooms sign j).2.1⟩

end Hilbert16.CleanRoom.JointGrowth
