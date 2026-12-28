import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.GoodContourPhaseTransfer
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.PreparedWindowGeometry
import Hilbert16.CleanRoom.Calculus.PreparedWindowLaterAtPower
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.TrackedLater
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowInsideTailAtWeight
import Hilbert16.CleanRoom.Calculus.WindowRaySamplesWithSide
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawNativeTaylorOrder
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Separation.GoodPhase
/-! # Advancing bounded strips at the prescribed weight and power

Source: 02-flags.tex:581–634,659–697; 03-separation.tex:91–112,142–147,191–205;
04-calculus.tex:46–77,223–241. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}

/-- The selected contour request fixes its angles and minimum side weight
before asking for the rays of an ordinary strip. -/
def windowSuccessorContourRequest (W : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) (side : ℝ) (eps extra : Fin m → ℝ)
    (eps0 : ∀ j, 0 < eps j) (extra0 : ∀ j, 0 < extra j) : PacketRequest m n k b :=
  { W with
    minimumSideWeight := max W.minimumSideWeight (side + 1)
    minimumSideWeight_positive := lt_max_of_lt_left W.minimumSideWeight_positive
    maximumJoinEpsilon := fun j =>
      if j ∈ joins then eps j else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)
    maximumJoinEpsilon_positive := fun j => by
      split
      · exact eps0 j
      · exact lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (eps0 j))) (extra0 j)
    jetOrder := max W.jetOrder W.taylorOrder
    ordinary := O }

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {A : ControlledPacketTests F b R ℕ}
  {O : StripTests n b ℕ} {box : Set (ComplexSpace n)}

set_option maxHeartbeats 6000000 in
/-- At the selected request, advance the bounded strips on a tail,
keeping the retained joins and the side power, with a phase bound at the good contours. -/
theorem WindowTrackedPath.later_on_tail_atWeight_via_phase (T : WindowTrackedPath V near A O box)
    {O₁ : OrdinaryRoom n b} {history : ℝ} (history0 : 0 ≤ history)
    {joins : Finset (Fin m)} {side weight : ℝ} {eps extra : Fin m → ℝ}
    (epsPositive : ∀ j, 0 < eps j) (extraPositive : ∀ j, 0 < extra j)
    (angles : ∀ i j, (A.test i).geometry.epsilon j = eps j)
    (sideBound : ∀ i, (A.test i).geometry.sideWeight ≤ side)
    (serve : WindowRaySamplesWithSide V near
      (windowSuccessorContourRequest W O₁ joins side eps extra epsPositive extraPositive) history weight A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (E : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog) {p : ℝ} (large : 2 < p)
    (high : p ≤ V.power)
    (powers : ∀ i, p ≤ (A.test i).geometry.sidePower) (shorter : R.backstep < W.backstep)
    (held : ∀ i j, j ∈ joins → (A.test i).geometry.epsilon j ≤ W.maximumJoinEpsilon j)
    (reading : PacketRequest m n k b)
    (phaseAt : ∀ {Q : PacketRequest m n k b} (D : ControlledPacketTests F b Q ℕ),
      D.InAngularRooms → V.carrier.Carries D → (∀ i, PacketFlagEvaluation C (D.test i)) →
      ControlFit W Q → W.taylorOrder ≤ Q.jetOrder → PacketFamilyOrdinaryRange D W.ordinary →
      ∃ (c U : ℝ) (far : RateThreshold m), CommonFar D far ∧ ∀ i sign (j : Fin m) z,
        z ∈ ((D.test i).geometry.room sign j).belowSide →
        (D.test i).workingAnchor - reading.backstep < z.re → U ≤ z.re →
        far.Ready (D.test i).path z.re →
        |fderiv ℝ (fun w => (((D.test i).geometry.determination sign j).logarithm j w).im) z 1| ≤
          Real.exp (c * (D.test i).path.referenceLog j z.re))
    {enter : ℝ}
    (values : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).geometry.commonStart + enter ≤ z.re → O.value i z ∈ W.ordinary.larger) (wait : ℝ) :
    ∃ (N : ℕ) (index : ℕ → ℕ) (B : ControlledPacketTests F b W ℕ)
        (seed : ∀ i, PacketFlagEvaluation C (B.test i)), (∀ q, index q = q + N) ∧
        LaterWindowTrackedOnGoodContours V near (O.reindex index) box joins (A.reindex index) (fun i => E (index i))
          (max 0 (max enter wait) + history + 2 * W.backstep + 4)
          p B seed ∧
        (∀ i, (A.test (index i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart) ∧
        ∀ i, (∀ j, (B.test i).geometry.epsilon j = if j ∈ joins then (A.test (index i)).geometry.epsilon j
            else min (min (W.maximumJoinEpsilon j) ((A.test (index i)).geometry.epsilon j / 2)) (extra j)) ∧
          (B.test i).geometry.sideWeight = weight := by
  let Q := windowSuccessorContourRequest W O₁ joins side eps extra epsPositive extraPositive
  let cap := Q.maximumJoinEpsilon
  have capPositive := Q.maximumJoinEpsilon_positive
  have qb : Q.backstep = W.backstep := rfl
  have fitQ : ControlFit W Q := by
    refine ⟨le_max_left _ _, fun j => ?_, le_max_left _ _, le_rfl, le_rfl⟩
    change cap j ≤ _
    dsimp only [cap, Q, windowSuccessorContourRequest]
    split
    · next here => exact angles 0 j ▸ held 0 j here
    · exact (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨N₃, index₃, B₃, E₃, hindex₃, L₃, T₃, angular₃, rates₃, inside₃, facts₃⟩ :=
    T.exists_inside_on_tail_atWeight history0 serve forward far E lifts angles large.le high
      powers (joins := joins)
      (fun i => (add_le_add_left (sideBound i) 1).trans (le_max_right _ _))
      (fun j here => ite_eq_left here)
      (fun j here => by
        change 2 * cap j ≤ eps j
        rw [show cap j = min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j) from ite_eq_right here]
        have h := (min_le_left (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)).trans
          (min_le_right (W.maximumJoinEpsilon j) (eps j / 2))
        linarith)
      (max 0 (max enter wait))
  have late₃ (q : ℕ) : q ≤ index₃ q := by rw [hindex₃ q]; omega
  have start₃ (i : ℕ) :
      (A.test (index₃ i)).geometry.commonStart + max 0 (max enter wait) ≤ (B₃.test i).geometry.commonStart :=
    (facts₃ i).2.1
  have ordinary₃ (i : ℕ) : (B₃.test i).ordinary.value = (O.reindex index₃).value i := by
    rw [T₃.ordinary i, (O.reindex index₃).test_value]
  have range₃ : PacketFamilyOrdinaryRange B₃ W.ordinary := by
    intro i sign j z here
    rw [ordinary₃ i]
    refine values (index₃ i) sign j z (inside₃ i sign j here) ?_
    have past : (B₃.test i).geometry.commonStart < z.re :=
      ((B₃.test i).geometry.common_start sign j).symm.trans_lt here.1
    have s := start₃ i
    linarith [le_max_left enter wait, le_max_right 0 (max enter wait)]
  have forward₃ := uniformForward_onPath (uniformClockFree_tail forward late₃) rates₃ (fun i => (facts₃ i).1)
    L₃.starts
  have tendsto₃ : Tendsto index₃ atTop atTop := tendsto_atTop_mono (fun q => (late₃ q : id q ≤ index₃ q)) tendsto_id
  have farA₃ : Tendsto (fun i => ((A.reindex index₃).test i).workingAnchor) atTop atTop := far.comp tendsto₃
  have far₃ : Tendsto (fun i => (B₃.test i).workingAnchor) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_atTop_add_const_right _ (-R.backstep) farA₃)
    show ((A.reindex index₃).test i).workingAnchor + -R.backstep ≤ (B₃.test i).workingAnchor
    have h := L₃.starts i
    rw [((A.reindex index₃).test i).geometry_backstep, (B₃.test i).geometry_backstep] at h
    linarith [Q.backstep_positive]
  -- one answered request bounds the phases below the sides
  have carried₃ : V.carrier.Carries B₃ := V.carrier_carries.mpr
    ⟨T₃.rulesTo, fun i => (facts₃ i).2.2.1.trans_le high, T₃.references,
      ordinaryTaylorAt_of_derivativeTaylor B₃ (le_max_right W.jetOrder W.taylorOrder) le_rfl⟩
  obtain ⟨phaseBound, U, farPhase, commonFar, phase⟩ := phaseAt B₃ angular₃ carried₃ E₃ fitQ (le_max_right _ _) range₃
  -- on a tail the far threshold of the phase holds from the cut on
  obtain ⟨Nr, readyPhase⟩ := forward₃ farPhase commonFar.clockFree commonFar.expressions Q.backstep (by linarith)
  let B₃' := B₃.reindex fun q => q + Nr
  have forward₃' : B₃'.UniformClockFreeThresholds := uniformClockFree_tail forward₃ fun q => Nat.le_add_right q Nr
  have far₃' : Tendsto (fun i => (B₃'.test i).workingAnchor) atTop atTop := far₃.comp (tendsto_add_atTop_nat Nr)
  let E₃' : ∀ i, PacketFlagEvaluation C (B₃'.test i) := fun i => E₃ (i + Nr)
  -- Choose narrower collars while retaining the side power and good contours.
  obtain ⟨⟨side₃, _⟩, _, rooms₃⟩ := id angular₃
  let c := max (2 * A.commonBound) (max (2 * B₃.commonBound) (max 512 (96 * Real.exp 1)))
  obtain ⟨N₄, _, B₄, E₄, _, angular₄, parameters, read₄, widths, facts₄, _, _⟩ :=
    loweredSideRooms_on_tail B₃' forward₃' far₃' E₃' capPositive (fun i j => congrFun (facts₃ (i + Nr)).2.2.2.1 j)
      (w := side₃) (c := c) (K := p) (κ := 0)
      (fun i => (rooms₃ (i + Nr)).2.1.le) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) large.le le_rfl
      (fun i => by rw [add_zero]; exact (facts₃ (i + Nr)).2.2.1.ge) 0
  have start₄ (i : ℕ) : (B₃.test (i + N₄ + Nr)).geometry.commonStart ≤ (B₄.test i).geometry.commonStart := by
    have e : (B₄.test i).geometry.commonStart = (B₃.test (i + N₄ + Nr)).geometry.commonStart + 1 :=
      (facts₄ i).2.2.2.1
    rw [e]
    linarith
  let A₄ := ((A.reindex index₃).reindex fun q => q + Nr).reindex fun q => q + N₄
  let E₄' : ∀ i, PacketFlagEvaluation C (A₄.test i) := fun i => E (index₃ (i + N₄ + Nr))
  have L₃' : LaterTests joins A₄ E₄' (B₃'.reindex fun q => q + N₄) (fun i => E₃ (i + N₄ + Nr))
      (max (max 0 (max enter wait)) 0 + history + Q.backstep + 3) :=
    (L₃.reindexTail Nr).reindexTail N₄
  have path₄ (i : ℕ) : (B₄.test i).path = (A₄.test i).path := (facts₄ i).1.trans (facts₃ (i + N₄ + Nr)).1
  have L₄ : LaterTests joins A₄ E₄' B₄ E₄ (max (max 0 (max enter wait)) 0 + history + Q.backstep + 3 + 1) := by
    refine ⟨fun i => concatenatePath (L₃'.path i) ?_, fun i => (L₃'.starts i).trans (start₄ i), fun i => ?_,
      fun i => ?_, fun i j here => ?_, fun i sign j here u late => ?_⟩
    · unfold SamePacketPath
      rw [(facts₄ i).1, (facts₄ i).2.1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have h : (B₃'.test (i + N₄)).workingAnchor ≤ (A₄.test i).workingAnchor +
          (max (max 0 (max enter wait)) 0 + history + Q.backstep + 3) := L₃'.anchors i
      rw [(facts₄ i).2.2.1]
      linarith
    · exact (facts₄ i).2.2.2.2.1.trans (L₃'.lifts i)
    · exact (congrFun (facts₄ i).2.2.2.2.2.1 j).trans (L₃'.angles i j here)
    · exact ((facts₄ i).2.2.2.2.2.2 sign j u late).trans (L₃'.contours i sign j here u ((start₄ i).trans_lt late))
  -- one backstep of the request after which the phase bound holds
  obtain ⟨B₅, E₅, L₅, angular₅, read₅, facts₅⟩ := L₄.cut angular₄ W.backstep W.backstep_positive.le
  have start₅ (i : ℕ) :
      (B₃.test (i + N₄ + Nr)).geometry.commonStart + W.backstep ≤ (B₅.test i).geometry.commonStart := by
    rw [(facts₅ i).2.2.start]
    linarith [start₄ i]
  have path₅₃ (i : ℕ) : (B₅.test i).path = (B₃.test (i + N₄ + Nr)).path := (facts₅ i).2.2.path.trans (facts₄ i).1
  have path₅ (i : ℕ) : (B₅.test i).path = (A.test (index₃ (i + N₄ + Nr))).path :=
    (path₅₃ i).trans (facts₃ (i + N₄ + Nr)).1
  have read₃₅ := read₄.trans read₅
  have inside₅ := read₃₅.domains
  have phase₅ : UniformGoodContourPhase B₅ := by
    refine ⟨phaseBound, U, fun i sign j u started late => ?_⟩
    let laterRoom := (B₅.test i).geometry.room sign j
    let oldRoom := (B₃.test (i + N₄ + Nr)).geometry.room sign j
    let z := atHeight sign u (laterRoom.good u)
    have here : z ∈ laterRoom.domain := good_height_mem_band laterRoom started
    have past : (B₅.test i).geometry.commonStart < u :=
      ((B₅.test i).geometry.common_start sign j).symm.trans_lt started
    have past₄ : (B₄.test i).geometry.commonStart < u := by
      rw [(facts₅ i).2.2.start] at past
      linarith [W.backstep_positive]
    have sameGood : laterRoom.good u = oldRoom.good u :=
      (congrFun ((facts₅ i).2.2.rooms sign j).2.1 u).trans ((facts₄ i).2.2.2.2.2.2 sign j u past₄)
    have below : z ∈ oldRoom.belowSide := by
      have oldStart : oldRoom.start < u := by
        change ((B₃.test (i + N₄ + Nr)).geometry.room sign j).start < u
        rw [(B₃.test (i + N₄ + Nr)).geometry.common_start sign j]
        linarith [start₅ i, W.backstep_positive]
      simpa only [z, sameGood] using good_height_mem_belowSide oldRoom oldStart
    have after := (start₅ i).trans_lt past
    have cut : (B₃.test (i + N₄ + Nr)).geometry.commonStart =
        (B₃.test (i + N₄ + Nr)).workingAnchor - W.backstep := (B₃.test (i + N₄ + Nr)).geometry_backstep
    have paid := reading.backstep_positive
    have localLog : (fun w => (((B₅.test i).geometry.determination sign j).logarithm j w).im)
        =ᶠ[𝓝 z] (fun w => (((B₃.test (i + N₄ + Nr)).geometry.determination sign j).logarithm j w).im) := by
      filter_upwards [((B₅.test i).geometry.room sign j).isOpen_domain.mem_nhds here] with w hw
      exact congrArg Complex.im (read₃₅.logarithm i sign j w hw)
    change |fderiv ℝ _ z 1| ≤ _
    rw [localLog.fderiv_eq (𝕜 := ℝ), path₅₃ i]
    simpa only [z, atHeight_re] using phase (i + N₄ + Nr) sign j z below
      (by dsimp only [z]; rw [atHeight_re]; linarith)
      (by dsimp only [z]; rw [atHeight_re]; exact late.le)
      (readyPhase (i + N₄ + Nr) (Nat.le_add_left _ _) z.re
        (by dsimp only [z]; rw [atHeight_re]; linarith [W.backstep_positive]))
  have ordinary₅ (i : ℕ) : (B₅.test i).ordinary = (O.reindex fun i => index₃ (i + N₄ + Nr)).test Q.jetOrder i :=
    (facts₅ i).2.2.ordinary.trans ((facts₄ i).2.1.trans (T₃.ordinary (i + N₄ + Nr)))
  have ordinaryValue (i : ℕ) : (B₅.test i).ordinary.value = (B₃.test (i + N₄ + Nr)).ordinary.value :=
    congrArg OrdinaryTest.value ((facts₅ i).2.2.ordinary.trans (facts₄ i).2.1)
  have range₅ : PacketFamilyOrdinaryRange B₅ W.ordinary := by
    intro i sign j z here
    rw [ordinaryValue i]
    exact range₃ (i + N₄ + Nr) sign j z (inside₅ i sign j here)
  -- the tests at the request
  let read := testsAtControls W B₅ range₅
  let B : ControlledPacketTests F b W ℕ := fullRoomWeakenFamily read fitQ.refines read.commonBound le_rfl
  let seed (i : ℕ) : PacketFlagEvaluation C (B.test i) := weakenFlag (flagAtControls W (range₅ i) (E₅ i)) fitQ.refines
  have domains (i : ℕ) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((B₅.test i).geometry.room sign j).domain :=
    fun _ here => (read.test i).weaken_domain_subset fitQ.refines here
  have start (i : ℕ) : (B.test i).geometry.commonStart = (B₅.test i).geometry.commonStart :=
    (B₅.test i).geometry_backstep.symm
  have startA (i : ℕ) : (A.test (index₃ (i + N₄ + Nr))).geometry.commonStart + max 0 (max enter wait) ≤
      (B.test i).geometry.commonStart := by
    rw [start i]
    linarith [start₃ (i + N₄ + Nr), start₅ i, W.backstep_positive]
  have firstStart (i : ℕ) : (A.test (index₃ (i + N₄ + Nr))).geometry.commonStart ≤ (B.test i).geometry.commonStart :=
    (le_add_of_nonneg_right (le_max_left _ _)).trans (startA i)
  have L : LaterTests joins A₄ E₄' B seed
      (max (max 0 (max enter wait)) 0 + history + Q.backstep + 3 + 1 + W.backstep) :=
    ⟨L₅.path, firstStart, L₅.anchors, L₅.lifts, L₅.angles,
      fun i sign j here u late => L₅.contours i sign j here u ((start i).symm.trans_lt late)⟩
  have epsB (i : ℕ) (j : Fin m) : (B₅.test i).geometry.epsilon j =
      if j ∈ joins then (A.test (index₃ (i + N₄ + Nr))).geometry.epsilon j
      else min (min (W.maximumJoinEpsilon j) ((A.test (index₃ (i + N₄ + Nr))).geometry.epsilon j / 2))
        (extra j) := by
    have served : (B₅.test i).geometry.epsilon j = cap j :=
      congrFun ((facts₅ i).2.2.epsilon.trans ((facts₄ i).2.2.2.2.2.1.trans (facts₃ (i + N₄ + Nr)).2.2.2.1)) j
    rw [served, angles (index₃ (i + N₄ + Nr)) j]
    rfl
  have weightB (i : ℕ) : (B₅.test i).geometry.sideWeight = weight := by
    exact (facts₅ i).2.2.sideWeight.trans ((parameters i).1.trans
      ((rooms₃ 0).2.1.symm.trans (facts₃ 0).2.2.2.2))
  have m0 : max (max 0 (max enter wait)) 0 = max 0 (max enter wait) := max_eq_left (le_max_left _ _)
  refine ⟨N₄ + Nr + N₃, fun i => index₃ (i + N₄ + Nr), B, seed, fun q => ?_,
    ⟨L.of_delay_le (by rw [m0, qb]; linarith), ?_, ?_, ?_, ?_, ?_, path₅, fun i => ?_,
      fun i => (facts₅ i).2.2.sidePower.trans (parameters i).2, fun i sign j => ?_, fun i sign j here z hz => ?_⟩,
    fun i => (add_le_add le_rfl ((le_max_right enter wait).trans (le_max_right _ _))).trans (startA i),
    fun i => ⟨fun j => epsB i j, weightB i⟩⟩
  · show index₃ (q + N₄ + Nr) = q + (N₄ + Nr + N₃)
    rw [hindex₃]
    omega
  · refine (T.reindex fun i => index₃ (i + N₄ + Nr)).of_later path₅ (fun i => ?_) (fun i => ?_)
    · change (B₅.test i).ordinary.weaken (le_max_left W.jetOrder W.taylorOrder) = _
      rw [ordinary₅ i]
      exact (O.reindex fun i => index₃ (i + N₄ + Nr)).test_weaken _ i
    · have h := firstStart i
      have c₁ := (A.test (index₃ (i + N₄ + Nr))).geometry_backstep
      have c₂ := (B.test i).geometry_backstep
      show (A.test (index₃ (i + N₄ + Nr))).workingAnchor - R.backstep ≤ (B.test i).workingAnchor - W.backstep
      linarith
  · obtain ⟨q, paid, inside⟩ := testsAtControls_angular range₅ angular₅
    exact ⟨q, fitQ.side.trans paid, fun i => (inside i).weaken fitQ.refines⟩
  · exact ordinaryTaylorOnFittedCut read fitQ.refines (le_max_right _ _)
  · change ∀ e ∈ B₅.threshold.comparisons, RateGapExpression e.1
    rw [read₃₅.threshold]
    exact rates₃
  · exact uniformGoodContourPhase_of_restriction phase₅ domains (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
  · have h := firstStart i
    rw [(A.test (index₃ (i + N₄ + Nr))).geometry_backstep, (B.test i).geometry_backstep] at h
    show (A.test (index₃ (i + N₄ + Nr))).workingAnchor ≤ (B.test i).workingAnchor
    linarith
  · exact (domains i sign j).trans ((inside₅ i sign j).trans (inside₃ (i + N₄ + Nr) sign j))
  · have here₅ := domains i sign j hz.1
    have past₅ : (B₅.test i).geometry.commonStart < z.re :=
      ((B₅.test i).geometry.common_start sign j).symm.trans_lt here₅.1
    have past₄ : (B₄.test i).geometry.commonStart < z.re := by
      rw [(facts₅ i).2.2.start] at past₅
      linarith [W.backstep_positive]
    have pastA : (A₄.test i).geometry.commonStart < z.re := (L₄.starts i).trans_lt past₄
    refine ⟨inside₃ (i + N₄ + Nr) sign j (inside₅ i sign j here₅), ?_⟩
    have margin : |signedHeight sign z - ((B₅.test i).geometry.room sign j).good z.re| <
      ((B₅.test i).geometry.room sign j).collarWidth z.re := hz.2
    rw [L₅.contours i sign j here z.re past₅, congrFun ((facts₅ i).2.2.rooms sign j).2.2.2.2.1 z.re,
      (widths i sign j z.re past₄).2, L₄.angles i j here, path₄ i] at margin
    have bounded : (A₄.test i).geometry.constant ≤ A.commonBound := A.geometry_bound (index₃ (i + N₄ + Nr))
    exact margin.trans_le (width_le_collarWidth _ sign j pastA (by
      linarith [A.commonBound_positive,
        le_max_left (2 * A.commonBound) (max (2 * B₃.commonBound) (max 512 (96 * Real.exp 1)))]))

/-- The selected scalar reply pays the phase bound on the same
prescribed good contours. -/
theorem WindowTrackedPath.later_on_tail_atWeight_atPower (T : WindowTrackedPath V near A O box)
    {O₁ : OrdinaryRoom n b} {history : ℝ} (history0 : 0 ≤ history)
    {joins : Finset (Fin m)} {side weight : ℝ} {eps extra : Fin m → ℝ}
    (epsPositive : ∀ j, 0 < eps j) (extraPositive : ∀ j, 0 < extra j)
    (angles : ∀ i j, (A.test i).geometry.epsilon j = eps j)
    (sideBound : ∀ i, (A.test i).geometry.sideWeight ≤ side)
    (serve : WindowRaySamplesWithSide V near
      (windowSuccessorContourRequest W O₁ joins side eps extra epsPositive extraPositive) history weight A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (E : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog) {p : ℝ} (large : 2 < p)
    (high : p ≤ V.power)
    (powers : ∀ i, p ≤ (A.test i).geometry.sidePower) (shorter : R.backstep < W.backstep)
    (held : ∀ i j, j ∈ joins → (A.test i).geometry.epsilon j ≤ W.maximumJoinEpsilon j)
    {growth : PacketRequest m n k b → ℝ}
    (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    (word : [] ∈ (P.working a).derivatives) (fit : ControlFit (P.working a) W)
    (room : W.ordinary.larger ⊆ (P.working a).ordinary.larger) {enter : ℝ}
    (values : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).geometry.commonStart + enter ≤ z.re → O.value i z ∈ W.ordinary.larger) (wait : ℝ) :
    ∃ (N : ℕ) (index : ℕ → ℕ) (B : ControlledPacketTests F b W ℕ)
        (seed : ∀ i, PacketFlagEvaluation C (B.test i)), (∀ q, index q = q + N) ∧
        LaterWindowTrackedOnGoodContours V near (O.reindex index) box joins (A.reindex index) (fun i => E (index i))
          (max 0 (max enter wait) + history + 2 * W.backstep + 4)
          p B seed ∧
        (∀ i, (A.test (index i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart) ∧
        ∀ i, (∀ j, (B.test i).geometry.epsilon j = if j ∈ joins then (A.test (index i)).geometry.epsilon j
            else min (min (W.maximumJoinEpsilon j) ((A.test (index i)).geometry.epsilon j / 2)) (extra j)) ∧
          (B.test i).geometry.sideWeight = weight :=
  T.later_on_tail_atWeight_via_phase history0 epsPositive extraPositive angles sideBound serve forward far
    E lifts large high powers shorter held (P.working a)
    (fun B rooms carried flags controls orders box => horizontalPhase_belowSide P a word B rooms carried flags
      (fit.trans controls) (fit.taylor.trans orders) (fun i sign j z here => room (box i sign j z here)))
    values wait

#print axioms WindowTrackedPath.later_on_tail_atWeight_via_phase
#print axioms WindowTrackedPath.later_on_tail_atWeight_atPower

end Hilbert16.CleanRoom.JointGrowth
