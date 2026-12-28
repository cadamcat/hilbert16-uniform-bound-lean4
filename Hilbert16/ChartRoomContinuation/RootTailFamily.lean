import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.EvaluationGeometryRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.RootTailRoom
/-! # The controlled family of a retained root test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/-- The restriction to a narrowed root tail retains all controls of the
singleton family. Each original room and atom domain still contains its points
through the prescribed column. The chart and the evaluations use the same
inputs and lifts. Source: `03-separation.tex:91–118,141–147`,
`04-calculus.tex:46–77,93–109,128–133,795–817`. -/
theorem FlagPacketResponse.exists_rootTailFamily_all
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation C (A.test i)} (O : PacketResponse A Ev)
    (i : ι) (sampleColumn : ℝ)
    {X : RealFlagCoordinates F n b} {P : FlagChartExtension X}
    (chart : ChartTestRooms P (A.test i)) :
    ∃ (B : ControlledPacketTests F b R Unit) (E : ∀ u, PacketEvaluation C (B.test u)) (U : ℝ),
      ChartTestRooms P (B.test ()) ∧
      (B.test ()).path = (A.test i).path ∧ (B.test ()).ordinary = (A.test i).ordinary ∧
      (B.test ()).workingAnchor = (A.test i).workingAnchor ∧ B.threshold = A.threshold ∧
      (E ()).lift = (Ev i).lift ∧
      (B.test ()).geometry.sideWeight = (A.test i).geometry.sideWeight ∧
      (B.test ()).geometry.epsilon = (A.test i).geometry.epsilon ∧
      B.commonBound = A.commonBound ∧ B.smallJets = A.smallJets ∧
      B.geometry_error = A.geometry_error ∧ B.polylogBound = A.polylogBound ∧
      B.bufferBound = A.bufferBound ∧
      (∀ sign j z, ((B.test ()).geometry.determination sign j).scale j z =
        ((A.test i).geometry.determination sign j).scale j z) ∧
      sampleColumn ≤ U ∧
      (∀ sign j z, z.re ≤ U → z ∈ ((A.test i).geometry.room sign j).domain →
        z ∈ ((B.test ()).geometry.room sign j).domain) ∧
      (∀ a : PacketAtom C, ∀ z, z.re ≤ U → z ∈ a.domain (Ev i) → z ∈ a.domain (E ())) ∧
      (∀ sign z, U + 1 ≤ z.re → z ∈ ((B.test ()).geometry.room sign C.firstBand).belowSide →
        z ∈ ((O.family.test i).geometry.room sign C.firstBand).belowSide) ∧
      (∀ l sign label word z,
        ((E ()).backgroundRaw l sign label).jet word z =
          ((Ev i).backgroundRaw l sign label).jet word z) ∧
      (∀ sign j,
        HEq ((B.test ()).geometry.determination sign j) ((A.test i).geometry.determination sign j) ∧
        ((B.test ()).geometry.room sign j).start = ((A.test i).geometry.room sign j).start ∧
        ((B.test ()).geometry.room sign j).good = ((A.test i).geometry.room sign j).good ∧
        ((B.test ()).geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar) ∧
      (∀ sign j, 0 < j.val → (B.test ()).geometry.room sign j = (A.test i).geometry.room sign j) ∧
      (∀ sign j, ((B.test ()).geometry.room sign j).belowSide ⊆ ((A.test i).geometry.room sign j).belowSide ∧
        ((B.test ()).geometry.room sign j).fringe ⊆ ((A.test i).geometry.room sign j).fringe) ∧
      ∀ sign label word z, ((E ()).raw sign label).jet word z = ((Ev i).raw sign label).jet word z := by
  obtain ⟨G, U, start, det, weight, power, epsilon, constant, error, order, logPower, buffer,
    sample_le, rooms, early, later, tail⟩ := FlagPacketResponse.exists_rootTailGeometry_all O i sampleColumn
  have sub (sign : Bool) (j : Fin m) :
      (G.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain :=
    (rooms sign j).2.2.2.2.2.2
  let T : PacketTest F n b R :=
    { A.test i with
      geometry := G
      geometry_order := order.symm ▸ (A.test i).geometry_order
      side_weight_guard := weight.symm ▸ (A.test i).side_weight_guard
      join_epsilon_guard := fun j => by
        rw [epsilon]
        exact (A.test i).join_epsilon_guard j
      full_ordinary_range := fun sign j z hz back =>
        (A.test i).full_ordinary_range sign j z (sub sign j hz) back
      geometry_backstep := start.trans (A.test i).geometry_backstep }
  let B : ControlledPacketTests F b R Unit :=
    { A.reindex (fun _ : Unit => i) with
      test := fun _ => T
      ordinary_forward_strip := fun _ z hz hf hw =>
        A.ordinary_forward_strip i z (start ▸ hz) hf hw
      ordinary_room_width := fun _ sign j z hz =>
        A.ordinary_room_width i sign j z (sub sign j hz)
      start_floor := fun _ sign j hj => by
        change (A.test i).path.anchor - A.startFloor ≤ (G.room sign j).start
        rw [G.common_start sign j, start, ← (A.test i).geometry.common_start sign j]
        exact A.start_floor i sign j hj
      polylog_bound := fun _ => logPower.symm ▸ A.polylog_bound i
      buffer_bound := fun _ => buffer.symm ▸ A.buffer_bound i
      background_domain := fun _ sign j l z hz =>
        A.background_domain i sign j l ⟨sub sign j hz.1, hz.2⟩
      background_value := by
        intro u sign j l z hz
        change (A.backgroundControl i sign j l).value z = (G.determination sign j).background z l
        rw [det]
        exact A.background_value i sign j l (sub sign j hz)
      geometry_bound := fun _ => constant.symm ▸ A.geometry_bound i
      geometry_error_bound := by
        intro u v hv
        change G.error.value v ≤ A.geometry_error.value v
        rw [error]
        exact A.geometry_error_bound i v hv
      ordinary_room_growth := by
        obtain ⟨K, hK⟩ := A.ordinary_room_growth
        refine ⟨K, ?_⟩
        intro u sign j z hz hu ready
        have prev := hK i sign j z (sub sign j hz) hu ready
        change _ ≤ K * (((G.determination sign j).scale j z).re +
          (A.test i).path.enteringExceptional j)
        rwa [det]
      ordinary_room_drift := by
        obtain ⟨M, hM⟩ := A.ordinary_room_drift
        exact ⟨M, fun _ sign j z hz hu him => hM i sign j z (sub sign j hz) hu him⟩
      ordinary_derivative_taylor :=
        A.ordinary_derivative_taylor.restrict (fun _ : Unit => i) (fun _ => rfl)
          (fun _ => rfl) (fun _ => sub) le_rfl }
  have chartT : ChartTestRooms P T := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z hz l
      change (G.determination sign j).background z l = _
      rw [det]
      exact chart.1 sign j z (sub sign j hz) l
    · intro sign j u hu
      have past : ((A.test i).geometry.room sign j).start < u := by
        rw [(A.test i).geometry.common_start sign j, ← start, ← G.common_start sign j]
        exact hu
      obtain ⟨_, side, _, width, upper, _, _⟩ := rooms sign j
      change (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
        (G.room sign j).sideWidth u ≤
          2 / (G.constant * T.path.rate j u * (1 + T.path.referenceLog j u) ^ G.bufferPower)
      rw [upper, side, width, constant, buffer]
      exact chart.2.1 sign j u past
    · change G.sidePower + 2 ≤ G.bufferPower
      rw [power, buffer]
      exact chart.2.2.1
    · intro sign j hj u hu
      have past : ((A.test i).geometry.room sign j).start < u := by
        rw [(A.test i).geometry.common_start sign j, ← start, ← G.common_start sign j]
        exact hu
      have lower := (rooms sign j).2.2.2.2.2.1 u
      exact (chart.2.2.2 sign j hj u past).trans lower
  have collars (sign : Bool) (j : Fin m) :
      (T.geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar := by
    intro z hz
    obtain ⟨good, _, width, _⟩ := rooms sign j
    have hc := hz.2
    change |signedHeight sign z - (G.room sign j).good z.re| < (G.room sign j).collarWidth z.re at hc
    rw [good, width] at hc
    exact ⟨sub sign j hz.1, hc⟩
  have fringes (sign : Bool) (j : Fin m) :
      (T.geometry.room sign j).fringe ⊆ ((A.test i).geometry.room sign j).fringe := by
    intro z hz
    obtain ⟨good, side, width, _⟩ := rooms sign j
    have hf := hz.2
    change (G.room sign j).good z.re - (G.room sign j).collarWidth z.re < signedHeight sign z ∧
      signedHeight sign z ≤ (G.room sign j).side z.re at hf
    rw [good, side, width] at hf
    exact ⟨sub sign j hz.1, hf⟩
  have belowSide (sign : Bool) (j : Fin m) :
      (T.geometry.room sign j).belowSide ⊆ ((A.test i).geometry.room sign j).belowSide := by
    intro z hz
    refine ⟨sub sign j hz.1, ?_⟩
    rw [← (rooms sign j).2.1]
    exact hz.2
  obtain ⟨eval, rawDomain, lift, backgroundDomain, cutoffDomain, rawJet, _, _, backgroundJet, _⟩ :=
    (Ev i).geometry_restriction (U := T) rfl sub collars fringes
      (fun sign j l z _ => congrArg (fun D => (D sign j).logarithm l z) det)
      (fun sign j z _ => congrArg (fun D => (D sign j).background z) det)
      rfl le_rfl (fun sign j => (rooms sign j).2.1)
  let E (u : Unit) : PacketEvaluation C (B.test u) := eval
  refine ⟨B, E, U, chartT, rfl, rfl, rfl, rfl, lift, weight, epsilon, rfl, rfl, rfl, rfl, rfl,
    ?_, sample_le, early, ?_, tail, backgroundJet, ?_, later,
    fun sign j => ⟨belowSide sign j, fringes sign j⟩, rawJet⟩
  · intro sign j z
    exact congrArg (fun D => (D sign j).scale j z) det
  · intro a z hu hz
    cases a with
    | raw sign label =>
      change z ∈ eval.domain sign label
      rwa [rawDomain]
    | backgroundRaw l sign label =>
      change z ∈ eval.backgroundRawDomain l sign label
      rwa [backgroundDomain]
    | cutoff c =>
      change z ∈ eval.cutoffDomain c
      rwa [cutoffDomain]
    | background sign j l =>
      exact early sign j z hu hz
    | logarithm sign j l =>
      exact early sign j z hu hz
  · intro sign j
    refine ⟨heq_of_eq (congrFun (congrFun det sign) j), ?_, (rooms sign j).1, collars sign j⟩
    exact (G.common_start sign j).trans (start.trans ((A.test i).geometry.common_start sign j).symm)

/-- The restriction to a narrowed root tail retains all controls of the
singleton family. Each original room and atom domain still contains its points
through the prescribed column. The chart and the evaluations use the same
inputs and lifts. Source: `03-separation.tex:91–118,141–147`,
`04-calculus.tex:46–77,93–109,128–133,795–817`. -/
theorem FlagPacketResponse.exists_rootTailFamily
    {Tag : Type} {n k : ℕ} {F : FlagSignature 1 k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest 1 n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation C (A.test i)} (O : PacketResponse A Ev)
    (i : ι) (sampleColumn : ℝ)
    {X : RealFlagCoordinates F n b} {P : FlagChartExtension X}
    (chart : ChartTestRooms P (A.test i)) :
    ∃ (B : ControlledPacketTests F b R Unit) (E : ∀ u, PacketEvaluation C (B.test u)) (U : ℝ),
      ChartTestRooms P (B.test ()) ∧
      (B.test ()).path = (A.test i).path ∧ (B.test ()).ordinary = (A.test i).ordinary ∧
      (B.test ()).workingAnchor = (A.test i).workingAnchor ∧ B.threshold = A.threshold ∧
      (E ()).lift = (Ev i).lift ∧
      (B.test ()).geometry.sideWeight = (A.test i).geometry.sideWeight ∧
      (B.test ()).geometry.epsilon = (A.test i).geometry.epsilon ∧
      B.commonBound = A.commonBound ∧ B.smallJets = A.smallJets ∧
      B.geometry_error = A.geometry_error ∧ B.polylogBound = A.polylogBound ∧
      B.bufferBound = A.bufferBound ∧
      (∀ sign z, ((B.test ()).geometry.determination sign C.firstBand).scale C.firstBand z =
        ((A.test i).geometry.determination sign C.firstBand).scale C.firstBand z) ∧
      sampleColumn ≤ U ∧
      (∀ sign j z, z.re ≤ U → z ∈ ((A.test i).geometry.room sign j).domain →
        z ∈ ((B.test ()).geometry.room sign j).domain) ∧
      (∀ a : PacketAtom C, ∀ z, z.re ≤ U → z ∈ a.domain (Ev i) → z ∈ a.domain (E ())) ∧
      (∀ sign z, U + 1 ≤ z.re → z ∈ ((B.test ()).geometry.room sign C.firstBand).belowSide →
        z ∈ ((O.family.test i).geometry.room sign C.firstBand).belowSide) ∧
      (∀ l sign label word z,
        ((E ()).backgroundRaw l sign label).jet word z =
          ((Ev i).backgroundRaw l sign label).jet word z) ∧
      ∀ sign j,
        HEq ((B.test ()).geometry.determination sign j) ((A.test i).geometry.determination sign j) ∧
        ((B.test ()).geometry.room sign j).start = ((A.test i).geometry.room sign j).start ∧
        ((B.test ()).geometry.room sign j).good = ((A.test i).geometry.room sign j).good ∧
        ((B.test ()).geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar := by
  obtain ⟨B, E, U, rooms, path, ordinary, anchor, threshold, lift, side, angles, common,
    small, error, polylog, buffer, scale, sample, early, atoms, tail, background, retained,
    _, _, _⟩ := FlagPacketResponse.exists_rootTailFamily_all O i sampleColumn chart
  exact ⟨B, E, U, rooms, path, ordinary, anchor, threshold, lift, side, angles, common,
    small, error, polylog, buffer, fun sign z => scale sign C.firstBand z, sample, early, atoms,
    tail, background, retained⟩

#print axioms FlagPacketResponse.exists_rootTailFamily_all
#print axioms FlagPacketResponse.exists_rootTailFamily

end Hilbert16.OneRateLayers
