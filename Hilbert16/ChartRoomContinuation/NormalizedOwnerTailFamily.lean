import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.EvaluationGeometryRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.NormalizeTailRooms
import Hilbert16.ChartRoomContinuation.RootTailFamily
import Hilbert16.ChartRoomContinuation.TailGeometryIntersection
import Hilbert16.ChartRoomContinuation.TailLabelGrowth
/-! # Exact frame response growth on all retained owner regions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- After a prescribed sample, narrow the rooms and collars into the
actual response. The original independent inputs, lift and samples are
kept. Every owner region used for later growth then comes from the
response, after the common working window begins.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109,288–304,795–817`. -/
theorem FlagPacketResponse.exists_ownerTailFamily
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation C (A.test i)} (O : PacketResponse A Ev)
    (i : ι) (sampleColumn : ℝ)
    {X : RealFlagCoordinates F n b} {P : FlagChartExtension X}
    (chart : ChartTestRooms P (A.test i)) (coverage : PacketFamilyCoverage A Ev)
    (keeps : O.KeepsJoins) :
    ∃ (B : ControlledPacketTests F b R Unit) (E : ∀ u, PacketEvaluation C (B.test u)),
      ChartTestRooms P (B.test ()) ∧
      (B.test ()).path = (A.test i).path ∧ (B.test ()).ordinary = (A.test i).ordinary ∧
      (B.test ()).workingAnchor = (A.test i).workingAnchor ∧ B.threshold = A.threshold ∧
      (E ()).lift = (Ev i).lift ∧
      (B.test ()).geometry.sideWeight = (A.test i).geometry.sideWeight ∧
      (B.test ()).geometry.epsilon = (A.test i).geometry.epsilon ∧
      B.commonBound = 4 * max A.commonBound O.family.commonBound ∧
      B.smallJets = A.smallJets ∧ B.geometry_error = A.geometry_error ∧
      B.polylogBound = A.polylogBound ∧ B.bufferBound = A.bufferBound ∧
      (∀ sign j z, z.re ≤ sampleColumn → z ∈ ((A.test i).geometry.room sign j).belowSide →
        z ∈ ((B.test ()).geometry.room sign j).domain) ∧
      (∀ atom : PacketAtom C, ∀ z, z.re ≤ sampleColumn →
        (∀ sign j, z ∈ ((A.test i).geometry.room sign j).domain →
          z ∈ ((A.test i).geometry.room sign j).belowSide) →
        z ∈ atom.domain (Ev i) → z ∈ atom.domain (E ())) ∧
      (∀ sign j, HEq ((B.test ()).geometry.determination sign j)
          ((A.test i).geometry.determination sign j) ∧
        ((B.test ()).geometry.room sign j).start = ((A.test i).geometry.room sign j).start ∧
        ((B.test ()).geometry.room sign j).good = ((A.test i).geometry.room sign j).good ∧
        ((B.test ()).geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar) ∧
      PacketFamilyCoverage B E ∧
      ∀ L K, L.GrowthDemandRefines R → PacketLabelGrowth O.family O.evaluation L K →
        PacketLabelGrowth B E L K := by
  let G₀ := (A.test i).geometry
  let G₁ := (O.family.test i).geometry
  let U := max sampleColumn (max G₀.commonStart G₁.commonStart)
  let M₀ := max A.commonBound O.family.commonBound
  let M := 4 * M₀
  have boundA : A.commonBound ≤ M := by
    have le : A.commonBound ≤ M₀ := le_max_left _ _
    dsimp [M]
    linarith [A.commonBound_positive]
  have original (u : ℝ) (h : U < u) : G₀.commonStart < u :=
    ((le_max_left _ _).trans (le_max_right sampleColumn _)).trans_lt h
  have response (u : ℝ) (h : U < u) : G₁.commonStart < u :=
    ((le_max_right G₀.commonStart _).trans (le_max_right sampleColumn _)).trans_lt h
  have contour (sign : Bool) (j : Fin m) (u : ℝ) (h : U < u) :=
    O.contours i sign j u ((G₁.common_start sign j).symm ▸ response u h)
      ((G₀.common_start sign j).symm ▸ original u h)
  obtain ⟨mid, start₀, det₀, weight₀, power₀, epsilon₀, constant₀, error₀, order₀, logPower₀,
    buffer₀, rooms₀, early, later⟩ :=
    AngularGeometry.exists_tailIntersection G₀ G₁ U M₀
      ((le_max_right G₀.commonStart _).trans (le_max_right sampleColumn _))
      (O.same_inputs i).2.1 (funext fun j => keeps.1 i j).symm
      ((A.geometry_bound i).trans (le_max_left _ _))
      ((O.family.geometry_bound i).trans (le_max_right _ _))
      (fun sign j u hu => keeps.2 i sign j u ((G₁.common_start sign j).symm ▸ response u hu)
        ((G₀.common_start sign j).symm ▸ original u hu))
      (fun sign j u hu => (contour sign j u hu).2)
  have large : 4 * mid.constant ≤ M := by rw [constant₀]
  obtain ⟨G, start₁, det₁, weight₁, power₁, epsilon₁, constant, error₁, order₁, logPower₁, buffer₁,
    rooms₁, normalized⟩ := AngularGeometry.exists_normalizedBuffers mid M large
  have start := start₁.trans start₀
  have det := det₁.trans det₀
  have weight := weight₁.trans weight₀
  have power := power₁.trans power₀
  have epsilon := epsilon₁.trans epsilon₀
  have error := error₁.trans error₀
  have order := order₁.trans order₀
  have logPower := logPower₁.trans logPower₀
  have buffer := buffer₁.trans buffer₀
  have sub (sign : Bool) (j : Fin m) :
      (G.room sign j).domain ⊆ (G₀.room sign j).domain :=
    (rooms₁ sign j).2.2.2.2.trans (rooms₀ sign j).2.2.2.2.2.1
  have sideKept (sign : Bool) (j : Fin m) :
      (G.room sign j).side = (G₀.room sign j).side :=
    (rooms₁ sign j).2.1.trans (rooms₀ sign j).2.1
  have collarSub (sign : Bool) (j : Fin m) : (G.room sign j).collar ⊆ (G₀.room sign j).collar := by
    intro z hz
    refine (rooms₀ sign j).2.2.2.2.2.2.1 ⟨(rooms₁ sign j).2.2.2.2 hz.1, ?_⟩
    rw [← (rooms₁ sign j).1, ← (rooms₁ sign j).2.2.2.1]
    exact hz.2
  have fringeSub (sign : Bool) (j : Fin m) : (G.room sign j).fringe ⊆ (G₀.room sign j).fringe := by
    intro z hz
    refine (rooms₀ sign j).2.2.2.2.2.2.2 ⟨(rooms₁ sign j).2.2.2.2 hz.1, ?_, ?_⟩
    · rw [← (rooms₁ sign j).1, ← (rooms₁ sign j).2.2.2.1]
      exact hz.2.1
    · rw [← (rooms₁ sign j).2.1]
      exact hz.2.2
  have earlyBand (sign : Bool) (j : Fin m) (z : ℂ) (before : z.re ≤ sampleColumn)
      (hz : z ∈ (G₀.room sign j).belowSide) : z ∈ (G.room sign j).domain := by
    have oldMid := early sign j z (before.trans (le_max_left _ _)) hz.1
    have below : signedHeight sign z ≤ (G.room sign j).side z.re := by
      rw [sideKept]
      exact hz.2
    have past : (G.room sign j).start < z.re := by
      rw [G.common_start, start₁, ← mid.common_start sign j]
      exact oldMid.1
    have upper : (G.room sign j).side z.re < (G.room sign j).upper z.re := by
      linarith [(G.room sign j).side_positive z.re past, ((G.room sign j).ordered z.re past).2.2]
    exact ⟨past, by rw [(rooms₁ sign j).2.2.1]; exact oldMid.2.1, below.trans_lt upper⟩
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
      commonBound := M
      commonBound_positive := A.commonBound_positive.trans_le boundA
      ordinary_jet_bound := fun _ j a ha u hu late =>
        (A.ordinary_jet_bound i j a ha u hu late).trans boundA
      background_bound := fun _ sign j l => (A.background_bound i sign j l).trans boundA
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
      geometry_bound := fun _ => le_of_eq constant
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
      exact ⟨(normalized sign j u hu).1, by
        change (G.room sign j).sideWidth u ≤
          2 / (G.constant * (A.test i).path.rate j u *
            (1 + (A.test i).path.referenceLog j u) ^ G.bufferPower)
        rw [constant, buffer₁]
        exact (normalized sign j u hu).2⟩
    · change G.sidePower + 2 ≤ G.bufferPower
      rw [power, buffer]
      exact chart.2.2.1
    · intro sign j hj u hu
      have past : (G₀.room sign j).start < u := by
        rw [G₀.common_start sign j, ← start, ← G.common_start sign j]
        exact hu
      exact (chart.2.2.2 sign j hj u past).trans (by rw [(rooms₁ sign j).2.2.1]; exact (rooms₀ sign j).2.2.2.2.1 u)
  obtain ⟨eval, rawDomain, lift, backgroundDomain, cutoffDomain, _, _, _, _, _⟩ :=
    (Ev i).geometry_restriction (U := T) rfl sub collarSub fringeSub
      (fun sign j l z _ => congrArg (fun D => (D sign j).logarithm l z) det)
      (fun sign j z _ => congrArg (fun D => (D sign j).background z) det)
      rfl le_rfl sideKept
  let E (u : Unit) : PacketEvaluation C (B.test u) := eval
  obtain ⟨H, shapes, cover⟩ := coverage
  have covered : PacketFamilyCoverage B E := by
    refine ⟨H, shapes, fun _ z h => ?_⟩
    have old := cover i z h
    have new := PacketTest.coverAt_mono (T := A.test i) (U := T) (fun sign j region => by
      cases region
      · intro w hw
        exact ⟨sub sign j hw.1, sideKept sign j ▸ hw.2⟩
      · exact collarSub sign j
      · exact fringeSub sign j) old
    change T.CoverAt eval.domain eval.backgroundRawDomain z
    rwa [rawDomain, backgroundDomain]
  refine ⟨B, E, chartT, rfl, rfl, rfl, rfl, lift, weight, epsilon, rfl, rfl, rfl, rfl, rfl,
    earlyBand, ?_, ?_, covered, ?_⟩
  · intro atom z early owner hz
    cases atom with
    | raw sign label =>
      change z ∈ eval.domain sign label
      rwa [rawDomain]
    | backgroundRaw l sign label =>
      change z ∈ eval.backgroundRawDomain l sign label
      rwa [backgroundDomain]
    | cutoff c =>
      change z ∈ eval.cutoffDomain c
      rwa [cutoffDomain]
    | background sign j l => exact earlyBand sign j z early (owner sign j hz)
    | logarithm sign j l => exact earlyBand sign j z early (owner sign j hz)
  · intro sign j
    refine ⟨heq_of_eq (congrFun (congrFun det sign) j), ?_,
      (rooms₁ sign j).1.trans (rooms₀ sign j).1, collarSub sign j⟩
    rw [G.common_start, start, G₀.common_start]
  · intro L K refines growth
    exact FlagPacketResponse.labelGrowth_on_owner_tail O i (U + 1)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl lift
      (fun sign j region z late hz => by
        have agree := later sign j z late.le
        cases region
        · exact agree.1 ⟨(rooms₁ sign j).2.2.2.2 hz.1, (rooms₁ sign j).2.1 ▸ hz.2⟩
        · apply agree.2.1
          refine ⟨(rooms₁ sign j).2.2.2.2 hz.1, ?_⟩
          rw [← (rooms₁ sign j).1, ← (rooms₁ sign j).2.2.2.1]
          exact hz.2
        · apply agree.2.2
          refine ⟨(rooms₁ sign j).2.2.2.2 hz.1, ?_, ?_⟩
          · rw [← (rooms₁ sign j).1, ← (rooms₁ sign j).2.2.2.1]
            exact hz.2.1
          · rw [← (rooms₁ sign j).2.1]
            exact hz.2.2)
      (fun sign j z hz => by
        change ((G₁.determination sign j).scale j z) = ((G.determination sign j).scale j z)
        rw [det]
        exact congrArg Complex.exp (O.family_logarithm i sign j z hz))
      refines covered growth

#print axioms FlagPacketResponse.exists_ownerTailFamily

end Hilbert16.OneRateLayers.PathSupply
