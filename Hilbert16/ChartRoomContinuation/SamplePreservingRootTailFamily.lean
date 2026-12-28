import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.EvaluationGeometryRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.RootTailRoom
/-! # Root tail restrictions of controlled chart families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {Ev : ∀ i, PacketEvaluation C (A.test i)}
  {X : RealFlagCoordinates F n b} {P : FlagChartExtension X}

/-- The selected tests and evaluations on root rooms that may narrow after
individual sample columns. The response supplies the late root regions.
Source: `03-separation.tex:91–118,141–147` and `04-calculus.tex:46–77,93–109,795–817`. -/
structure SamplePreservingRootTailFamilyAt (P : FlagChartExtension X)
    (A : ControlledPacketTests F b R ι) (Ev : ∀ i, PacketEvaluation C (A.test i))
    (target : ι → Bool → Set ℂ) (sampleColumn : ι → ℝ) where
  family : ControlledPacketTests F b R ι
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  cut : ι → ℝ
  chart : ∀ i, ChartTestRooms P (family.test i)
  path : ∀ i, (family.test i).path = (A.test i).path
  ordinary : ∀ i, (family.test i).ordinary = (A.test i).ordinary
  anchor : ∀ i, (family.test i).workingAnchor = (A.test i).workingAnchor
  threshold : family.threshold = A.threshold
  bounds : family.commonBound = A.commonBound ∧ family.smallJets = A.smallJets ∧
    family.geometry_error = A.geometry_error ∧ family.polylogBound = A.polylogBound ∧
    family.bufferBound = A.bufferBound
  polylogPower : ∀ i, (family.test i).geometry.polylogPower = (A.test i).geometry.polylogPower
  bufferPower : ∀ i, (family.test i).geometry.bufferPower = (A.test i).geometry.bufferPower
  sideWeight : ∀ i, (family.test i).geometry.sideWeight = (A.test i).geometry.sideWeight
  epsilon : ∀ i, (family.test i).geometry.epsilon = (A.test i).geometry.epsilon
  determination : ∀ i sign j,
    HEq ((family.test i).geometry.determination sign j) ((A.test i).geometry.determination sign j)
  scale : ∀ i sign j z, ((family.test i).geometry.determination sign j).scale j z =
    ((A.test i).geometry.determination sign j).scale j z
  subroom : ∀ i sign j, ((family.test i).geometry.room sign j).domain ⊆
    ((A.test i).geometry.room sign j).domain
  bands : ∀ i sign j z, z.re ≤ sampleColumn i → z ∈ ((A.test i).geometry.room sign j).domain →
    z ∈ ((family.test i).geometry.room sign j).domain
  tail : ∀ i sign z, cut i + 1 ≤ z.re → z ∈ ((family.test i).geometry.room sign C.firstBand).belowSide →
    z ∈ target i sign
  belowSide : ∀ i sign j, ((family.test i).geometry.room sign j).belowSide ⊆
    ((A.test i).geometry.room sign j).belowSide
  collar : ∀ i sign j, ((family.test i).geometry.room sign j).collar ⊆
    ((A.test i).geometry.room sign j).collar
  fringe : ∀ i sign j, ((family.test i).geometry.room sign j).fringe ⊆
    ((A.test i).geometry.room sign j).fringe
  coverage : PacketFamilyCoverage family evaluation
  lift : ∀ i, (evaluation i).lift = (Ev i).lift
  rawJet : ∀ i sign label word z, ((evaluation i).raw sign label).jet word z =
    ((Ev i).raw sign label).jet word z
  backgroundJet : ∀ i l sign label word z, ((evaluation i).backgroundRaw l sign label).jet word z =
    ((Ev i).backgroundRaw l sign label).jet word z

/-- The selected root tails towards the corresponding rooms of a response. -/
abbrev SamplePreservingRootTailFamily (P : FlagChartExtension X)
    (O : PacketResponse A Ev) (sampleColumn : ι → ℝ) :=
  SamplePreservingRootTailFamilyAt P A Ev
    (fun i sign => ((O.family.test i).geometry.room sign C.firstBand).belowSide) sampleColumn

/-- Each member can retain all its room points at the sample column while
narrowing the root room further along its real ray. One set of family bounds
and comparisons still controls the restricted tests. -/
theorem exists_samplePreservingRootTailFamily_towards
    {p : ι → FreePath F} (target : ∀ i, AngularGeometry (p i))
    (sampleColumn floor : ι → ℝ) (start : ∀ i, (target i).commonStart ≤ floor i)
    (side : ∀ i sign u, floor i < u → ((A.test i).geometry.room sign C.firstBand).start < u →
      ((target i).room sign C.firstBand).side u = ((A.test i).geometry.room sign C.firstBand).side u)
    (chart : ∀ i, ChartTestRooms P (A.test i)) (coverage : PacketFamilyCoverage A Ev) :
    Nonempty (SamplePreservingRootTailFamilyAt P A Ev
      (fun i sign => ((target i).room sign C.firstBand).belowSide) sampleColumn) := by
  choose G U start det weight power epsilon constant error order logPower buffer sample_le rooms early _later tail
    using fun i => (A.test i).geometry.exists_rootTailGeometry_towards (target i)
      C.firstBand C.firstBand_zero (sampleColumn i) (floor i) (start i) (side i)
  have sub (i : ι) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain :=
    (rooms i sign j).2.2.2.2.2.2
  let T (i : ι) : PacketTest F n b R :=
    { A.test i with
      geometry := G i
      geometry_order := (order i).symm ▸ (A.test i).geometry_order
      side_weight_guard := (weight i).symm ▸ (A.test i).side_weight_guard
      join_epsilon_guard := fun j => by
        rw [epsilon i]
        exact (A.test i).join_epsilon_guard j
      full_ordinary_range := fun sign j z hz back =>
        (A.test i).full_ordinary_range sign j z (sub i sign j hz) back
      geometry_backstep := (start i).trans (A.test i).geometry_backstep }
  let B : ControlledPacketTests F b R ι :=
    { A with
      test := T
      ordinary_forward_strip := fun i z hz hf hw =>
        A.ordinary_forward_strip i z (start i ▸ hz) hf hw
      ordinary_room_width := fun i sign j z hz =>
        A.ordinary_room_width i sign j z (sub i sign j hz)
      start_floor := fun i sign j hj => by
        change (A.test i).path.anchor - A.startFloor ≤ ((G i).room sign j).start
        rw [(G i).common_start sign j, start i, ← (A.test i).geometry.common_start sign j]
        exact A.start_floor i sign j hj
      polylog_bound := fun i => (logPower i).symm ▸ A.polylog_bound i
      buffer_bound := fun i => (buffer i).symm ▸ A.buffer_bound i
      background_domain := fun i sign j l z hz =>
        A.background_domain i sign j l ⟨sub i sign j hz.1, hz.2⟩
      background_value := by
        intro i sign j l z hz
        change (A.backgroundControl i sign j l).value z = ((G i).determination sign j).background z l
        rw [det i]
        exact A.background_value i sign j l (sub i sign j hz)
      geometry_bound := fun i => (constant i).symm ▸ A.geometry_bound i
      geometry_error_bound := by
        intro i v hv
        change (G i).error.value v ≤ A.geometry_error.value v
        rw [error i]
        exact A.geometry_error_bound i v hv
      ordinary_room_growth := by
        obtain ⟨K, hK⟩ := A.ordinary_room_growth
        refine ⟨K, ?_⟩
        intro i sign j z hz hu ready
        have prev := hK i sign j z (sub i sign j hz) hu ready
        change _ ≤ K * ((((G i).determination sign j).scale j z).re +
          (A.test i).path.enteringExceptional j)
        rwa [det i]
      ordinary_room_drift := by
        obtain ⟨M, hM⟩ := A.ordinary_room_drift
        exact ⟨M, fun i sign j z hz hu him => hM i sign j z (sub i sign j hz) hu him⟩
      ordinary_derivative_taylor :=
        A.ordinary_derivative_taylor.restrict id (fun _ => rfl) (fun _ => rfl) sub le_rfl }
  have chartT (i : ι) : ChartTestRooms P (T i) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z hz l
      change ((G i).determination sign j).background z l = _
      rw [det i]
      exact (chart i).1 sign j z (sub i sign j hz) l
    · intro sign j u hu
      have past : ((A.test i).geometry.room sign j).start < u := by
        rw [(A.test i).geometry.common_start sign j, ← start i, ← (G i).common_start sign j]
        exact hu
      obtain ⟨_, side, _, width, upper, _, _⟩ := rooms i sign j
      change ((G i).room sign j).upper u ≤ ((G i).room sign j).side u + 2 * ((G i).room sign j).sideWidth u ∧
        ((G i).room sign j).sideWidth u ≤
          2 / ((G i).constant * (T i).path.rate j u * (1 + (T i).path.referenceLog j u) ^ (G i).bufferPower)
      rw [upper, side, width, constant i, buffer i]
      exact (chart i).2.1 sign j u past
    · change (G i).sidePower + 2 ≤ (G i).bufferPower
      rw [power i, buffer i]
      exact (chart i).2.2.1
    · intro sign j hj u hu
      have past : ((A.test i).geometry.room sign j).start < u := by
        rw [(A.test i).geometry.common_start sign j, ← start i, ← (G i).common_start sign j]
        exact hu
      exact ((chart i).2.2.2 sign j hj u past).trans ((rooms i sign j).2.2.2.2.2.1 u)
  have collars (i : ι) (sign : Bool) (j : Fin m) :
      ((T i).geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar := by
    intro z hz
    obtain ⟨good, _, width, _⟩ := rooms i sign j
    have hc := hz.2
    change |signedHeight sign z - ((G i).room sign j).good z.re| < ((G i).room sign j).collarWidth z.re at hc
    rw [good, width] at hc
    exact ⟨sub i sign j hz.1, hc⟩
  have fringes (i : ι) (sign : Bool) (j : Fin m) :
      ((T i).geometry.room sign j).fringe ⊆ ((A.test i).geometry.room sign j).fringe := by
    intro z hz
    obtain ⟨good, side, width, _⟩ := rooms i sign j
    have hf := hz.2
    change ((G i).room sign j).good z.re - ((G i).room sign j).collarWidth z.re < signedHeight sign z ∧
      signedHeight sign z ≤ ((G i).room sign j).side z.re at hf
    rw [good, side, width] at hf
    exact ⟨sub i sign j hz.1, hf⟩
  have below (i : ι) (sign : Bool) (j : Fin m) :
      ((T i).geometry.room sign j).belowSide ⊆ ((A.test i).geometry.room sign j).belowSide := by
    intro z hz
    refine ⟨sub i sign j hz.1, ?_⟩
    rw [← (rooms i sign j).2.1]
    exact hz.2
  choose eval rawDomain lift backgroundDomain _cutoffDomain rawJet _bgJet _logJet backgroundJet _cutoffJet
    using fun i => (Ev i).geometry_restriction (U := T i) rfl (sub i) (collars i) (fringes i)
      (fun sign j l z _ => congrArg (fun D => (D sign j).logarithm l z) (det i))
      (fun sign j z _ => congrArg (fun D => (D sign j).background z) (det i))
      rfl le_rfl (fun sign j => (rooms i sign j).2.1)
  obtain ⟨H, shapes, cover⟩ := coverage
  have covered : PacketFamilyCoverage B eval := by
    refine ⟨H, shapes, fun i z h => ?_⟩
    have new := PacketTest.coverAt_mono (T := A.test i) (U := T i) (fun sign j region => by
      cases region
      · exact below i sign j
      · exact collars i sign j
      · exact fringes i sign j) (cover i z h)
    change (T i).CoverAt (eval i).domain (eval i).backgroundRawDomain z
    rwa [rawDomain i, backgroundDomain i]
  exact ⟨{
    family := B
    evaluation := eval
    cut := U
    chart := chartT
    path := fun _ => rfl
    ordinary := fun _ => rfl
    anchor := fun _ => rfl
    threshold := rfl
    bounds := ⟨rfl, rfl, rfl, rfl, rfl⟩
    polylogPower := logPower
    bufferPower := buffer
    sideWeight := weight
    epsilon := epsilon
    determination := fun i sign j => heq_of_eq (congrFun (congrFun (det i) sign) j)
    scale := fun i sign j z => congrArg (fun D => (D sign j).scale j z) (det i)
    subroom := sub
    bands := fun i sign j z hz => early i sign j z (hz.trans (sample_le i))
    tail := tail
    belowSide := below
    collar := collars
    fringe := fringes
    coverage := covered
    lift := lift
    rawJet := rawJet
    backgroundJet := backgroundJet }⟩

/-- The original response supplies the target geometry at the end of each
selected root tail. -/
theorem FlagPacketResponse.exists_samplePreservingRootTailFamily
    (O : PacketResponse A Ev) (sampleColumn : ι → ℝ)
    (chart : ∀ i, ChartTestRooms P (A.test i)) (coverage : PacketFamilyCoverage A Ev) :
    Nonempty (SamplePreservingRootTailFamily P O sampleColumn) :=
  exists_samplePreservingRootTailFamily_towards (fun i => (O.family.test i).geometry)
    sampleColumn (fun i => (O.family.test i).geometry.commonStart) (fun _ => le_rfl)
    (fun i sign u hu old => (O.contours i sign C.firstBand u
      (((O.family.test i).geometry.common_start sign C.firstBand).symm ▸ hu) old).2) chart coverage

#print axioms exists_samplePreservingRootTailFamily_towards
#print axioms FlagPacketResponse.exists_samplePreservingRootTailFamily

end Hilbert16.OneRateLayers.PathSupply
