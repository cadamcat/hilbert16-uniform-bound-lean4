import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorDisks
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryChartGeometryFamily
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.PackageProofs.RetainedContours.Construction.StartRestrictedGeometry
/-! # Controlled test families along a selected chart path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped BigOperators Topology

/-- The half-angles in a fixed positive interval index the auxiliary rooms. -/
abbrev AuxiliaryChartHalfAngles (m : ℕ) (θ : ℝ) :=
  {eps : Fin m → ℝ // ∀ j, θ ≤ eps j ∧ eps j ≤ 1 / 2}

private structure ChartGeometryFamily
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {P : FreePath F} {f : ℂ → ComplexSpace n}
    (X : ChartPathContext E P f) (W : PacketRequest m n k b) (σ : Type) (S δ : ℝ) where
  geometry : σ → AngularGeometry P
  constant : ℝ
  polylogBound : ℕ
  bufferBound : ℕ
  error : VanishingModulus
  start : ∀ e, (geometry e).commonStart = S
  determination : ∀ e sign j, (geometry e).determination sign j =
    chartDetermination E P f X.region X.region_open X.analytic
  weight : ∀ e, W.minimumSideWeight ≤ (geometry e).sideWeight
  angles : ∀ e j, (geometry e).epsilon j ≤ W.maximumJoinEpsilon j
  order : ∀ e, W.jetOrder + W.taylorOrder ≤ (geometry e).jetOrder
  bound : ∀ e, (geometry e).constant ≤ constant
  polylog : ∀ e, (geometry e).polylogPower ≤ polylogBound
  buffer : ∀ e, (geometry e).bufferPower ≤ bufferBound
  error_bound : ∀ e u, S ≤ u → (geometry e).error.value u ≤ error.value u
  dimensions : ∀ e sign j u, S < u →
    ((geometry e).room sign j).upper u ≤
      ((geometry e).room sign j).side u + 2 * ((geometry e).room sign j).sideWidth u ∧
    ((geometry e).room sign j).sideWidth u ≤
      2 / ((geometry e).constant * P.rate j u * (1 + P.referenceLog j u) ^ (geometry e).bufferPower)
  buffer_margin : ∀ e, (geometry e).sidePower + 2 ≤ (geometry e).bufferPower
  root_lower : ∀ e sign (j : Fin m), j.val = 0 → ∀ u, S < u →
    -(1 / P.rate j u) ≤ ((geometry e).room sign j).lower u
  logs : ∀ e sign j z, z ∈ ((geometry e).room sign j).domain → ChartLogRegion P j z
  range : ∀ e sign j z, z ∈ ((geometry e).room sign j).domain →
    z ∈ angularRange P j X.width S ∧ |z.im| < δ

private theorem ChartPathContext.exists_chartTestFamily_of_geometry
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {R : PacketRequest m n k b} {ι σ : Type}
    (A : ControlledPacketTests F b R ι) (i : ι)
    (X : ChartPathContext E (A.test i).path (A.test i).ordinary.value)
    (W : PacketRequest m n k b) (floor : ℝ)
    (keep : (σ → AngularGeometry (A.test i).path) → Prop)
    (supply : ∀ S₀ δ : ℝ, 0 < δ → ∃ (S : ℝ) (G : ChartGeometryFamily X W σ S δ),
      S₀ ≤ S ∧ keep G.geometry) :
    ∃ (B : ControlledPacketTests F b W σ) (S : ℝ) (G : σ → AngularGeometry (A.test i).path),
      keep G ∧ floor ≤ S ∧ B.threshold = A.threshold ∧
      ∀ e,
        (B.test e).geometry.commonStart = S ∧
        (B.test e).path = (A.test i).path ∧ (B.test e).ordinary.value = (A.test i).ordinary.value ∧
        (B.test e).input = (A.test i).input ∧ ChartTestRooms E (B.test e) ∧
        (B.test e).geometry.epsilon = (G e).epsilon ∧
        (B.test e).geometry.room = (G e).room ∧
        (∀ sign j, HEq ((B.test e).geometry.determination sign j)
          (chartDetermination E (A.test i).path (A.test i).ordinary.value
            X.region X.region_open X.analytic)) ∧
        (∀ sign j z, z ∈ ((B.test e).geometry.room sign j).domain →
          (B.test e).ordinary.value z ∈ E.domain) ∧
        ∀ sign j z, z ∈ ((B.test e).geometry.room sign j).domain → ChartLogRegion (B.test e).path j z := by
  let old := A.test i
  obtain ⟨O₀, ordinaryValue₀, _, _⟩ := X.ordinary W.jetOrder floor
  obtain ⟨O, sameValue, _, _, _, ⟨M, jets⟩, μ, smallJets⟩ := OrdinaryTest.exists_late O₀ floor
  have ordinaryValue : O.value = old.ordinary.value := sameValue.trans ordinaryValue₀
  obtain ⟨backStart, _, backgroundExists⟩ := X.backgrounds W.taylorOrder floor
  choose c cDomain cValue cRef using backgroundExists
  obtain ⟨boxStart, boxWidth, boxPos, box⟩ := X.ordinary_near W.ordinary.larger
    W.ordinary.larger_open (W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ))
  obtain ⟨derivStart, derivWidth, D₀, dPos, dNonneg, derivative⟩ := X.deriv_bounded_near
  let stripWidth := min O.halfWidth (min boxWidth derivWidth)
  have stripWidthPos : 0 < stripWidth := lt_min O.halfWidth_positive (lt_min boxPos dPos)
  let δ := stripWidth / 2
  have δPos : 0 < δ := half_pos stripWidthPos
  have δLe : δ ≤ stripWidth := by dsimp [δ]; linarith
  have δOrd : δ ≤ O.halfWidth := δLe.trans (min_le_left _ _)
  have δBox : δ ≤ boxWidth := δLe.trans ((min_le_right _ _).trans (min_le_left _ _))
  have δDeriv : δ ≤ derivWidth := δLe.trans ((min_le_right _ _).trans (min_le_right _ _))
  let hardFloor := max (max floor old.geometry.commonStart) (max backStart (max old.path.anchor O.start))
  let stripFloor := max boxStart derivStart
  let S₀ := max hardFloor stripFloor + 1
  have headroom : max hardFloor stripFloor < S₀ := by dsimp [S₀]; linarith
  have hardLe : hardFloor ≤ S₀ := (le_max_left _ _).trans headroom.le
  have stripLe : stripFloor ≤ S₀ := (le_max_right _ _).trans headroom.le
  have floorLe : floor ≤ S₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hardLe)
  have oldLe : old.geometry.commonStart ≤ S₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hardLe)
  have bgLe : backStart ≤ S₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hardLe)
  have anchorLe : old.path.anchor ≤ S₀ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hardLe))
  have ordinaryLe : O.start ≤ S₀ := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hardLe))
  have boxLe : boxStart ≤ S₀ := (le_max_left _ _).trans stripLe
  have derivLe : derivStart ≤ S₀ := (le_max_right _ _).trans stripLe
  obtain ⟨S, data, startLe, kept⟩ := supply S₀ δ δPos
  let G := data.geometry
  have common := data.start
  have det := data.determination
  have range := data.range
  have after {e : σ} {sign : Bool} {j : Fin m} {z : ℂ}
      (hz : z ∈ ((G e).room sign j).domain) : S < z.re :=
    (common e) ▸ ((G e).common_start sign j ▸ hz.1)
  have roomWidth {e : σ} {sign : Bool} {j : Fin m} {z : ℂ}
      (hz : z ∈ ((G e).room sign j).domain) : |z.im| < O.halfWidth :=
    (range e sign j z hz).2.trans_le δOrd
  have ordinaryStrip (z : ℂ) (hz : S < z.re) (hw : |z.im| < O.halfWidth) :
      z ∈ O.domain := O.forward_domain z ((ordinaryLe.trans startLe).trans_lt hz) hw
  let t (e : σ) : PacketTest F n b W :=
    { path := old.path, ordinary := O, workingAnchor := S + W.backstep,
      working_anchor_after_tuning := (anchorLe.trans startLe).trans
        (le_add_of_nonneg_right W.backstep_nonnegative),
      geometry := G e, geometry_order := data.order e,
      side_weight_guard := data.weight e,
      join_epsilon_guard := data.angles e,
      full_ordinary_range := fun sign j z hz _ => by
        have late := after hz
        exact ⟨ordinaryStrip z late (roomWidth hz), by
          rw [ordinaryValue]
          exact (box z ((boxLe.trans startLe).trans_lt late) ((range e sign j z hz).2.trans_le δBox)).2⟩,
      backstep_room := by linarith only [ordinaryLe.trans startLe],
      path_backstep := by linarith only [(G e).path_start, common e],
      geometry_backstep := by rw [common e]; ring }
  have chart (e : σ) : ChartTestRooms E (t e) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      change (((G e).determination sign j).background z) l = E.background (O.value z) l
      rw [det e sign j, ordinaryValue]
      rfl
    · intro sign j u hu
      exact data.dimensions e sign j u ((common e) ▸ ((G e).common_start sign j ▸ hu))
    · exact data.buffer_margin e
    · intro sign j hj u hu
      exact data.root_lower e sign j hj u ((common e) ▸ ((G e).common_start sign j ▸ hu))
  have backRange {e : σ} {sign : Bool} {j : Fin m} {z : ℂ}
      (hz : z ∈ ((G e).room sign j).domain) : z ∈ angularRange old.path j X.width backStart :=
    ⟨(bgLe.trans startLe).trans_lt (after hz), (range e sign j z hz).1.2⟩
  have derivativeBound (z : ℂ) (hreal : S < z.re) (him : |z.im| < δ) : ‖deriv O.value z‖ ≤ D₀ := by
    rw [ordinaryValue]
    exact derivative z ((derivLe.trans startLe).trans_lt hreal) (him.trans_le δDeriv)
  have growth : OrdinaryRoomGrowth t A.threshold :=
    OrdinaryRoomGrowth.of_deriv_bound t A.threshold data.bufferBound data.buffer D₀
      (fun e sign j z hz _ _ => derivativeBound z (after hz) (range e sign j z hz).2)
  have drift : OrdinaryRoomDrift t := by
    apply OrdinaryRoomDrift.of_vertical_deriv t D₀
    intro e sign j z hz _ _ r hr
    let z' : ℂ := (z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I
    have sameReal : z'.re = z.re := by simp [z']
    have closer : |z'.im| ≤ |z.im| := by
      have imag : z'.im = r * z.im := by simp [z']
      rw [imag, abs_mul, abs_of_nonneg hr.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 (abs_nonneg z.im)
    have zReal : S < z'.re := by rw [sameReal]; exact after hz
    exact ⟨ordinaryStrip z' zReal (closer.trans_lt (roomWidth hz)),
      derivativeBound z' zReal (closer.trans_lt (range e sign j z hz).2)⟩
  let left := max derivStart O.start
  let usable := min derivWidth O.halfWidth
  let gap := min ((S₀ - left) / 2) (usable / 2)
  have leftPast : left < S₀ := by
    apply max_lt
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt headroom
    · have h : O.start ≤ hardFloor :=
        (le_max_right old.path.anchor O.start).trans ((le_max_right backStart _).trans (le_max_right _ _))
      exact (h.trans (le_max_left _ _)).trans_lt headroom
  have usablePos : 0 < usable := lt_min dPos O.halfWidth_positive
  have gapPos : 0 < gap := lt_min (half_pos (sub_pos.mpr leftPast)) (half_pos usablePos)
  have taylor : OrdinaryDerivativeTaylor (fun e => (t e).ordinary)
      (fun e sign j => ((t e).geometry.room sign j).domain) W.taylorOrder := by
    refine OrdinaryDerivativeTaylor.of_forwardStrip _ _ W.taylorOrder (fun _ => left) usable gapPos dNonneg ?_ ?_
    · intro e z hz thin
      change z ∈ O.domain ∧ ‖deriv O.value z‖ ≤ D₀
      exact ⟨O.forward_domain z ((le_max_right _ _).trans_lt hz) (thin.trans_le (min_le_right _ _)),
        by rw [ordinaryValue]; exact derivative z ((le_max_left _ _).trans_lt hz) (thin.trans_le (min_le_left _ _))⟩
    · intro e sign j z hz
      have h := (range e sign j z hz).2
      change |z.im| < stripWidth / 2 at h
      have short : stripWidth ≤ usable :=
        le_min ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _)
      exact ⟨by linarith only [min_le_left ((S₀ - left) / 2) (usable / 2), leftPast, startLe, after hz],
        by linarith only [min_le_right ((S₀ - left) / 2) (usable / 2), h, short]⟩
  let total : ℝ := ∑ j ∈ Finset.univ, ∑ l ∈ Finset.univ, (c j l).constant
  have totalNonnegative : 0 ≤ total :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => (c j l).constant_positive.le
  have backgroundLe (j l : Fin m) : (c j l).constant ≤ total := by
    calc
      _ ≤ ∑ l' ∈ Finset.univ, (c j l').constant :=
        Finset.single_le_sum (fun l' _ => (c j l').constant_positive.le) (Finset.mem_univ l)
      _ ≤ total :=
        Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun l' _ => (c j' l').constant_positive.le)
          (Finset.mem_univ j)
  let commonBound := 1 + |M| + total + |data.constant|
  have returnNear (U : Set (Space n)) (hU : IsOpen U) (hb : b ∈ U) :
      ∃ s : ℝ, ∀ u, s ≤ u → O.real_reference u ∈ U := by
    let realPart := fun x : ComplexSpace n => fun j => (x j).re
    have continuous : Continuous realPart := continuous_pi fun j =>
      Complex.continuous_re.comp (continuous_apply j)
    have returns : Tendsto (fun u : ℝ => realPart (O.value u)) atTop (𝓝 b) := by
      simpa [realPart, Function.comp_def] using continuous.continuousAt.tendsto.comp O.return_to_germ
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (returns.eventually (hU.mem_nhds hb))
    refine ⟨max (O.start + 1) s, fun u hu => ?_⟩
    have past : O.start < u := by linarith only [(le_max_left (O.start + 1) s).trans hu]
    have domain : (u : ℂ) ∈ O.domain := O.forward_domain u (by simpa using past)
      (by simpa using O.halfWidth_positive)
    have realValue : realPart (O.value u) = O.real_reference u := by
      rw [O.real_agreement u domain]
      funext j
      exact Complex.ofReal_re _
    rw [← realValue]
    exact hs u ((le_max_right _ _).trans hu)
  let B : ControlledPacketTests F b W (σ) := {
    test := t
    ordinary_forward_strip := fun e z hz _ hw => ordinaryStrip z ((common e) ▸ hz) hw
    ordinary_room_width := fun _ _ _ _ hz => roomWidth hz
    startFloor := 0
    start_floor := fun e sign j _ => by
      change old.path.anchor - 0 ≤ ((G e).room sign j).start
      rw [sub_zero, (G e).common_start sign j, common e]
      exact anchorLe.trans startLe
    anchorFloor := -old.path.anchor
    anchor_floor := fun _ => le_of_eq (neg_neg _)
    polylogBound := data.polylogBound
    polylog_bound := data.polylog
    bufferBound := data.bufferBound
    buffer_bound := data.buffer
    free_rules := fun _ => A.free_rules i
    cap_control := by
      intro d e c adj order child run ε pos
      obtain ⟨s, hs⟩ := A.cap_control d e c adj order child run ε pos
      refine ⟨s, fun a u first late => hs i u first ?_⟩
      change S + W.backstep - W.backstep ≤ u at late
      rw [add_sub_cancel_right] at late
      rw [← old.geometry_backstep]
      exact oldLe.trans (startLe.trans late)
    commonBound := commonBound
    commonBound_positive := by dsimp [commonBound]; positivity
    smallJets := fun _ => μ
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := fun _ e he => A.comparisons_diverge i e he
    ordinary_jet_bound := fun _ j a ha u hu _ => (jets j a ha u hu).trans
      ((le_abs_self _).trans (by dsimp [commonBound]; linarith only [totalNonnegative, abs_nonneg data.constant]))
    positive_jet_small := fun _ _ j a ha horder u hu _ _ => smallJets j a ha horder u hu
    backgroundControl := fun _ _ j l => c j l
    background_domain := fun _ _ j l _ hz => cDomain j l (backRange hz.1)
    background_value := by
      intro e sign j l z hz
      change (c j l).value z = ((G e).determination sign j).background z l
      rw [det e sign j]
      exact cValue j l (backRange hz)
    background_reference := fun _ _ j l u => cRef j l u
    background_bound := fun _ _ j l => (backgroundLe j l).trans
      (by dsimp [commonBound]; linarith only [abs_nonneg M, abs_nonneg data.constant])
    geometry_bound := fun e => (data.bound e).trans ((le_abs_self _).trans
      (by dsimp [commonBound]; linarith only [abs_nonneg M, totalNonnegative]))
    geometry_error := data.error
    geometry_error_bound := fun e u hu => by
      change S + W.backstep - W.backstep ≤ u at hu
      rw [add_sub_cancel_right] at hu
      exact data.error_bound e u hu
    individual_return := fun U openU inside _ => returnNear U openU inside
    ordinary_room_growth := growth
    ordinary_room_drift := drift
    ordinary_derivative_taylor := taylor }
  refine ⟨B, S, G, kept, floorLe.trans startLe, rfl, fun e =>
    ⟨common e, rfl, ordinaryValue, ?_, chart e, rfl, rfl,
      fun sign j => heq_of_eq (det e sign j), ?_, data.logs e⟩⟩
  · unfold PacketTest.input
    change (fun z => Fin.append (O.value z) (fun l => Complex.exp (old.path.freeLog z l))) = _
    rw [ordinaryValue]
  · intro sign j z hz
    have inside := (G e).domain_inside sign j hz
    rw [det e sign j] at inside
    change O.value z ∈ E.domain
    rw [ordinaryValue]
    exact inside.2.2

/-- The auxiliary rooms for a range of angles use the same path, ordinary test,
backstep, and all forward controls. Source: `03-separation.tex:91–120,141–147`
and `04-calculus.tex:46–77,128–133`. -/
theorem ChartPathContext.exists_auxiliaryChartTestFamily
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι)
    (X : ChartPathContext E (A.test i).path (A.test i).ordinary.value)
    (oldDet : ∀ sign j, (A.test i).geometry.determination sign j =
      chartDetermination E (A.test i).path (A.test i).ordinary.value X.region X.region_open X.analytic)
    (W : PacketRequest m n k b) (cap : ∀ j, 1 ≤ W.maximumJoinEpsilon j)
    (floor θ : ℝ) (positive : 0 < θ) (half : θ ≤ 1 / 2) :
    ∃ (B : ControlledPacketTests F b W (AuxiliaryChartHalfAngles m θ)) (S : ℝ),
      floor ≤ S ∧ B.threshold = A.threshold ∧
      ∀ e : AuxiliaryChartHalfAngles m θ,
        (B.test e).geometry.commonStart = S ∧
        (B.test e).path = (A.test i).path ∧ (B.test e).ordinary.value = (A.test i).ordinary.value ∧
        (B.test e).input = (A.test i).input ∧ ChartTestRooms E (B.test e) ∧
        (B.test e).geometry.epsilon = (fun j => 2 * e.val j) ∧
        (∀ sign j, HEq ((B.test e).geometry.determination sign j) ((A.test i).geometry.determination sign j)) ∧
        (∀ sign j z, z ∈ ((B.test e).geometry.room sign j).domain →
          (B.test e).ordinary.value z ∈ E.domain) ∧
        ∀ sign j z, z ∈ ((B.test e).geometry.room sign j).domain → ChartLogRegion (B.test e).path j z := by
  let keep (G : AuxiliaryChartHalfAngles m θ → AngularGeometry (A.test i).path) :=
    ∀ e, (G e).epsilon = fun j => 2 * e.val j
  have supply (S₀ δ : ℝ) (positiveWidth : 0 < δ) :
      ∃ (S : ℝ) (G : ChartGeometryFamily X W (AuxiliaryChartHalfAngles m θ) S δ),
        S₀ ≤ S ∧ keep G.geometry := by
    obtain ⟨S, w, Cg, p, ω, startLe, sideLe, geometries⟩ :=
      X.exists_auxiliaryChartGeometryFamily (A.test i).geometry (W.jetOrder + W.taylorOrder)
        S₀ W.minimumSideWeight δ θ positiveWidth positive half
    choose G common det weight power angles geoConst error order polylog buffer dimensions rootLower logs range
      using fun e : AuxiliaryChartHalfAngles m θ => geometries e.val e.property
    refine ⟨S, {
      geometry := G
      constant := Cg
      polylogBound := p
      bufferBound := 8
      error := ω
      start := common
      determination := det
      weight := fun e => (weight e).symm ▸ sideLe
      angles := ?_
      order := fun e => (order e).ge
      bound := fun e => (geoConst e).le
      polylog := fun e => (polylog e).le
      buffer := fun e => (buffer e).le
      error_bound := fun e u _ => by rw [error e]
      dimensions := dimensions
      buffer_margin := ?_
      root_lower := rootLower
      logs := logs
      range := fun e sign j z hz =>
        ⟨⟨(common e) ▸ ((G e).common_start sign j ▸ hz.1), (range e sign j z hz).1.2⟩,
          (range e sign j z hz).2⟩ }, startLe, angles⟩
    · intro e j
      rw [angles e]
      exact (show 2 * e.val j ≤ 1 by linarith [(e.property j).2]).trans (cap j)
    · intro e
      rw [power e, buffer e]
      norm_num
      linarith [(A.test i).geometry.sidePower_upper]
  obtain ⟨B, S, G, kept, le, threshold, controls⟩ :=
    ChartPathContext.exists_chartTestFamily_of_geometry A i X W floor keep supply
  refine ⟨B, S, le, threshold, fun e => ?_⟩
  obtain ⟨start, path, value, input, chart, epsilon, _, det, range, logs⟩ := controls e
  exact ⟨start, path, value, input, chart, epsilon.trans (kept e),
    fun sign j => (det sign j).trans (heq_of_eq (oldDet sign j).symm), range, logs⟩

/-- At a later common start the original contours carry the ordinary and
background controls of another finite request. The ordinary function and the
free path are the ones already selected. Source: `03-separation.tex:91–112,141–147`
and `04-calculus.tex:46–77,751–817`. -/
theorem ChartPathContext.exists_retainedChartTest
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι)
    (X : ChartPathContext E (A.test i).path (A.test i).ordinary.value)
    (oldDet : ∀ sign j, (A.test i).geometry.determination sign j =
      chartDetermination E (A.test i).path (A.test i).ordinary.value X.region X.region_open X.analytic)
    (oldChart : ChartTestRooms E (A.test i))
    (oldLogs : ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      ChartLogRegion (A.test i).path j z)
    (roomHeight : ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      |z.im| < X.width / (A.test i).path.rate j z.re)
    (W : PacketRequest m n k b) (side : W.minimumSideWeight ≤ (A.test i).geometry.sideWeight)
    (angles : ∀ j, (A.test i).geometry.epsilon j ≤ W.maximumJoinEpsilon j)
    (order : W.jetOrder + W.taylorOrder ≤ (A.test i).geometry.jetOrder) (floor : ℝ) :
    ∃ (B : ControlledPacketTests F b W Unit) (S : ℝ),
      floor ≤ S ∧ B.threshold = A.threshold ∧
      (B.test ()).geometry.commonStart = S ∧
      (B.test ()).path = (A.test i).path ∧ (B.test ()).ordinary.value = (A.test i).ordinary.value ∧
      (B.test ()).input = (A.test i).input ∧ ChartTestRooms E (B.test ()) ∧
      (B.test ()).geometry.epsilon = (A.test i).geometry.epsilon ∧
      (∀ sign j,
        ((B.test ()).geometry.room sign j).good = ((A.test i).geometry.room sign j).good ∧
        ((B.test ()).geometry.room sign j).side = ((A.test i).geometry.room sign j).side) ∧
      (∀ sign j, HEq ((B.test ()).geometry.determination sign j) ((A.test i).geometry.determination sign j)) ∧
      (∀ sign j z, z ∈ ((B.test ()).geometry.room sign j).domain →
        (B.test ()).ordinary.value z ∈ E.domain) ∧
      ∀ sign j z, z ∈ ((B.test ()).geometry.room sign j).domain → ChartLogRegion (B.test ()).path j z := by
  let old := A.test i
  let keep (G : Unit → AngularGeometry old.path) :=
    (G ()).epsilon = old.geometry.epsilon ∧
    ∀ sign j, ((G ()).room sign j).good = (old.geometry.room sign j).good ∧
      ((G ()).room sign j).side = (old.geometry.room sign j).side
  have supply (S₀ δ : ℝ) (positiveWidth : 0 < δ) :
      ∃ (S : ℝ) (G : ChartGeometryFamily X W Unit S δ), S₀ ≤ S ∧ keep G.geometry := by
    have narrow : ∀ᶠ u in atTop, ∀ j, old.geometry.constant / δ < old.path.rate j u :=
      eventually_all.mpr fun j => (old.geometry.rate_diverges j).eventually (eventually_gt_atTop _)
    obtain ⟨U, hU⟩ := eventually_atTop.mp narrow
    let S := max S₀ (max old.geometry.commonStart U)
    have early : old.geometry.commonStart ≤ S := (le_max_left _ _).trans (le_max_right _ _)
    have later (u : ℝ) (h : S < u) : old.geometry.commonStart < u := early.trans_lt h
    obtain ⟨G, start, det, _, weight, power, epsilon, constant, error, jet, polylog, buffer,
      rooms, domain, _, _⟩ :=
      Hilbert16.PackageProofs.RetainedContours.restrictedGeometry_exists F old.path old.geometry S early
    have width (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (G.room sign j).domain) :
        z ∈ angularRange old.path j X.width S ∧ |z.im| < δ := by
      rw [domain] at hz
      have past : S < z.re := hz.2
      have rate := hU z.re ((le_max_right _ _).trans ((le_max_right _ _).trans past.le)) j
      have positiveRate : 0 < old.path.rate j z.re :=
        (div_pos old.geometry.constant_positive positiveWidth).trans rate
      have angular := old.geometry.angular_width sign j z hz.1
      refine ⟨⟨past, roomHeight sign j z hz.1⟩, angular.trans_lt ?_⟩
      have bound := (div_lt_iff₀ positiveWidth).mp rate
      rw [mul_comm] at bound
      exact (div_lt_iff₀ positiveRate).mpr bound
    refine ⟨S, {
      geometry := fun _ => G
      constant := old.geometry.constant
      polylogBound := old.geometry.polylogPower
      bufferBound := old.geometry.bufferPower
      error := old.geometry.error
      start := fun _ => start
      determination := fun _ sign j => by rw [det]; exact oldDet sign j
      weight := fun _ => weight.symm ▸ side
      angles := fun _ j => by rw [epsilon]; exact angles j
      order := fun _ => jet.symm ▸ order
      bound := fun _ => constant.le
      polylog := fun _ => polylog.le
      buffer := fun _ => buffer.le
      error_bound := fun _ u _ => by rw [error]
      dimensions := ?_
      buffer_margin := fun _ => by rw [power, buffer]; exact oldChart.2.2.1
      root_lower := ?_
      logs := fun _ sign j z hz => oldLogs sign j z (by rw [domain] at hz; exact hz.1)
      range := fun _ => width }, le_max_left _ _, epsilon, ?_⟩
    · intro _ sign j u h
      obtain ⟨_, _, _, side, upper, _, width⟩ := rooms sign j
      rw [side, upper, width, constant, buffer]
      exact oldChart.2.1 sign j u ((old.geometry.common_start sign j).symm ▸ later u h)
    · intro _ sign j root u h
      rw [(rooms sign j).2.1]
      exact oldChart.2.2.2 sign j root u ((old.geometry.common_start sign j).symm ▸ later u h)
    · exact fun sign j => ⟨(rooms sign j).2.2.1, (rooms sign j).2.2.2.1⟩
  obtain ⟨B, S, G, kept, late, threshold, controls⟩ :=
    ChartPathContext.exists_chartTestFamily_of_geometry A i X W floor keep supply
  obtain ⟨start, path, value, input, chart, epsilon, rooms, det, range, logs⟩ := controls ()
  exact ⟨B, S, late, threshold, start, path, value, input, chart, epsilon.trans kept.1,
    fun sign j => by rw [rooms]; exact kept.2 sign j,
    fun sign j => (det sign j).trans (heq_of_eq (oldDet sign j).symm), range, logs⟩

#print axioms ChartPathContext.exists_auxiliaryChartTestFamily
#print axioms ChartPathContext.exists_retainedChartTest

end Hilbert16.OneRateLayers.PathSupply
