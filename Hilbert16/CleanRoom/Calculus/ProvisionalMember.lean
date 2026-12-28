import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BandEstimates
import Hilbert16.CleanRoom.Calculus.CloseBandsSupply
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.CurveColumns
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.PreparedNativeContourThresholds
import Hilbert16.CleanRoom.Calculus.PreparedNumericalSlack
import Hilbert16.CleanRoom.Calculus.RegularNesting
import Hilbert16.CleanRoom.Calculus.SideChartCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TunedFreePath
/-! # A provisional test over a member

The real backgrounds of a chart along a strip test, with bounded jets beyond a column, give a path over the free
logarithms of a tuned member. Its Taylor determination has regular columns, two nested geometries, and the chart cut
of the wider one is the geometry of a test over the strip test. All constants and one threshold are chosen before the
member.
Source: `02-flags.tex:289–364,581–697,729–835`; `03-separation.tex:114–147`; `04-calculus.tex:46–77,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {b₁ : Space n₁}
  {C₀ : PacketCore Tag F n₀ b₀} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}

/-- A provisional test over a member: the curve path of a real background, its regular columns from a start, the two
nested geometries of its Taylor determination from a later start, and the chart cut of the wider one, whose rooms
are thin. Source: `02-flags.tex:289–364,581–697`; `03-separation.tex:114–147`; `04-calculus.tex:795–855`. -/
structure ProvisionalMember (c : ContourSettings m) (R : PacketRequest m n k b) (old : FreePath F)
    (rules : FollowsFreeRules old) (O : OrdinaryTest n b R.jetOrder) (g : ℝ → Space m) (smooth : ContDiff ℝ ∞ g)
    (N : ℕ) (e M p₂ p₁ thin : ℝ) (error : VanishingModulus) (lower time : ℝ) where
  start : ℝ
  columns : RegularColumns c (curvePath old rules g smooth) (curveDetermination old rules g smooth N) N start e
    ((N + 1) * M) 1
  columns_error : columns.contourError = error
  columns_from : ∀ s', start ≤ s' → RegularColumns c (curvePath old rules g smooth)
    (curveDetermination old rules g smooth N) N s' e ((N + 1) * M) 1
  columns_from_error : ∀ s' (h : start ≤ s'), (columns_from s' h).contourError = error
  wide : AngularGeometry (curvePath old rules g smooth)
  narrow : AngularGeometry (curvePath old rules g smooth)
  cut : AngularGeometry (curvePath old rules g smooth)
  lower_lt : lower < start
  start_lt : start < wide.commonStart
  before : wide.commonStart < time
  narrow_start : narrow.commonStart = wide.commonStart
  wide_determination : wide.determination = fun _ _ => curveDetermination old rules g smooth N
  narrow_determination : narrow.determination = fun _ _ => curveDetermination old rules g smooth N
  wide_weight : wide.sideWeight = c.weight
  wide_power : wide.sidePower = p₁
  wide_join : wide.epsilon = fun j => 4 * c.join j
  wide_error : wide.error = error
  narrow_weight : narrow.sideWeight = c.weight
  narrow_power : narrow.sidePower = p₂
  narrow_join : narrow.epsilon = fun j => 2 * c.join j
  narrow_error : narrow.error = error
  wide_order : wide.jetOrder = N
  wide_buffer : wide.bufferPower = 8
  wide_constant : wide.constant = c.constant + 4 + 100
  wide_polylog : wide.polylogPower = c.polylog
  narrow_order : narrow.jetOrder = N
  narrow_buffer : narrow.bufferPower = 8
  narrow_constant : narrow.constant = c.constant + 4 + 100
  narrow_polylog : narrow.polylogPower = c.polylog
  nested : ∀ u, wide.commonStart < u → ∀ sign j,
    (narrow.room sign j).side u + 2 * (narrow.room sign j).sideWidth u ≤ (wide.room sign j).side u ∧
      (wide.room sign j).good u + (narrow.room sign j).collarWidth u ≤ (narrow.room sign j).good u
  large : ∀ u, wide.commonStart < u → ∀ l, sideFloor m c.weight c.power p₂ ≤
    (curvePath old rules g smooth).referenceLog l u
  cut_start : cut.commonStart = wide.commonStart
  cut_determination : cut.determination = wide.determination
  cut_weight : cut.sideWeight = c.weight
  cut_power : cut.sidePower = p₁
  cut_join : cut.epsilon = fun j => 4 * c.join j
  cut_constant : cut.constant = c.constant + 4 + 100
  cut_error : cut.error = error
  cut_order : cut.jetOrder = N
  cut_polylog : cut.polylogPower = c.polylog
  cut_buffer : cut.bufferPower = 8
  cut_rooms : ∀ sign j, (cut.room sign j).good = (wide.room sign j).good ∧
    (cut.room sign j).domain ⊆ (wide.room sign j).domain
  cut_angular : ∀ sign j u, cut.commonStart < u →
    (cut.room sign j).upper u ≤ (cut.room sign j).side u + 2 * (cut.room sign j).sideWidth u ∧
      (cut.room sign j).sideWidth u ≤
        2 / (cut.constant * (curvePath old rules g smooth).rate j u *
          (1 + (curvePath old rules g smooth).referenceLog j u) ^ cut.bufferPower)
  cut_first : ∀ sign (j : Fin m), j.val = 0 → ∀ u, cut.commonStart < u →
    -(1 / (curvePath old rules g smooth).rate j u) ≤ (cut.room sign j).lower u
  cut_contours : ∀ sign j, (cut.room sign j).side = (wide.room sign j).side ∧
    (cut.room sign j).collarWidth = (wide.room sign j).collarWidth
  cut_lower : ∀ sign j u, (cut.room sign j).lower u = max ((wide.room sign j).lower u)
    (if j.val = 0 then -(1 / max ((curvePath old rules g smooth).rate j u) (1 / wide.constant))
      else (wide.room sign j).lower u)
  wide_first : ∀ sign (j : Fin m), j.val = 0 → ∀ u, wide.commonStart < u →
    (wide.room sign j).lower u = -((wide.room sign j).good u / 4)
  goods : ∀ u, wide.commonStart < u → ∀ sign j, 1 / (curvePath old rules g smooth).rate j u ≤ (wide.room sign j).good u ∧
    1 / (curvePath old rules g smooth).rate j u ≤ (narrow.room sign j).good u
  thin_rooms : ∀ sign j z, z ∈ (wide.room sign j).domain → |z.im| < thin
  anchor_le : old.anchor ≤ wide.commonStart + R.backstep
  order_le : R.jetOrder + R.taylorOrder ≤ N
  weight_le : R.minimumSideWeight ≤ c.weight
  join_le : ∀ j, 4 * c.join j ≤ R.maximumJoinEpsilon j
  ordinary_range : ∀ z, |z.im| < thin → z ∈ O.domain ∧ O.value z ∈ R.ordinary.larger
  ordinary_start : O.start ≤ wide.commonStart
  path_start : old.start ≤ wide.commonStart

namespace ProvisionalMember

variable {c : ContourSettings m} {R : PacketRequest m n k b} {old : FreePath F} {rules : FollowsFreeRules old}
  {O : OrdinaryTest n b R.jetOrder} {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g} {N : ℕ} {e M p₂ p₁ thin : ℝ}
  {error : VanishingModulus} {lower time : ℝ}

/-- The test of a provisional member, in the chart cut of its wider geometry. -/
def test (P : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time) : PacketTest F n b R where
  path := curvePath old rules g smooth
  ordinary := O
  workingAnchor := P.wide.commonStart + R.backstep
  working_anchor_after_tuning := P.anchor_le
  geometry := P.cut
  geometry_order := by rw [P.cut_order]; exact P.order_le
  side_weight_guard := by rw [P.cut_weight]; exact P.weight_le
  join_epsilon_guard := fun j => by rw [P.cut_join]; exact P.join_le j
  full_ordinary_range := fun sign j z hz _ =>
    P.ordinary_range z (P.thin_rooms sign j z ((P.cut_rooms sign j).2 hz))
  backstep_room := by rw [add_sub_cancel_right]; exact P.ordinary_start
  path_backstep := by rw [add_sub_cancel_right]; exact P.path_start
  geometry_backstep := by rw [add_sub_cancel_right]; exact P.cut_start

theorem test_path (P : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time) :
    P.test.path = curvePath old rules g smooth := rfl

theorem test_geometry (P : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time) :
    P.test.geometry = P.cut := rfl

theorem test_ordinary (P : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time) :
    P.test.ordinary = O := rfl

end ProvisionalMember

/-- One threshold and the constants of the contour settings serve the provisional tests over all members of a tuned
family, for every real background with bounded jets beyond a column and every strip test into the box of the request.
Source: `02-flags.tex:289–364,581–697,729–835`; `03-separation.tex:114–147`; `04-calculus.tex:46–77,795–855`. -/
theorem controlledFamily_provisionalMembers (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (R : PacketRequest m n k b)
    (second : 2 ≤ R₁.jetOrder) (tuned : ∀ a, TunedFreeRules (A.test a).path)
    {N : ℕ} (one : 1 ≤ N) (orders : max N 2 ≤ R₁.jetOrder + R₁.taylorOrder) (deep : R.jetOrder + R.taylorOrder ≤ N)
    {M e : ℝ} (hM : 0 < M) (e0 : 0 ≤ e)
    {weight least basePower p₂ p₁ : ℝ} {join : Fin m → ℝ}
    (weightLarge : 2 ≤ weight) (requested : R.minimumSideWeight ≤ weight)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight)
    (baseLower : 2 ≤ basePower) (lower₂ : basePower < p₂) (lower₁ : p₂ < p₁) (top : p₁ ≤ 4)
    (least0 : 0 < least) (leastSmall : least ≤ 1 / 2)
    (joins : ∀ j, least ≤ join j ∧ 16 * join j * least ≤ 1) (ceiling : ∀ j, 4 * join j ≤ R.maximumJoinEpsilon j)
    {width : ℝ} (positive : 0 < width) :
    ∃ (H : RateThreshold m) (c : ContourSettings m) (error : VanishingModulus) (thin : ℝ),
      CommonFar A H ∧ c.weight = weight ∧ c.power = basePower ∧ c.join = join ∧ c.least = least ∧
      0 < thin ∧ thin ≤ 1 ∧ thin ≤ width / 2 ∧
      ∀ a (time lower : ℝ) (g : ℝ → Space m) (smooth : ContDiff ℝ ∞ g) (O : OrdinaryTest n b R.jetOrder),
        H.Ready (A.test a).path time → lower < time → (A.test a).workingAnchor - R₁.backstep ≤ lower →
        (A.test a).path.anchor - R.backstep ≤ lower →
        (∀ t, lower < t → ∀ l r, r ≤ N + 1 → |iteratedDeriv r (fun u => g u l) t| ≤ M) →
        O.domain = interpolationStrip width → MapsTo O.value (interpolationStrip width) R.ordinary.larger →
        O.start ≤ lower →
        Nonempty (ProvisionalMember c R (A.test a).path (A.free_rules a) O g smooth N e M p₂ p₁ thin error lower
          time) := by
  classical
  have weight0 : 0 < weight := by linarith
  obtain ⟨Hc, clock, constant, power, error, commonC, constPos, columns⟩ :=
    controlledFamily_curveColumns anchors A second tuned hM one orders e0 weight0 least0
  let c : ContourSettings m := {
    constant := constant
    polylog := power
    weight := weight
    power := basePower
    join := join
    least := least
    weight_large := weightLarge
    power_lower := baseLower
    power_upper := (lower₂.trans lower₁).le.trans top
    least_positive := least0
    least_small := leastSmall
    joins := fun j => ⟨(joins j).1, by
      have h := (joins j).2
      have jl : 0 ≤ join j * least := mul_nonneg (least0.le.trans (joins j).1) least0.le
      linarith⟩ }
  let thin := min 1 (width / 2)
  have thin0 : 0 < thin := lt_min one_pos (half_pos positive)
  let K := constant + 4 + 100
  have K0 : 0 < K := by dsimp only [K]; linarith
  let thinLevel := K ^ 2 / thin + 1
  let big := max (sideFloor m weight p₂ p₁) (max (sideFloor m weight basePower p₂) thinLevel)
  obtain ⟨Hn, gapMod, commonN, numerical⟩ :=
    controlledFamily_preparedContourThresholds anchors A hM (le_refl (0 : ℝ)) power big
  obtain ⟨Hl, commonL, late⟩ := controlledFamily_lateFloors A (Real.exp clock + 1) one_pos
  obtain ⟨Hs, commonS, slack⟩ := (commonC.append commonN).ready_with_left_slack
  refine ⟨⟨Hs.comparisons ++ Hl.comparisons⟩, c, error, thin, commonS.append commonL, rfl, rfl, rfl, rfl, thin0,
    min_le_left _ _, min_le_right _ _, ?_⟩
  intro a time lower g smooth O ready before afterOld anchorLow jets oDomain oRange afterO
  obtain ⟨readySlack, readyLate⟩ := (RateThreshold.ready_append Hs Hl).mp ready
  have past : (A.test a).workingAnchor - R₁.backstep < time := afterOld.trans_lt before
  have oldStarted : (A.test a).path.start < time := (A.test a).path_backstep.trans_lt past
  have clockBefore : clock < time := by
    have h := ((late a time oldStarted readyLate).2.1 (A.test a).path.smallestNode).1
    rw [(A.test a).path.smallest_log time oldStarted] at h
    exact Real.exp_lt_exp.mp (by linarith)
  obtain ⟨s₀, cutS, lowS, sBefore, run⟩ := slack a (max lower clock) time past (max_lt before clockBefore) readySlack
  let s := (s₀ + time) / 2
  have s₀s : s₀ < s := by dsimp only [s]; linarith
  have sz : s < time := by dsimp only [s]; linarith
  have lowS₀ : lower < s₀ := (le_max_left _ _).trans_lt lowS
  have clockS₀ : clock < s₀ := (le_max_right _ _).trans_lt lowS
  have both (u : ℝ) (pastU : s₀ ≤ u) := (RateThreshold.ready_append Hc Hn).mp (run u pastU)
  obtain ⟨X, Xerr⟩ := columns c rfl rfl rfl rfl a g smooth s₀
    (fun t pastT l r small => jets t (lowS₀.trans pastT) l r small) cutS.le clockS₀.le
    (fun u pastU => (both u pastU.le).1)
  have later (s' : ℝ) (h : s₀ ≤ s') : ∃ X' : RegularColumns c (curvePath (A.test a).path (A.free_rules a) g smooth)
      (curveDetermination (A.test a).path (A.free_rules a) g smooth N) N s' e ((N + 1) * M) 1,
      X'.contourError = error :=
    columns c rfl rfl rfl rfl a g smooth s'
      (fun t pastT l r small => jets t (lowS₀.trans (lt_of_le_of_lt h pastT)) l r small) (cutS.le.trans h)
      (clockS₀.le.trans h) (fun u pastU => (both u (h.trans pastU.le)).1)
  have bounded (t : ℝ) (pastT : lower < t) (l : Fin m) :
      |(curvePath (A.test a).path (A.free_rules a) g smooth).referenceBackground t l| ≤ M ∧
        |deriv (fun u => (curvePath (A.test a).path (A.free_rules a) g smooth).referenceBackground u l) t| ≤ M := by
    have h₀ := jets t pastT l 0 (Nat.zero_le _)
    have h₁ := jets t pastT l 1 (by omega)
    rw [iteratedDeriv_zero] at h₀
    rw [iteratedDeriv_one] at h₁
    exact ⟨h₀, h₁⟩
  have numbers (u : ℝ) (pastU : s₀ < u) :=
    numerical a (curvePath (A.test a).path (A.free_rules a) g smooth) u (cutS.trans pastU) (both u pastU.le).2
      ((A.test a).path_backstep.trans_lt (cutS.trans pastU)) rfl (bounded u (lowS₀.trans pastU))
  have pathStart : (curvePath (A.test a).path (A.free_rules a) g smooth).start ≤ s₀ :=
    (A.test a).path_backstep.trans cutS.le
  obtain ⟨G, G₂, commonG, common₂, detG, det₂, weightG, powerG, joinG, errorG, weight₂, power₂, join₂, error₂,
    jetG, bufferG, constantG, polylogG, jet₂, buffer₂, constant₂, polylog₂, nested, firstG, goodsG⟩ := X.exists_nestedGeometries e0 pathStart dominance lower₂ lower₁ top
      (fun j => (joins j).2) s₀s (fun u pastU l => (le_max_left _ _).trans ((numbers u (s₀s.trans pastU)).1 l).1)
  obtain ⟨G', cutStart, cutDet, cutWeight, cutPower, cutEps, cutConst, cutErr, cutJet, cutPoly, cutBuffer, cutRooms,
    cutAngular, cutFirst, cutContours, cutLower⟩ := exists_sideChartCut G
  have thinRooms (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (G.room sign j).domain) : |z.im| < thin := by
    have started : (G.room sign j).start < z.re := hz.1
    have past' : s < z.re := by rw [G.common_start, commonG] at started; exact started
    have wide := G.angular_width sign j z hz
    have rates := (G.real_rate_bounds sign j j z.re started).1
    have level := ((numbers z.re (s₀s.trans past')).1 j).1
    rw [constantG] at wide rates
    change |z.im| ≤ K / _ at wide
    change _ / K ≤ _ at rates
    have levelThin : thinLevel ≤ (curvePath (A.test a).path (A.free_rules a) g smooth).referenceLog j z.re :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans level
    set f := (curvePath (A.test a).path (A.free_rules a) g smooth).referenceLog j z.re with hf
    set r := (curvePath (A.test a).path (A.free_rules a) g smooth).rate j z.re with hr
    have quotient : K ^ 2 / thin < f := by change K ^ 2 / thin + 1 ≤ f at levelThin; linarith
    have fpos : 0 < f := lt_of_le_of_lt (div_nonneg (sq_nonneg K) thin0.le) quotient
    have rpos : 0 < r := lt_of_lt_of_le (div_pos fpos K0) rates
    have cross : K ^ 2 < f * thin := (div_lt_iff₀ thin0).mp quotient
    calc |z.im| ≤ K / r := wide
      _ ≤ K / (f / K) := div_le_div_of_nonneg_left K0.le (div_pos fpos K0) rates
      _ = K ^ 2 / f := by rw [div_div_eq_mul_div, sq]
      _ < thin := by rw [div_lt_iff₀ fpos]; linarith
  have anchorLe : (A.test a).path.anchor ≤ G.commonStart + R.backstep := by
    have tuning := (A.test a).working_anchor_after_tuning
    rw [commonG]
    linarith
  exact ⟨{
    start := s₀
    columns := X
    columns_error := Xerr
    columns_from := fun s' h => (later s' h).choose
    columns_from_error := fun s' h => (later s' h).choose_spec
    wide := G
    narrow := G₂
    cut := G'
    lower_lt := lowS₀
    start_lt := by rw [commonG]; exact s₀s
    before := by rw [commonG]; exact sz
    narrow_start := common₂.trans commonG.symm
    wide_determination := detG
    narrow_determination := det₂
    wide_weight := weightG
    wide_power := powerG
    wide_join := joinG
    wide_error := errorG.trans Xerr
    narrow_weight := weight₂
    narrow_power := power₂
    narrow_join := join₂
    narrow_error := error₂.trans Xerr
    wide_order := jetG
    wide_buffer := bufferG
    wide_constant := constantG
    wide_polylog := polylogG
    narrow_order := jet₂
    narrow_buffer := buffer₂
    narrow_constant := constant₂
    narrow_polylog := polylog₂
    nested := fun u hu => nested u (by rw [commonG] at hu; exact hu)
    large := fun u hu l => ((le_max_left _ _).trans (le_max_right _ _)).trans
      ((numbers u (s₀s.trans (by rw [commonG] at hu; exact hu))).1 l).1
    cut_start := cutStart
    cut_determination := cutDet
    cut_weight := cutWeight.trans weightG
    cut_power := cutPower.trans powerG
    cut_join := cutEps.trans joinG
    cut_constant := cutConst.trans constantG
    cut_error := cutErr.trans (errorG.trans Xerr)
    cut_order := cutJet.trans jetG
    cut_polylog := cutPoly.trans polylogG
    cut_buffer := by rw [cutBuffer, bufferG]; rfl
    cut_rooms := cutRooms
    cut_angular := cutAngular
    cut_first := cutFirst
    cut_contours := cutContours
    cut_lower := cutLower
    wide_first := fun sign j hj u hu => firstG u (by rw [commonG] at hu; exact hu) sign j hj
    goods := fun u hu sign j => goodsG u (by rw [commonG] at hu; exact hu) sign j
    thin_rooms := thinRooms
    anchor_le := anchorLe
    order_le := deep
    weight_le := requested
    join_le := ceiling
    ordinary_range := fun z hz => by
      have inStrip : z ∈ interpolationStrip width := by
        change |z.im| < width
        have := min_le_right (1 : ℝ) (width / 2)
        linarith
      exact ⟨oDomain ▸ inStrip, oRange inStrip⟩
    ordinary_start := by rw [commonG]; linarith
    path_start := by
      rw [commonG]
      have := (A.test a).path_backstep
      linarith }⟩

#print axioms controlledFamily_provisionalMembers

end Hilbert16.CleanRoom
