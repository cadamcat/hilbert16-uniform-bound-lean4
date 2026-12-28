import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftSubRooms
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthSubRooms
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.RawBoundsAssembly
/-!
# Anchored safe responses of a raw jet through chart rooms

The raw bounds of a chart raw jet hold on families whose tests carry the chart rooms of the
chart extension (chart backgrounds in the band determinations and the room ends). A response
narrows any controlled family of a plan to such rooms beyond its coverage threshold, keeping
paths, inputs and anchors, and re-evaluates it there, so the raw bounds give safe responses on
every column.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/- Route. Every member is recut to chart rooms with the same path, inputs and anchor (room ends within
twice the side width, side widths at the minimal polynomial size, the first band not below `-1/Λ₀`); the
band backgrounds are the chart backgrounds by the seed evaluation, so the recut family carries the chart
rooms of `E` and still covers the plan's comparisons. The seed is transported to it and re-evaluated by
`exists_chartReevaluation` (this uses the cutoff regularity of the raw jet); the raw bounds on every
column give a same-family safe response of the recut family (`sameFamilyResponse_of_rawBounds`), which is
an anchored response of the original family. The coverage of far rooms is not used. -/

/-! ## Chart rooms of a controlled family

The band backgrounds of a test that carries an evaluation of the chart core are the chart
backgrounds at its ordinary values, and every angular geometry has a cut whose rooms end within
twice their side width above the side, with the first band reaching below the real ray only
within angular height `1/Λ₀`. Both preserve the contours, the determinations and the paths, so a
test can be recut without changing its inputs. -/

/-- The ordinary part of a test input is the ordinary value. -/
private lemma complexOrdinaryPart_input {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (z : ℂ) : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

/-- The background packets of the chart core take the chart background values. -/
private lemma toCore_background_value (J : FlagRawJet A word array E) (hm : 0 < m)
    (sign : Bool) (j l : Fin m) (r : FlagLift F) (x : ComplexSpace (n + k)) :
    ((J.toCore hm).background sign j l).value r x = E.background (complexOrdinaryPart x) l := by
  show (if ((0 : Space j.val) = 0) then E.background (complexOrdinaryPart x) l else 0) = _
  simp

/-- The band backgrounds of a test carrying an evaluation of the chart core are the chart
backgrounds at the test's ordinary values. -/
private lemma chartTestRooms_background {J : FlagRawJet A word array E} {hm : 0 < m}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (J.toCore hm) T) :
    ∀ sign j z, z ∈ (T.geometry.room sign j).domain → ∀ l,
      (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l := by
  intro sign j z hz l
  obtain ⟨W, r, hW, hzW, -, hrep⟩ := (Ev.background sign j l).locally_represented z hz
  rw [← Ev.background_identity sign j l z hz, (hrep z ⟨hzW, hz⟩).2 []]
  exact toCore_background_value J hm sign j l r (T.input z) |>.trans
    (congrArg (fun w => E.background w l) (complexOrdinaryPart_input T z))

/-- The rate of a free path is continuous. -/
private lemma continuous_rate {F : FlagSignature m k} (P : FreePath F) (i : Fin m) :
    Continuous (P.rate i) :=
  ContDiff.continuous_deriv (P.referenceLog_smooth i) (by simp)

/-- A band room with its lower boundary raised to `lo`, its side width reduced to `w`, and its
top cut at twice `w` above the side. -/
private theorem bandRoom_cut {sign : Bool} (B : BandRoom sign) (w lo : ℝ → ℝ)
    (hw : Continuous w) (hlo : Continuous lo) (hwpos : ∀ u, B.start < u → 0 < w u)
    (hwle : ∀ u, B.start < u → w u ≤ B.sideWidth u)
    (hlolt : ∀ u, B.start < u → lo u < B.good u - B.collarWidth u) :
    ∃ B' : BandRoom sign, B'.start = B.start ∧ B'.lower = (fun u => max (B.lower u) (lo u)) ∧
      B'.good = B.good ∧ B'.side = B.side ∧
      B'.upper = (fun u => min (B.upper u) (B.side u + 2 * w u)) ∧
      B'.collarWidth = B.collarWidth ∧ B'.sideWidth = w := by
  let B' : BandRoom sign := {
    B with
    lower := fun u => max (B.lower u) (lo u)
    upper := fun u => min (B.upper u) (B.side u + 2 * w u)
    sideWidth := w
    continuous_lower := B.continuous_lower.max hlo
    continuous_upper := B.continuous_upper.min
      (B.continuous_side.add (continuous_const.mul hw))
    side_positive := hwpos
    ordered := by
      intro u hu
      have hB := B.ordered u hu
      have hwle' := hwle u hu
      have hlolt' := hlolt u hu
      constructor
      · exact max_lt hB.1 hlolt'
      constructor
      · have hside : B.side u - B.sideWidth u ≤ B.side u - w u := by
          linarith
        exact hB.2.1.trans_le hside
      · apply lt_min
        · have hside : B.side u + w u ≤ B.side u + B.sideWidth u := by
            linarith
          exact lt_of_le_of_lt hside hB.2.2
        · have hwpos' := hwpos u hu
          linarith
  }
  exact ⟨B', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An angular geometry rebuilt on rooms that keep the contours and collar widths, end within
twice their side width, and shrink on the left and at the top. -/
private theorem angularGeometry_of_rooms {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (R : (sign : Bool) → Fin m → BandRoom sign)
    (bp : ℕ) (hbp : G.bufferPower ≤ bp)
    (hstart : ∀ sign j, (R sign j).start = G.commonStart)
    (hgood : ∀ sign j, (R sign j).good = (G.room sign j).good)
    (hside : ∀ sign j, (R sign j).side = (G.room sign j).side)
    (hcollar : ∀ sign j, (R sign j).collarWidth = (G.room sign j).collarWidth)
    (hdom : ∀ sign j, (R sign j).domain ⊆ (G.room sign j).domain)
    (hsw : ∀ sign j u, G.commonStart < u →
      (R sign j).sideWidth u ≤ (G.room sign j).sideWidth u)
    (hswl : ∀ sign j u, G.commonStart < u →
      1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤ (R sign j).sideWidth u)
    (hentering : ∀ sign (j : Fin m) (h : 0 < j.val) u, G.commonStart < u →
      (R sign j).lower u =
        (R sign ⟨j.val - 1, by omega⟩).good u -
          (R sign ⟨j.val - 1, by omega⟩).collarWidth u)
    (hentering_overlap : ∀ (sign : Bool) (j : Fin m) (h : 0 < j.val),
      (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain)
    (hfringe_overlap : ∀ (sign : Bool) (j : Fin m) (h : j.val + 1 < m),
      (R sign j).fringe ⊆ (R sign ⟨j.val + 1, h⟩).domain)
    (hroot : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → (u : ℂ) ∈ (R sign j).domain)
    (hfirst : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → -(R sign j).lower u ≤ (R (!sign) j).good u) :
    ∃ G' : AngularGeometry P, G'.room = R ∧
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideDefining = G.sideDefining ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = bp := by
  have hroomStart : ∀ sign j u, (R sign j).start < u → (G.room sign j).start < u := by
    intro sign j u hu
    rw [G.common_start sign j]
    rw [hstart sign j] at hu
    exact hu
  have hcollarSub : ∀ sign j, (R sign j).collar ⊆ (G.room sign j).collar := by
    intro sign j z hz
    rcases hz with ⟨hzdom, hclose⟩
    refine ⟨hdom sign j hzdom, ?_⟩
    simpa only [hgood sign j, hcollar sign j] using hclose
  have hfringeSub : ∀ sign j, (R sign j).fringe ⊆ (G.room sign j).fringe := by
    intro sign j z hz
    rcases hz with ⟨hzdom, ⟨hbelowGood, hbelowSide⟩⟩
    refine ⟨hdom sign j hzdom, ?_⟩
    exact ⟨by simpa only [hgood sign j, hcollar sign j] using hbelowGood,
      by simpa only [hside sign j] using hbelowSide⟩
  let G' : AngularGeometry P := {
    G with
    room := R
    common_start := hstart
    domain_inside := fun sign j z hz => G.domain_inside sign j (hdom sign j hz)
    path_domain := fun sign j z hz => G.path_domain sign j (hdom sign j hz)
    bufferPower := bp
    reference_positive := fun sign j i u hu =>
      G.reference_positive sign j i u (hroomStart sign j u hu)
    real_rate_bounds := fun sign j i u hu =>
      G.real_rate_bounds sign j i u (hroomStart sign j u hu)
    real_rate_order := fun sign j i l u hu hil =>
      G.real_rate_order sign j i l u (hroomStart sign j u hu) hil
    real_gap_bounds := fun sign j i l u hu hil =>
      G.real_gap_bounds sign j i l u (hroomStart sign j u hu) hil
    relative_gap_speed := fun sign j i h u hu =>
      G.relative_gap_speed sign j i h u (hroomStart sign j u hu)
    reference_jet_bounds := fun sign j i r u hr hrle hu =>
      G.reference_jet_bounds sign j i r u hr hrle (hroomStart sign j u hu)
    gap_jet_bounds := fun sign j i l r u hil hr hrle hu =>
      G.gap_jet_bounds sign j i l r u hil hr hrle (hroomStart sign j u hu)
    second_rate_small := fun sign j i u hu =>
      G.second_rate_small sign j i u (hroomStart sign j u hu)
    angular_width := fun sign j z hz => G.angular_width sign j z (hdom sign j hz)
    angular_real := fun sign j i z hji hz => G.angular_real sign j i z hji (hdom sign j hz)
    angular_imaginary := fun sign j i z hji hz =>
      G.angular_imaginary sign j i z hji (hdom sign j hz)
    angular_gap := fun sign j i l z hji hil hz =>
      G.angular_gap sign j i l z hji hil (hdom sign j hz)
    angular_speed := fun sign j i z hji hz => G.angular_speed sign j i z hji (hdom sign j hz)
    vertical_real_speed := fun sign j i z hji hz =>
      G.vertical_real_speed sign j i z hji (hdom sign j hz)
    horizontal_phase := fun sign j => (G.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (hdom sign j hz) hU
    free_path_jets := fun sign j l r z hjl hr hz =>
      G.free_path_jets sign j l r z hjl hr (hdom sign j hz)
    collar_width_lower := fun sign j u hu =>
      by
        simpa only [hcollar sign j] using
          G.collar_width_lower sign j u (hroomStart sign j u hu)
    collar_width_upper := fun sign j u hu =>
      by
        simpa only [hcollar sign j] using
          G.collar_width_upper sign j u (hroomStart sign j u hu)
    collar_width_quarter := fun sign j u hu => by
      simpa only [hcollar sign j] using G.collar_width_quarter sign j u (hroomStart sign j u hu)
    side_width_lower := fun sign j u hu =>
      hswl sign j u (by rw [← hstart sign j]; exact hu)
    rates_positive := fun sign j u hu => G.rates_positive sign j u (hroomStart sign j u hu)
    good_equation := by
      intro sign j u hu
      simpa only [hgood sign j] using
        G.good_equation sign j u (hroomStart sign j u hu)
    good_phase := by
      intro sign j u hu
      simpa only [hgood sign j] using G.good_phase sign j u (hroomStart sign j u hu)
    side_equation := by
      intro sign j u hu
      simpa only [hside sign j] using G.side_equation sign j u (hroomStart sign j u hu)
    side_approximation := fun sign j z hz =>
      G.side_approximation sign j z (hdom sign j hz)
    good_cost := fun sign j z hz => G.good_cost sign j z (hcollarSub sign j hz)
    retained_buffer := by
      intro sign j i z hij hz
      have hu := hroomStart sign j z.re hz.1
      have hlog := G.reference_positive sign j i z.re hu
      have hbase : 1 ≤ 1 + P.referenceLog i z.re := by linarith
      have hpow : (1 + P.referenceLog i z.re) ^ G.bufferPower ≤
          (1 + P.referenceLog i z.re) ^ bp := pow_le_pow_right₀ hbase hbp
      have hquot : P.scale i z.re / (1 + P.referenceLog i z.re) ^ bp ≤
          P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos (by linarith) _ ) hpow
      exact hquot.trans (G.retained_buffer sign j i z hij (hdom sign j hz))
    side_buffer := fun sign j z hz => G.side_buffer sign j z (hfringeSub sign j hz)
    later_ratio := fun sign j i l z hji hil hz =>
      G.later_ratio sign j i l z hji hil (hfringeSub sign j hz)
    later_join_cost := fun sign j i z hji hz =>
      G.later_join_cost sign j i z hji (hcollarSub sign j hz)
    exceptional_speed_bound := fun sign j h z hz =>
      G.exceptional_speed_bound sign j h z (hdom sign j hz)
    exceptional_large_speed := fun sign j h u hu hlarge =>
      G.exceptional_large_speed sign j h u (hroomStart sign j u hu) hlarge
    entering_boundary := hentering
    contours_nested := by
      intro sign j hj u hu
      have hOld := G.contours_nested sign j hj u hu
      calc
        (R sign j).side u + (R sign j).sideWidth u ≤
            (G.room sign j).side u + (G.room sign j).sideWidth u := by
          rw [hside sign j]
          exact add_le_add le_rfl (hsw sign j u hu)
        _ < (G.room sign ⟨j.val + 1, hj⟩).good u -
            (G.room sign ⟨j.val + 1, hj⟩).collarWidth u := hOld
        _ = (R sign ⟨j.val + 1, hj⟩).good u -
            (R sign ⟨j.val + 1, hj⟩).collarWidth u := by
          rw [hgood sign ⟨j.val + 1, hj⟩, hcollar sign ⟨j.val + 1, hj⟩]
    inward_positive := by
      intro sign j z hz hbelow
      have hbelowOld : signedHeight sign z < (G.room sign j).side z.re := by
        simpa only [hside sign j] using hbelow
      exact G.inward_positive sign j z (hdom sign j hz) hbelowOld
    inward_buffer := by
      intro sign j z hz hbelow
      have hbelowOld : signedHeight sign z ≤ (G.room sign j).side z.re := by
        simpa only [hside sign j] using hbelow
      simpa using G.inward_buffer sign j z (hdom sign j hz) hbelowOld
    entering_overlap := hentering_overlap
    fringe_overlap := hfringe_overlap
    first_lower := fun j hj sign u hu => hfirst j hj sign u hu
    root_ray := by
      intro j hj sign u hu
      exact hroot j hj sign u (by rw [← hstart sign j]; exact hu)
  }
  refine ⟨G', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, rfl⟩

/-- The chart cut of an angular geometry: rooms ending within twice their side width above the
side, side widths at their minimal size for a buffer power at least six, and a first band
reaching below the real ray only within height `1/Λ₀`. All other data are kept. -/
private theorem angularGeometry_chartCut {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideDefining = G.sideDefining ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = max G.bufferPower 6 ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j u, G'.commonStart < u →
        (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
        (G'.room sign j).sideWidth u ≤
          2 / (G'.constant * P.rate j u * (1 + P.referenceLog j u) ^ G'.bufferPower)) ∧
      ∀ sign (j : Fin m), j.val = 0 → ∀ u, G'.commonStart < u →
        -(1 / P.rate j u) ≤ (G'.room sign j).lower u := by
  let bp : ℕ := max G.bufferPower 6
  let lam : Fin m → ℝ → ℝ := fun j u => max (P.rate j u) (1 / G.constant)
  let w : Fin m → ℝ → ℝ := fun j u =>
    1 / (G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp)
  let lo : Bool → Fin m → ℝ → ℝ := fun sign j u =>
    if j.val = 0 then -(1 / lam j u) else (G.room sign j).lower u
  have hbp : G.bufferPower ≤ bp := by
    dsimp [bp]
    exact le_max_left _ _
  have hlamcont (j : Fin m) : Continuous (lam j) := by
    dsimp [lam]
    exact (continuous_rate P j).max continuous_const
  have hlampos (j : Fin m) (u : ℝ) : 0 < lam j u := by
    dsimp [lam]
    exact lt_of_lt_of_le (div_pos one_pos G.constant_positive) (le_max_right _ _)
  have hbasecont (j : Fin m) : Continuous (fun u => max (1 + P.referenceLog j u) 1) := by
    exact (continuous_const.add (P.referenceLog_smooth j).continuous).max continuous_const
  have hdencont (j : Fin m) :
      Continuous (fun u => G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp) := by
    exact (continuous_const.mul (hlamcont j)).mul ((hbasecont j).pow bp)
  have hdenpos (j : Fin m) (u : ℝ) :
      0 < G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp := by
    have hbase : 0 < max (1 + P.referenceLog j u) 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact mul_pos (mul_pos G.constant_positive (hlampos j u)) (pow_pos hbase bp)
  have hwcont (j : Fin m) : Continuous (w j) := by
    dsimp [w]
    exact continuous_const.div (hdencont j) (fun u => (hdenpos j u).ne')
  have hloCont (sign : Bool) (j : Fin m) : Continuous (lo sign j) := by
    by_cases hj : j.val = 0
    · simp only [lo, hj, ↓reduceIte]
      exact (continuous_const.div (hlamcont j) (fun u => (hlampos j u).ne')).neg
    · simp only [lo, hj, ↓reduceIte]
      exact (G.room sign j).continuous_lower
  have hbaseEq (sign : Bool) (j : Fin m) (u : ℝ)
      (hu : G.commonStart < u) : max (1 + P.referenceLog j u) 1 = 1 + P.referenceLog j u := by
    apply max_eq_left
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hlog := G.reference_positive sign j j u hroom
    linarith
  have hlamEq (sign : Bool) (j : Fin m) (u : ℝ)
      (hu : G.commonStart < u) : lam j u = P.rate j u := by
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hlog := G.reference_positive sign j j u hroom
    have hrate := (G.real_rate_bounds sign j j u hroom).1
    have hdiv : 1 / G.constant < P.referenceLog j u / G.constant :=
      div_lt_div_of_pos_right hlog G.constant_positive
    dsimp [lam]
    exact max_eq_left (hdiv.le.trans hrate)
  have hwpos (j : Fin m) (u : ℝ) : 0 < w j u := by
    dsimp [w]
    exact div_pos one_pos (hdenpos j u)
  have hwle (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
      w j u ≤ (G.room sign j).sideWidth u := by
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hlog := G.reference_positive sign j j u hroom
    have hrate := (G.real_rate_bounds sign j j u hroom).1
    have hratePos := G.rates_positive sign j u hroom
    have hpow : (1 + P.referenceLog j u) ^ G.bufferPower ≤
        (1 + P.referenceLog j u) ^ bp :=
      pow_le_pow_right₀ (by linarith) hbp
    have hden : G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower ≤
        G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg G.constant_positive.le hratePos.le)
    have hrecip :
        1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤
          1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) :=
      one_div_le_one_div_of_le
        (mul_pos (mul_pos G.constant_positive hratePos) (pow_pos (by linarith) _)) hden
    dsimp [w]
    rw [hlamEq sign j u hu, hbaseEq sign j u hu]
    exact hrecip.trans (G.side_width_lower sign j u hroom)
  have hlolt (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
      lo sign j u < (G.room sign j).good u - (G.room sign j).collarWidth u := by
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    by_cases hj : j.val = 0
    · have hc := (G.room sign j).collar_small u hroom
      have hgood : 0 < (G.room sign j).good u - (G.room sign j).collarWidth u := by
        linarith
      have hnegative : -(1 / lam j u) < 0 := neg_lt_zero.mpr (one_div_pos.mpr (hlampos j u))
      simpa [lo, hj] using hnegative.trans hgood
    · have hord := (G.room sign j).ordered u hroom
      simpa [lo, hj] using hord.1
  let cut (sign : Bool) (j : Fin m) :=
    bandRoom_cut (G.room sign j) (w j) (lo sign j) (hwcont j) (hloCont sign j)
      (fun u hu => hwpos j u)
      (fun u hu => hwle sign j u (by rw [← G.common_start sign j]; exact hu))
      (fun u hu => hlolt sign j u (by rw [← G.common_start sign j]; exact hu))
  let R : (sign : Bool) → Fin m → BandRoom sign := fun sign j => Classical.choose (cut sign j)
  have hR (sign : Bool) (j : Fin m) := Classical.choose_spec (cut sign j)
  have hstart : ∀ sign j, (R sign j).start = G.commonStart := by
    intro sign j
    exact (hR sign j).1.trans (G.common_start sign j)
  have hgood : ∀ sign j, (R sign j).good = (G.room sign j).good := by
    intro sign j
    rcases hR sign j with ⟨_, _, hg, _, _, _, _⟩
    exact hg
  have hside : ∀ sign j, (R sign j).side = (G.room sign j).side := by
    intro sign j
    rcases hR sign j with ⟨_, _, _, hs, _, _, _⟩
    exact hs
  have hcollar : ∀ sign j, (R sign j).collarWidth = (G.room sign j).collarWidth := by
    intro sign j
    rcases hR sign j with ⟨_, _, _, _, _, hc, _⟩
    exact hc
  have hdom : ∀ sign j, (R sign j).domain ⊆ (G.room sign j).domain := by
    intro sign j z hz
    rcases hR sign j with ⟨hs, hl, _, _, hu, _, _⟩
    change (R sign j).start < z.re ∧ (R sign j).lower z.re <
      signedHeight sign z ∧ signedHeight sign z < (R sign j).upper z.re at hz
    rw [hs, hl, hu] at hz
    exact ⟨hz.1, (le_max_left _ _).trans_lt hz.2.1, hz.2.2.trans_le (min_le_left _ _)⟩
  have hsw : ∀ sign j u, G.commonStart < u →
      (R sign j).sideWidth u ≤ (G.room sign j).sideWidth u := by
    intro sign j u hu
    rcases hR sign j with ⟨_, _, _, _, _, _, hw⟩
    rw [hw]
    exact hwle sign j u hu
  have hswl : ∀ sign j u, G.commonStart < u →
      1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤ (R sign j).sideWidth u := by
    intro sign j u hu
    rcases hR sign j with ⟨_, _, _, _, _, _, hw⟩
    rw [hw]
    dsimp [w]
    rw [hlamEq sign j u hu, hbaseEq sign j u hu]
  have hentering : ∀ sign (j : Fin m) (hj : 0 < j.val) u, G.commonStart < u →
      (R sign j).lower u =
        (R sign ⟨j.val - 1, by omega⟩).good u -
          (R sign ⟨j.val - 1, by omega⟩).collarWidth u := by
    intro sign j hj u hu
    let p : Fin m := ⟨j.val - 1, by omega⟩
    rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
    rw [hl]
    have hjne : j.val ≠ 0 := by omega
    simp only [lo, hjne, ↓reduceIte]
    rw [G.entering_boundary sign j hj u hu]
    rw [hgood sign p, hcollar sign p]
    simp [p]
  have hcutAbove : ∀ sign j u, G.commonStart < u →
      (G.room sign j).good u - (G.room sign j).collarWidth u <
        (G.room sign j).side u + 2 * w j u := by
    intro sign j u hu
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hord := (G.room sign j).ordered u hroom
    have hc := (G.room sign j).collar_positive u hroom
    have hw := hwpos j u
    have hsidew := (G.room sign j).side_positive u hroom
    have hgoodCollar := hord.2.1
    have hnear : (G.room sign j).good u - (G.room sign j).collarWidth u <
        (G.room sign j).good u + (G.room sign j).collarWidth u := by linarith
    have hfar : (G.room sign j).side u - (G.room sign j).sideWidth u <
        (G.room sign j).side u + 2 * w j u := by linarith
    exact hnear.trans (hgoodCollar.trans hfar)
  have henteringOverlap : ∀ (sign : Bool) (j : Fin m) (hj : 0 < j.val),
      (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain := by
    intro sign j hj z hz
    let p : Fin m := ⟨j.val - 1, by omega⟩
    have hzPrevDomain : z ∈ (G.room sign p).domain := hdom sign p hz.1
    have hzClose : |signedHeight sign z - (G.room sign p).good z.re| <
        (G.room sign p).collarWidth z.re := by
      have hzCloseR : |signedHeight sign z - (R sign p).good z.re| <
          (R sign p).collarWidth z.re := by
        change z ∈ (R sign p).domain ∧
          |signedHeight sign z - (R sign p).good z.re| < (R sign p).collarWidth z.re at hz
        exact hz.2
      rw [hgood sign p, hcollar sign p] at hzCloseR
      exact hzCloseR
    have hzOldCollar : z ∈ (G.room sign p).collar := ⟨hzPrevDomain, hzClose⟩
    have hzNextOld : z ∈ (G.room sign j).domain := G.entering_overlap sign j hj hzOldCollar
    rcases hzNextOld with ⟨hzStart, hzLower, hzUpper⟩
    have hu : G.commonStart < z.re := by rw [← G.common_start sign j]; exact hzStart
    have hordPrev := (G.room sign p).ordered z.re (by rw [G.common_start]; exact hu)
    have hheightPrev : signedHeight sign z <
        (G.room sign p).side z.re + (G.room sign p).sideWidth z.re := by
      have hclose := (abs_lt.mp hzClose).2
      have hwidth := (G.room sign p).side_positive z.re (by rw [G.common_start]; exact hu)
      linarith
    have hpnext : p.val + 1 < m := by dsimp [p]; omega
    have hnest := G.contours_nested sign p hpnext z.re hu
    have hpSucc : (⟨p.val + 1, hpnext⟩ : Fin m) = j := by
      apply Fin.ext
      dsimp [p]
      omega
    rw [hpSucc] at hnest
    have hheightNext : signedHeight sign z < (G.room sign j).side z.re + 2 * w j z.re :=
      (hheightPrev.trans hnest).trans (hcutAbove sign j z.re hu)
    rcases hR sign j with ⟨hs, hl, _, _, hup, _, _⟩
    have hlowerEq : (R sign j).lower z.re = (G.room sign j).lower z.re := by
      rw [hl]
      simp [lo, show j.val ≠ 0 by omega]
    change (R sign j).start < z.re ∧ (R sign j).lower z.re <
      signedHeight sign z ∧ signedHeight sign z < (R sign j).upper z.re
    rw [hs, hlowerEq, hup]
    exact ⟨hzStart, hzLower, lt_min hzUpper hheightNext⟩
  have hfringeOverlap : ∀ (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
      (R sign j).fringe ⊆ (R sign ⟨j.val + 1, hj⟩).domain := by
    intro sign j hj z hz
    let n : Fin m := ⟨j.val + 1, hj⟩
    have hzOwnDomain : z ∈ (G.room sign j).domain := hdom sign j hz.1
    have hzOldFringe : z ∈ (G.room sign j).fringe := by
      refine ⟨hzOwnDomain, ?_⟩
      constructor
      · simpa [hgood sign j, hcollar sign j] using hz.2.1
      · simpa [hside sign j] using hz.2.2
    have hzNextOld : z ∈ (G.room sign n).domain := G.fringe_overlap sign j hj hzOldFringe
    rcases hzNextOld with ⟨hzStart, hzLower, hzUpper⟩
    have hu : G.commonStart < z.re := by rw [← G.common_start sign n]; exact hzStart
    have hsideBound : signedHeight sign z ≤ (G.room sign j).side z.re := by
      simpa [hside sign j] using hz.2.2
    have hnest := G.contours_nested sign j hj z.re hu
    have hnextGood : (G.room sign n).good z.re - (G.room sign n).collarWidth z.re <
        (G.room sign n).side z.re + 2 * w n z.re := hcutAbove sign n z.re hu
    have hheightNext : signedHeight sign z < (G.room sign n).side z.re + 2 * w n z.re := by
      have hside : (G.room sign j).side z.re <
          (G.room sign n).good z.re - (G.room sign n).collarWidth z.re := by
        have hw := (G.room sign j).side_positive z.re (by rw [G.common_start]; exact hu)
        linarith
      exact (hsideBound.trans_lt (hside.trans hnextGood))
    rcases hR sign n with ⟨hs, hl, _, _, hup, _, _⟩
    have hlowerEq : (R sign n).lower z.re = (G.room sign n).lower z.re := by
      rw [hl]
      simp [lo, show n.val ≠ 0 by dsimp [n]; omega]
    change (R sign n).start < z.re ∧ (R sign n).lower z.re <
      signedHeight sign z ∧ signedHeight sign z < (R sign n).upper z.re
    rw [hs, hlowerEq, hup]
    exact ⟨hzStart, hzLower, lt_min hzUpper hheightNext⟩
  have hroot : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → (u : ℂ) ∈ (R sign j).domain := by
    intro j hj sign u hu
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hzold := G.root_ray j hj sign u hroom
    rcases hzold with ⟨_, hlowOld, hupOld⟩
    have hzbounds : (G.room sign j).lower u < 0 ∧ 0 < (G.room sign j).upper u := by
      simpa [signedHeight] using And.intro hlowOld hupOld
    have hgood := (G.room sign j).collar_small u hroom
    have hord := (G.room sign j).ordered u hroom
    have hside : 0 < (G.room sign j).side u := by
      have hw := (G.room sign j).side_positive u hroom
      have hc := (G.room sign j).collar_positive u hroom
      have hgap := hord.2.1
      linarith
    have hlow : max ((G.room sign j).lower u) (lo sign j u) < 0 := by
      apply max_lt hzbounds.1
      simpa [lo, hj] using (neg_lt_zero.mpr (one_div_pos.mpr (hlampos j u)))
    have htop : 0 < (G.room sign j).side u + 2 * w j u := by
      nlinarith [hside, hwpos j u]
    have hup : 0 < min ((G.room sign j).upper u)
        ((G.room sign j).side u + 2 * w j u) := lt_min hzbounds.2 htop
    rcases hR sign j with ⟨hs, hl, _, _, hupp, _, _⟩
    change (R sign j).start < (u : ℂ).re ∧ (R sign j).lower (u : ℂ).re <
      signedHeight sign (u : ℂ) ∧ signedHeight sign (u : ℂ) < (R sign j).upper (u : ℂ).re
    rw [hs, hl, hupp]
    simp only [Complex.ofReal_re, Complex.ofReal_im, signedHeight, mul_zero]
    exact ⟨hroom, hlow, hup⟩
  have hfirst : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → -(R sign j).lower u ≤ (R (!sign) j).good u := by
    intro j hj sign u hu
    rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
    rw [hl, hgood (!sign) j]
    dsimp only
    have hold := G.first_lower j hj sign u hu
    have hmax := le_max_left ((G.room sign j).lower u) (lo sign j u)
    linarith
  obtain ⟨G', hroomEq, hcommon, hdetermination, hsideDef, hweight, hpower, hepsilon, hconstant,
      herror, hjet, hpolylog, hbuffer⟩ :=
    angularGeometry_of_rooms G R bp hbp hstart hgood hside hcollar hdom hsw hswl
      hentering henteringOverlap hfringeOverlap hroot hfirst
  refine ⟨G', hcommon, hdetermination, hsideDef, hweight, hpower, hepsilon, hconstant, herror,
    hjet, hpolylog, hbuffer, ?_, ?_, ?_⟩
  · intro sign j
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hroomEq]
      exact hgood sign j
    · rw [hroomEq]
      exact hside sign j
    · rw [hroomEq]
      exact hcollar sign j
    · rw [hroomEq]
      exact hdom sign j
  · intro sign j u hu
    have hRwidth := hR sign j
    rcases hRwidth with ⟨_, _, _, hs, hup, _, hw⟩
    constructor
    · rw [hroomEq, hup, hs, hw]
      exact min_le_right _ _
    · rw [hroomEq, hw, hconstant, hbuffer]
      dsimp [w]
      rw [hlamEq sign j u (by rw [← hcommon]; exact hu),
        hbaseEq sign j u (by rw [← hcommon]; exact hu)]
      have hroom : (G.room sign j).start < u := by
        rw [G.common_start]
        exact (by rw [← hcommon]; exact hu)
      have hden : 0 < G.constant * P.rate j u *
          (1 + P.referenceLog j u) ^ bp := by
        exact mul_pos (mul_pos G.constant_positive (G.rates_positive sign j u hroom))
          (pow_pos (by linarith [G.reference_positive sign j j u hroom]) _)
      exact div_le_div_of_nonneg_right (by norm_num) hden.le
  · intro sign j hj u hu
    have huG : G.commonStart < u := by rw [hcommon] at hu; exact hu
    have hrate := hlamEq sign j u huG
    rw [hroomEq]
    calc
      -(1 / P.rate j u) = lo sign j u := by simp [lo, hj, hrate]
      _ ≤ (R sign j).lower u := by
        rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
        rw [hl]
        exact le_max_right _ _

/-- Band determinations that are heterogeneously equal along an equality of their paths have equal
background and logarithm functions. -/
private theorem bandDetermination_background_eq {P Q : FreePath F}
    (f : Bool → Fin m → BandDetermination P) (g : Bool → Fin m → BandDetermination Q)
    (hp : P = Q) (h : HEq f g) (sign : Bool) (j : Fin m) :
    (f sign j).background = (g sign j).background := by
  subst hp
  cases h
  rfl

private theorem bandDetermination_logarithm_eq {P Q : FreePath F}
    (f : Bool → Fin m → BandDetermination P) (g : Bool → Fin m → BandDetermination Q)
    (hp : P = Q) (h : HEq f g) (sign : Bool) (j l : Fin m) :
    (f sign j).logarithm l = (g sign j).logarithm l := by
  subst hp
  cases h
  rfl

/-- The data a chart cut keeps from a test: the same path, ordinary test, anchor, inputs,
determination, side data and contours, with the rooms cut on the left and at the top. -/
private structure PacketTestChartCut {R : PacketRequest m n k b} (T U : PacketTest F n b R) :
    Prop where
  path : U.path = T.path
  ordinary : U.ordinary = T.ordinary
  anchor : U.workingAnchor = T.workingAnchor
  commonStart : U.geometry.commonStart = T.geometry.commonStart
  determination : HEq U.geometry.determination T.geometry.determination
  sideDefining : U.geometry.sideDefining = T.geometry.sideDefining
  sideWeight : U.geometry.sideWeight = T.geometry.sideWeight
  sidePower : U.geometry.sidePower = T.geometry.sidePower
  epsilon : U.geometry.epsilon = T.geometry.epsilon
  constant : U.geometry.constant = T.geometry.constant
  error : U.geometry.error = T.geometry.error
  jetOrder : U.geometry.jetOrder = T.geometry.jetOrder
  polylogPower : U.geometry.polylogPower = T.geometry.polylogPower
  bufferPower : U.geometry.bufferPower = max T.geometry.bufferPower 6
  good : ∀ sign j, (U.geometry.room sign j).good = (T.geometry.room sign j).good
  side : ∀ sign j, (U.geometry.room sign j).side = (T.geometry.room sign j).side
  domains : ∀ sign j, (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain
  collars : ∀ sign j, (U.geometry.room sign j).collar ⊆ (T.geometry.room sign j).collar
  fringes : ∀ sign j, (U.geometry.room sign j).fringe ⊆ (T.geometry.room sign j).fringe
  above : ∀ sign j u, U.geometry.commonStart < u →
    (U.geometry.room sign j).upper u ≤ (U.geometry.room sign j).side u +
      2 * (U.geometry.room sign j).sideWidth u ∧
    (U.geometry.room sign j).sideWidth u ≤
      2 / (U.geometry.constant * U.path.rate j u *
        (1 + U.path.referenceLog j u) ^ U.geometry.bufferPower) ∧
    (j.val = 0 → -(1 / U.path.rate j u) ≤ (U.geometry.room sign j).lower u)

/-- A chart cut keeps the anchor, path and sides, so its admitted regions lie in the original ones. -/
private theorem PacketTestChartCut.admitted {R : PacketRequest m n k b} {T U : PacketTest F n b R}
    (cut : PacketTestChartCut T U) (H : RateThreshold m) (sign : Bool) (j : Fin m)
    (r : PacketRegion) : U.admittedRegion H sign j r ⊆ T.admittedRegion H sign j r := by
  intro z hz
  refine ⟨?_, by rw [← cut.anchor]; exact hz.2.1, by rw [← cut.path]; exact hz.2.2⟩
  cases r with
  | band =>
    have h : z ∈ (U.geometry.room sign j).belowSide := hz.1
    show z ∈ (T.geometry.room sign j).belowSide
    exact ⟨cut.domains sign j h.1, by rw [← cut.side sign j]; exact h.2⟩
  | collar => exact cut.collars sign j hz.1
  | fringe => exact cut.fringes sign j hz.1

/-- Every test has a recut variant whose rooms end within twice their side width above the side,
whose side widths are at their minimal size for a buffer power at least six, and whose first band
reaches below the real ray only within height `1/Λ₀`. -/
private theorem packetTest_chartCut {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    ∃ U : PacketTest F n b R, PacketTestChartCut T U := by
  obtain ⟨G', hcommon, hdet, hsideDef, hweight, hpower, heps, hconst, herr, hjet, hpoly, hbuf,
    hrooms, habove, hfirst⟩ := angularGeometry_chartCut T.geometry
  have hstart : ∀ sign j, (G'.room sign j).start = T.geometry.commonStart := by
    intro sign j
    rw [G'.common_start sign j, hcommon]
  let U : PacketTest F n b R := {
    path := T.path
    ordinary := T.ordinary
    workingAnchor := T.workingAnchor
    working_anchor_after_tuning := T.working_anchor_after_tuning
    geometry := G'
    geometry_order := by rw [hjet]; exact T.geometry_order
    side_weight_guard := by rw [hweight]; exact T.side_weight_guard
    join_epsilon_guard := fun j => by rw [heps]; exact T.join_epsilon_guard j
    full_ordinary_range := fun sign j z hz hcut =>
      T.full_ordinary_range sign j z ((hrooms sign j).2.2.2 hz) hcut
    backstep_room := T.backstep_room
    path_backstep := T.path_backstep
    geometry_backstep := hcommon.trans T.geometry_backstep }
  have hcollarSub : ∀ sign j, (G'.room sign j).collar ⊆ (T.geometry.room sign j).collar := by
    intro sign j z hz
    obtain ⟨hzdom, hzclose⟩ := hz
    refine ⟨(hrooms sign j).2.2.2 hzdom, ?_⟩
    simpa only [(hrooms sign j).1, (hrooms sign j).2.2.1] using hzclose
  have hfringeSub : ∀ sign j, (G'.room sign j).fringe ⊆ (T.geometry.room sign j).fringe := by
    intro sign j z hz
    obtain ⟨hzdom, hzgood, hzside⟩ := hz
    refine ⟨(hrooms sign j).2.2.2 hzdom, ?_, ?_⟩
    · simpa only [(hrooms sign j).1, (hrooms sign j).2.2.1] using hzgood
    · simpa only [(hrooms sign j).2.1] using hzside
  exact ⟨U, {
    path := rfl
    ordinary := rfl
    anchor := rfl
    commonStart := hcommon
    determination := heq_of_eq hdet
    sideDefining := hsideDef
    sideWeight := hweight
    sidePower := hpower
    epsilon := heps
    constant := hconst
    error := herr
    jetOrder := hjet
    polylogPower := hpoly
    bufferPower := hbuf
    good := fun sign j => (hrooms sign j).1
    side := fun sign j => (hrooms sign j).2.1
    domains := fun sign j => (hrooms sign j).2.2.2
    collars := hcollarSub
    fringes := hfringeSub
    above := fun sign j u hu => by
      change G'.commonStart < u at hu
      exact ⟨(habove sign j u hu).1, (habove sign j u hu).2,
        fun hj => hfirst sign j hj u hu⟩ }⟩

/-- The tests of a controlled family are recut, with the common controls retained. -/
private theorem controlledPacketTests_chartCut {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) :
    ∃ B : ControlledPacketTests F b R ι, (∀ i, PacketTestChartCut (A.test i) (B.test i)) ∧
      B.threshold = A.threshold ∧ B.commonBound = A.commonBound ∧
      B.bufferBound = max A.bufferBound 6 := by
  choose U hU using fun i => packetTest_chartCut (A.test i)
  have hpath : ∀ i, (U i).path = (A.test i).path := fun i => (hU i).path
  have hcomp : ∀ i sign j,
      ((U i).geometry.room sign j).start = ((A.test i).geometry.room sign j).start := by
    intro i sign j
    rw [(U i).geometry.common_start sign j, (hU i).commonStart,
      ← (A.test i).geometry.common_start sign j]
  have hbuffer : ∀ i, (U i).geometry.bufferPower ≤ max A.bufferBound 6 := fun i => by
    rw [(hU i).bufferPower]
    exact max_le_max (A.buffer_bound i) le_rfl
  let B : ControlledPacketTests F b R ι := {
    test := U
    ordinary_forward_strip := fun i z hz hcut hw => by
      rw [(hU i).commonStart] at hz
      rw [(hU i).ordinary] at hw ⊢
      exact A.ordinary_forward_strip i z hz ((hU i).anchor ▸ hcut) hw
    ordinary_room_width := fun i sign j z hz => by
      rw [(hU i).ordinary]
      exact A.ordinary_room_width i sign j z ((hU i).domains sign j hz)
    anchorFloor := A.anchorFloor
    anchor_floor := fun i => by
      rw [hpath i]
      exact A.anchor_floor i
    startFloor := A.startFloor
    start_floor := fun i sign j hj => by
      rw [hcomp i sign j, hpath i]
      exact A.start_floor i sign j hj
    polylogBound := A.polylogBound
    polylog_bound := fun i => by
      rw [(hU i).polylogPower]
      exact A.polylog_bound i
    bufferBound := max A.bufferBound 6
    buffer_bound := hbuffer
    free_rules := fun i => by
      rw [hpath i]
      exact A.free_rules i
    cap_control := A.cap_control.reindex id
      (fun i => (congrArg FreePath.freeLog (hpath i)).symm)
      (fun i => by rw [(hU i).anchor]; exact le_rfl)
    commonBound := A.commonBound
    commonBound_positive := A.commonBound_positive
    smallJets := A.smallJets
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := fun i e he => by
      rw [hpath i]
      exact A.comparisons_diverge i e he
    ordinary_jet_bound := fun i j a ha u hu hcut => by
      rw [(hU i).ordinary] at hu ⊢
      exact A.ordinary_jet_bound i j a ha u hu ((hU i).anchor ▸ hcut)
    positive_jet_small := fun L i j a ha ha' u hu hcut hL => by
      rw [(hU i).ordinary] at hu ⊢
      exact A.positive_jet_small L i j a ha ha' u hu ((hU i).anchor ▸ hcut)
        ((hU i).path ▸ hL)
    backgroundControl := A.backgroundControl
    background_domain := fun i sign j l z hz =>
      A.background_domain i sign j l ⟨(hU i).domains sign j hz.1, (hU i).anchor ▸ hz.2⟩
    background_value := fun i sign j l z hz => by
      show (A.backgroundControl i sign j l).value z =
        ((U i).geometry.determination sign j).background z l
      rw [← bandDetermination_background_eq (A.test i).geometry.determination
        (U i).geometry.determination (hU i).path.symm (hU i).determination.symm sign j]
      exact A.background_value i sign j l ((hU i).domains sign j hz)
    background_reference := fun i sign j l u => by
      rw [hpath i]
      exact A.background_reference i sign j l u
    background_bound := A.background_bound
    geometry_bound := fun i => by
      rw [(hU i).constant]
      exact A.geometry_bound i
    geometry_error := A.geometry_error
    geometry_error_bound := fun i u hcut => by
      rw [(hU i).error]
      exact A.geometry_error_bound i u ((hU i).anchor ▸ hcut)
    individual_return := fun W hW hb i => by
      obtain ⟨start, hstart'⟩ := A.individual_return W hW hb i
      refine ⟨start, fun u hu => ?_⟩
      rw [(hU i).ordinary]
      exact hstart' u hu
    ordinary_room_growth := OrdinaryRoomGrowth.of_sub_rooms A.ordinary_room_growth U hpath
      (fun i => congrArg OrdinaryTest.value (hU i).ordinary) (fun i => (hU i).determination)
      (fun i sign j _ hz => (hU i).domains sign j hz) A.threshold (fun _ _ h => h)
      (fun i => le_of_eq (by rw [(hU i).anchor]))
    ordinary_room_drift := OrdinaryRoomDrift.of_sub_rooms A.ordinary_room_drift U id
      (fun i => congrArg OrdinaryTest.value (hU i).ordinary)
      (fun i => congrArg OrdinaryTest.real_reference (hU i).ordinary)
      (fun i sign j _ hz => (hU i).domains sign j hz)
      (fun i => le_of_eq (by rw [(hU i).anchor]; rfl))
    ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id
      (fun i => congrArg OrdinaryTest.value (hU i).ordinary)
      (fun i => congrArg OrdinaryTest.real_reference (hU i).ordinary)
      (fun i sign j _ hz => (hU i).domains sign j hz) le_rfl }
  exact ⟨B, hU, rfl, rfl, rfl⟩

/-- Restricting the evaluation domains of a lifted evaluation keeps its lift and all its
independent jets. -/
private def liftedEvaluationRestrict {Tag : Type} {N : ℕ} {g : LiftedFunction Tag N}
    {D D' : Set ℂ} {input : ℂ → ComplexSpace N} (h : D' ⊆ D)
    (Ev : LiftedEvaluation g D input) : LiftedEvaluation g D' input where
  lift := Ev.lift
  jet := Ev.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := Ev.locally_represented z (h hz)
    exact ⟨W, r, hW, hzW, htag, fun w hw => hrep w ⟨hw.1, h hw.2⟩⟩

/-- Replacing the ambient input by an equal one keeps the lift and all the independent jets of a
lifted evaluation. -/
private def liftedEvaluationInputEq {Tag : Type} {N : ℕ} {g : LiftedFunction Tag N}
    {D : Set ℂ} {input input' : ℂ → ComplexSpace N} (h : input' = input)
    (Ev : LiftedEvaluation g D input) : LiftedEvaluation g D input' where
  lift := Ev.lift
  jet := Ev.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := Ev.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, fun w hw => ?_⟩
    rw [h]
    exact hrep w hw

/-- A chart cut keeps the sides, so its owner regions lie in the original ones. -/
private theorem PacketTestChartCut.ownerRegion {R : PacketRequest m n k b}
    {T U : PacketTest F n b R} (cut : PacketTestChartCut T U) (sign : Bool) (j : Fin m)
    (r : PacketRegion) : U.ownerRegion sign j r ⊆ T.ownerRegion sign j r := by
  intro z hz
  cases r with
  | band =>
    have h : z ∈ (U.geometry.room sign j).belowSide := hz
    show z ∈ (T.geometry.room sign j).belowSide
    exact ⟨cut.domains sign j h.1, by rw [← cut.side sign j]; exact h.2⟩
  | collar => exact cut.collars sign j hz
  | fringe => exact cut.fringes sign j hz

/-- An evaluation of a test restricts to its recut variant: only band-dependent domains shrink. -/
private theorem packetEvaluation_chartCut {Tag : Type} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T U : PacketTest F n b R} (cut : PacketTestChartCut T U)
    (Ev : PacketEvaluation C T) :
    ∃ Ev' : PacketEvaluation C U, Ev'.lift = Ev.lift ∧ Ev'.cutoffDomain = Ev.cutoffDomain ∧
      (∀ c, (Ev'.cutoff c).lift = (Ev.cutoff c).lift) ∧
      (∀ c word z, (Ev'.cutoff c).jet word z = (Ev.cutoff c).jet word z) ∧
      Ev'.domain = Ev.domain ∧ Ev'.backgroundRawDomain = Ev.backgroundRawDomain := by
  have hinput : U.input = T.input := by
    funext z
    simp only [PacketTest.input, cut.path, cut.ordinary]
  have hbackground : ∀ sign j,
      (U.geometry.determination sign j).background = (T.geometry.determination sign j).background :=
    fun sign j => bandDetermination_background_eq U.geometry.determination T.geometry.determination
      cut.path cut.determination sign j
  have hlog : ∀ sign j l,
      (U.geometry.determination sign j).logarithm l =
        (T.geometry.determination sign j).logarithm l := fun sign j l => 
    bandDetermination_logarithm_eq U.geometry.determination T.geometry.determination
      cut.path cut.determination sign j l
  let bg : ∀ sign j l, LiftedEvaluation (C.background sign j l)
      (U.geometry.room sign j).domain U.input := fun sign j l =>
    liftedEvaluationInputEq (g := C.background sign j l) hinput
      (liftedEvaluationRestrict (g := C.background sign j l) (cut.domains sign j)
        (Ev.background sign j l))
  let lg : ∀ sign j l, LiftedEvaluation (C.logarithm sign j l)
      (U.geometry.room sign j).domain U.input := fun sign j l =>
    liftedEvaluationInputEq (g := C.logarithm sign j l) hinput
      (liftedEvaluationRestrict (g := C.logarithm sign j l) (cut.domains sign j)
        (Ev.logarithm sign j l))
  have hbgjet : ∀ sign j l word z, (bg sign j l).jet word z = (Ev.background sign j l).jet word z :=
    fun _ _ _ _ _ => rfl
  have hlgjet : ∀ sign j l word z, (lg sign j l).jet word z = (Ev.logarithm sign j l).jet word z :=
    fun _ _ _ _ _ => rfl
  let Ev' : PacketEvaluation C U :=
    { domain := Ev.domain
      domain_open := Ev.domain_open
      raw := fun sign α => liftedEvaluationInputEq hinput (Ev.raw sign α)
      coverageThreshold := Ev.coverageThreshold
      coverage_ready := by rw [cut.path]; exact Ev.coverage_ready
      requested_band := fun sign j α h =>
        (cut.admitted Ev.coverageThreshold sign j .band).trans (Ev.requested_band sign j α h)
      lift := Ev.lift
      root_lifts := Ev.root_lifts
      raw_lift := fun sign j α => Ev.raw_lift sign j α
      background := bg
      logarithm := lg
      background_lift := fun sign j l => Ev.background_lift sign j l
      logarithm_lift := fun sign j l => Ev.logarithm_lift sign j l
      background_identity := by
        intro sign j l z hz
        rw [hbgjet sign j l [] z, hbackground sign j]
        exact Ev.background_identity sign j l z (cut.domains sign j hz)
      logarithm_identity := by
        intro sign j l z hz
        rw [hlgjet sign j l [] z, hlog sign j l]
        exact Ev.logarithm_identity sign j l z (cut.domains sign j hz)
      backgroundRawDomain := Ev.backgroundRawDomain
      backgroundRawDomain_open := Ev.backgroundRawDomain_open
      backgroundRaw := fun l sign α => liftedEvaluationInputEq hinput (Ev.backgroundRaw l sign α)
      backgroundRaw_lift := fun l sign j α => Ev.backgroundRaw_lift l sign j α
      terminalLift := Ev.terminalLift
      raw_terminal_lift := fun sign ν => Ev.raw_terminal_lift sign ν
      backgroundRaw_terminal_lift := fun l sign ν => Ev.backgroundRaw_terminal_lift l sign ν
      background_zero_prefix := fun l sign j =>
        (cut.domains sign j).trans (Ev.background_zero_prefix l sign j)
      background_zero_value := fun l sign j word z hz =>
        Ev.background_zero_value l sign j word z (cut.domains sign j hz)
      requested_domains := by
        intro u hu
        obtain ⟨sign, label, bg, owner, reg⟩ := u
        have hT := Ev.requested_domains ⟨sign, label, bg, owner, reg⟩ hu
        cases reg <;> cases bg <;> dsimp only at hT ⊢
        · intro h z hz
          exact hT h (cut.admitted Ev.coverageThreshold sign owner _ hz)
        · intro h z hz
          exact hT h (cut.admitted Ev.coverageThreshold sign owner _ hz)
        · intro h z hz
          exact hT h (cut.admitted Ev.coverageThreshold sign owner _ hz)
        · intro h z hz
          exact hT h (cut.admitted Ev.coverageThreshold sign owner _ hz)
        · intro h z hz
          exact hT h (cut.admitted Ev.coverageThreshold sign owner _ hz)
        · intro h z hz
          exact hT h (cut.admitted Ev.coverageThreshold sign owner _ hz)
      cutoffDomain := Ev.cutoffDomain
      cutoff := fun c => liftedEvaluationInputEq (D := Ev.cutoffDomain c) hinput (Ev.cutoff c) }
  exact ⟨Ev', rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- Anchored safe responses from chart-roomed raw bounds, once the cutoff rules of the raw jet are
single-valued functions of the ordinary chart input: every cutoff domain is the ordinary chart
preimage, every flag lift is realized by a representative, and the value does not depend on the
representative. The rooms of each controlled family are recut to chart rooms (the band backgrounds
follow from the seed evaluation, the room ends and the first band's lower end from the cut), the
family is re-evaluated there, and the raw bounds give safe columns on every member. The seed's
window coverage passes to the recut family, whose owner regions lie in the original ones. -/
private theorem anchoredSafeResponses_of_chartRooms_cutoff
    (J : FlagRawJet A word array E) (hm : 0 < m)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R)
    (hchart : ∀ R, (plan R).working.ordinary.larger ⊆ E.domain)
    (hbg : ∀ R, ∃ M : ℝ, ∀ l, ∀ w ∈ (plan R).working.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ (plan R).working.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (hraw : ∀ (R : PacketRequest m n k b) {ι : Type} (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
      ∀ seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i),
        (∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i)) →
        PacketFamilyCoverage T seed →
        ∃ B : RawPacketBounds T E', B.EveryColumn)
    (hcut : ∀ (c : J.Cutoff) (r : (J.cutoff c).Representative),
      (J.cutoff c).domain r = {x | complexOrdinaryPart x ∈ E.domain})
    (hrep : ∀ (c : J.Cutoff) (t : FlagLift F), ∃ r, (J.cutoff c).tag r = t)
    (hval : ∀ (c : J.Cutoff) (r s : (J.cutoff c).Representative),
      (J.cutoff c).value r = (J.cutoff c).value s) :
    AnchoredSafeResponses (J.toCore hm) plan := by
  intro R ι T hT Ev hcovE
  obtain ⟨T', hT', hthr, -, -⟩ := controlledPacketTests_chartCut T
  choose Ev' hEv'lift hEv'cd hEv'cl hEv'cj hEv'dom hEv'bg using fun i =>
    packetEvaluation_chartCut (C := J.toCore hm) (hT' i) (Ev i)
  have hcov' : ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), (T'.test i).InWindow H z.re →
        (T'.test i).CoverAt (Ev' i).domain (Ev' i).backgroundRawDomain z := by
    obtain ⟨H, hH, hc⟩ := hcovE
    refine ⟨H, fun e he => ?_, fun i z hwin => ?_⟩
    · obtain ⟨t, ht, hte⟩ := hH e he
      exact ⟨t, by rw [hthr]; exact ht, hte⟩
    · have hwinT : (T.test i).InWindow H z.re :=
        ⟨by rw [← (hT' i).anchor]; exact hwin.1, by rw [← (hT' i).path]; exact hwin.2⟩
      rw [hEv'dom i, hEv'bg i]
      exact PacketTest.coverAt_mono (hT' i).ownerRegion (hc i z hwinT)
  have hT'cov : T'.Covers (plan R).comparisons := by
    intro e he
    obtain ⟨t, ht, hte⟩ := hT e he
    exact ⟨t, by rw [hthr]; exact ht, hte⟩
  have hrooms : ∀ i, ChartTestRooms E (T'.test i) := by
    intro i
    have h6 : (6 : ℝ) ≤ ((T'.test i).geometry.bufferPower : ℝ) := by
      rw [(hT' i).bufferPower]
      exact_mod_cast le_max_right (T.test i).geometry.bufferPower 6
    have hsp : (T'.test i).geometry.sidePower ≤ 4 := by
      rw [(hT' i).sidePower]
      exact (T.test i).geometry.sidePower_upper
    refine ⟨chartTestRooms_background (Ev' i), ?_, ?_, ?_⟩
    · intro sign j u hu
      rw [(T'.test i).geometry.common_start sign j] at hu
      exact ⟨((hT' i).above sign j u hu).1, ((hT' i).above sign j u hu).2.1⟩
    · linarith
    · intro sign j hj u hu
      rw [(T'.test i).geometry.common_start sign j] at hu
      exact ((hT' i).above sign j u hu).2.2 hj
  choose Ev'' hE'' using fun i => exists_chartReevaluation J hm (T'.test i) (Ev' i) hcut hrep hval
  obtain ⟨B, hB⟩ := hraw R T' hT'cov hrooms Ev' Ev'' hE'' hcov'
  obtain ⟨S⟩ := sameFamilyResponse_of_rawBounds_window J hm T' Ev' Ev'' hE'' (hchart R) (hbg R) B hB
    hcov'
  refine ⟨{ family := T'
            evaluation := S.evaluation
            bounds := S.bounds
            same_inputs := fun i => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [(hT' i).path]
              · rw [(hT' i).path]
              · rw [(hT' i).path]
              · rw [(hT' i).path]
              · rw [(hT' i).path]
              · rw [(hT' i).ordinary]
            domain_subset := fun i sign j => (hT' i).domains sign j
            side_weight := fun i => (hT' i).sideWeight
            side_power := fun i => (hT' i).sidePower
            epsilon := Hilbert16.Blueprint.responseAngles_of_eq fun i j => congrFun (hT' i).epsilon j
            contours := Hilbert16.Blueprint.responseContours_of_eq fun i sign j u _ _ =>
              ⟨congrFun ((hT' i).good sign j) u, congrFun ((hT' i).side sign j) u⟩
            side_defining := fun i sign j z _ =>
              congrFun (congrFun (congrFun (hT' i).sideDefining sign) j) z
            cutoff_overlap := fun i c word z hz1 hz2 =>
              (hEv'cj i c word z).symm ▸ S.cutoff_overlap i c word z hz1
                (by rw [hEv'cd i]; exact hz2)
            threshold := S.bounds.threshold
            threshold_expressions := fun e he => by
              obtain ⟨t, ht, hte⟩ := S.bounds.threshold_expressions e he
              exact ⟨t, by rw [← hthr]; exact ht, hte⟩
            seed_coverage := fun i z hwin => S.bounds.coverage i z
              ⟨by rw [(hT' i).anchor]; exact hwin.1, by rw [(hT' i).path]; exact hwin.2⟩
            retained_threshold_expressions := fun e he => ⟨e, by rw [hthr]; exact he, rfl⟩
            family_threshold_expressions := fun e he =>
              ⟨e, by rw [hthr] at he; exact he, rfl⟩
            family_ready := fun i u h => by
              rw [hthr, (hT' i).path] at h
              exact h
            family_logarithm := fun i sign j z _ =>
              congrFun (bandDetermination_logarithm_eq (T'.test i).geometry.determination
                (T.test i).geometry.determination (hT' i).path (hT' i).determination sign j j) z
            full_forward_ray := by
              intro i u hu _ sign
              have hstart : ((T'.test i).geometry.room sign (J.toCore hm).firstBand).start < u := by
                rw [← (hT' i).anchor] at hu
                rw [(T'.test i).geometry.common_start sign (J.toCore hm).firstBand,
                  (T'.test i).geometry_backstep]
                exact hu
              exact (T'.test i).geometry.root_ray (J.toCore hm).firstBand
                (J.toCore hm).firstBand_zero sign u hstart
            lifts := fun i sign j => by
              rw [S.lifts i sign j, hEv'lift i]
              rfl },
    S.safe, fun i => (hT' i).anchor, 0, 0, 6, fun i =>
      ⟨by
        rw [(hT' i).commonStart]
        exact le_max_right _ _, by
        rw [(hT' i).polylogPower]
        exact le_max_right _ _, by
        rw [(hT' i).bufferPower]
        have hmono : max (T.test i).geometry.bufferPower 6 ≤
            max 6 (T.test i).geometry.bufferPower :=
          max_le (le_max_right 6 _) (le_max_left 6 _)
        exact_mod_cast hmono, by rw [(hT' i).path]⟩⟩

/-- A raw jet whose plans cover far rooms and carry raw bounds on every column of chart re-evaluations
along families with chart rooms, with bounded chart backgrounds, and whose cutoff rules are
single-valued functions of the ordinary chart input (every cutoff domain is the ordinary chart preimage,
every flag lift is realized by a representative, and the value does not depend on the representative),
and whose working domain uses without a background node are requested labels, has anchored safe
responses.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:90–158` (cutoff formulas: `04-calculus.tex:96–99,116–117`). -/
theorem anchoredSafeResponses_of_chartRooms (J : FlagRawJet A word array E) (hm : 0 < m)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R)
    (hcov : ChartCoverage J hm plan)
    (hchart : ∀ R, (plan R).working.ordinary.larger ⊆ E.domain)
    (hbg : ∀ R, ∃ M : ℝ, ∀ l, ∀ w ∈ (plan R).working.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ (plan R).working.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (hraw : ∀ (R : PacketRequest m n k b) {ι : Type} (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
      ∀ seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i),
        (∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i)) →
        PacketFamilyCoverage T seed →
        ∃ B : RawPacketBounds T E', B.EveryColumn)
    (hcut : ∀ (c : J.Cutoff) (r : (J.cutoff c).Representative),
      (J.cutoff c).domain r = {x | complexOrdinaryPart x ∈ E.domain})
    (hrep : ∀ (c : J.Cutoff) (t : FlagLift F), ∃ r, (J.cutoff c).tag r = t)
    (hval : ∀ (c : J.Cutoff) (r s : (J.cutoff c).Representative),
      (J.cutoff c).value r = (J.cutoff c).value s) :
    AnchoredSafeResponses (J.toCore hm) plan :=
  anchoredSafeResponses_of_chartRooms_cutoff J hm plan hchart hbg hraw hcut hrep hval

end Hilbert16.OneRateLayers
