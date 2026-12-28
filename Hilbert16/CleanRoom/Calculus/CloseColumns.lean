import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.BandEstimates
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.ColumnGeometry
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.PatchedDetermination
import Hilbert16.CleanRoom.Calculus.ServedBackgrounds
import Hilbert16.CleanRoom.Calculus.SetupNesting
import Hilbert16.CleanRoom.Calculus.TaylorReferenceBackground
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
/-! # Column estimates for determinations close to a regular one on the bands

Determinations are given on the bands of a geometry, close to a regular determination of the plane. Near each column
they are restrictions of determinations of the plane with the regular trial data, and these have path estimates with
the constants of the contour settings. When a second geometry has its contours inside the bands with a slack, and the
given determinations are close to it at its contours, the working rooms of the columns lie where the column
determinations agree with the given ones.
Source: `02-flags.tex:352–407,581–697,729–774`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours Hilbert16.PackageProofs.UniformContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

private theorem re_atHeight (sign : Bool) (u t : ℝ) : (atHeight sign u t).re = u := by
  simp [atHeight]

private theorem signedHeight_of_atHeight (sign : Bool) (u t : ℝ) : signedHeight sign (atHeight sign u t) = t := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

/-- The points of one side between two heights, beyond a start. -/
def heightRegion (low high : ℝ → ℝ) (start : ℝ) (sign : Bool) : Set ℂ :=
  {z | start < z.re ∧ low z.re < signedHeight sign z ∧ signedHeight sign z < high z.re}

theorem heightRegion_open {low high : ℝ → ℝ} (lowCont : Continuous low) (highCont : Continuous high) (start : ℝ)
    (sign : Bool) : IsOpen (heightRegion low high start sign) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (lowCont.comp Complex.continuous_re) (signedHeight_continuous sign)).inter
      (isOpen_lt (signedHeight_continuous sign) (highCont.comp Complex.continuous_re)))

private theorem atHeight_mem_heightRegion {low high : ℝ → ℝ} {start : ℝ} {sign : Bool} {u t : ℝ}
    (hu : start < u) (lo : low u < t) (hi : t < high u) : atHeight sign u t ∈ heightRegion low high start sign := by
  simp only [heightRegion, Set.mem_ofPred_eq, re_atHeight, signedHeight_of_atHeight]
  exact ⟨hu, lo, hi⟩

/-- The lowest height of the working room of a band in a setup whose contours are nested in a geometry, with the
first band cut at a given depth: a quarter of the side or the depth below the real ray for the first band, the
previous good contour for the others. Source: `02-flags.tex:581–634`; `03-separation.tex:114–147,276–277`. -/
def innerLow (floor : Bool → ℝ → ℝ) (G : AngularGeometry P) (sign : Bool) (j : Fin m) (u : ℝ) : ℝ :=
  if h : j.val = 0 then max (-((G.room sign j).side u / 4)) (-floor sign u)
  else (G.room sign ⟨j.val - 1, by omega⟩).good u

theorem innerLow_continuous (G : AngularGeometry P) {floor : Bool → ℝ → ℝ} (floorCont : ∀ sign, Continuous (floor sign))
    (sign : Bool) (j : Fin m) : Continuous (innerLow floor G sign j) := by
  unfold innerLow
  by_cases h : j.val = 0
  · simp only [h, dite_true]
    exact ((G.room sign j).continuous_side.div_const 4).neg.max (floorCont sign).neg
  · simp only [h, dite_false]
    exact (G.room sign _).continuous_good

theorem geometry_good_lt_side (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u : ℝ}
    (late : G.commonStart < u) : (G.room sign j).good u < (G.room sign j).side u := by
  have st : (G.room sign j).start < u := by rw [G.common_start]; exact late
  have o := (G.room sign j).ordered u st
  have cw := (G.room sign j).collar_positive u st
  have sw := (G.room sign j).side_positive u st
  linarith [o.2.1]

theorem innerLow_lt_good (G : AngularGeometry P) {floor : Bool → ℝ → ℝ} (floorPos : ∀ sign u, 0 < floor sign u)
    {sign : Bool} {j : Fin m} {u : ℝ} (late : G.commonStart < u) : innerLow floor G sign j u < (G.room sign j).good u := by
  have st : (G.room sign j).start < u := by rw [G.common_start]; exact late
  obtain ⟨n, hn⟩ := j
  cases n with
  | zero =>
    have g := ((G.room sign ⟨0, hn⟩).collar_small u st).1
    have s := geometry_good_lt_side G (sign := sign) (j := ⟨0, hn⟩) late
    simp only [innerLow, dite_true]
    exact max_lt (by linarith) (by linarith [floorPos sign u])
  | succ n =>
    have h' : n + 1 < m := hn
    have nest := G.contours_nested sign ⟨n, by omega⟩ h' u late
    have st' : (G.room sign ⟨n, by omega⟩).start < u := by rw [G.common_start]; exact late
    have s := geometry_good_lt_side G (sign := sign) (j := ⟨n, by omega⟩) late
    have sw := (G.room sign ⟨n, by omega⟩).side_positive u st'
    have cw := (G.room sign ⟨n + 1, hn⟩).collar_positive u st
    simp only [innerLow, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
    linarith

/-- Determinations on the bands of a geometry `G`, from given lower heights on, close to a regular determination
`D₀`, with a second geometry `G₂` whose contours lie inside the bands of `G` with a slack at the lower and one at the
upper edge of each band; the first band is read from a given depth below the real ray on. The given determinations
are close to those of `G₂` at its contours, agree with `D₀` to a fixed order at the real ray, and their difference to
`D₀` has bounded vertical jets, small against the slack of an edge between that edge of `G` and the nearby contour of
`G₂`; all of this from the node of the band on, since the earlier nodes of a band have other determinations.
Source: `02-flags.tex:352–407,581–697,729–774`; `03-separation.tex:114–147`. -/
structure CloseBands (c : ContourSettings m) (D₀ : BandDetermination P) (start : ℝ) (G G₂ : AngularGeometry P)
    (S : Bool → Fin m → BandDetermination P) (low : Bool → Fin m → ℝ → ℝ) (floor : Bool → ℝ → ℝ) where
  low_continuous : ∀ sign j, Continuous (low sign j)
  floor_pos : ∀ sign u, 0 < floor sign u
  floor_continuous : ∀ sign, Continuous (floor sign)
  lowSlack : Bool → Fin m → ℝ → ℝ
  highSlack : Bool → Fin m → ℝ → ℝ
  lowSlack_continuous : ∀ sign j, Continuous (lowSlack sign j)
  highSlack_continuous : ∀ sign j, Continuous (highSlack sign j)
  lowSlack_pos : ∀ sign j u, 0 < lowSlack sign j u
  highSlack_pos : ∀ sign j u, 0 < highSlack sign j u
  lowSlack_le : ∀ sign j u, lowSlack sign j u ≤ 1
  highSlack_le : ∀ sign j u, highSlack sign j u ≤ 1
  late : G.commonStart ≤ start
  late₂ : G₂.commonStart ≤ start
  pathStart : P.start ≤ start
  below : ∀ sign j u, start < u → low sign j u + lowSlack sign j u < innerLow floor G₂ sign j u
  high : ∀ sign j u, start < u → (G₂.room sign j).side u + highSlack sign j u < (G.room sign j).side u
  inside : ∀ sign j, heightRegion (low sign j) (G.room sign j).side start sign ⊆ (S sign j).domain
  jets : ∀ sign j u t, atHeight sign u t ∈ heightRegion (low sign j) (G.room sign j).side start sign → ∀ i, j ≤ i → ∀ r ≤ 2,
    ‖iteratedDeriv r (backgroundGap (S sign j) D₀ u i) (lateralSign sign * t)‖ ≤ 1
  jetsLow : ∀ sign j u t, atHeight sign u t ∈ heightRegion (low sign j) (G.room sign j).side start sign →
    t < innerLow floor G₂ sign j u → ∀ i, j ≤ i → ∀ r ≤ 2,
    ‖iteratedDeriv r (backgroundGap (S sign j) D₀ u i) (lateralSign sign * t)‖ ≤ (lowSlack sign j u / 8) ^ 2
  jetsHigh : ∀ sign j u t, atHeight sign u t ∈ heightRegion (low sign j) (G.room sign j).side start sign →
    (G₂.room sign j).side u < t → ∀ i, j ≤ i → ∀ r ≤ 2,
    ‖iteratedDeriv r (backgroundGap (S sign j) D₀ u i) (lateralSign sign * t)‖ ≤ (highSlack sign j u / 8) ^ 2
  flat : ∀ sign j (u : ℝ), (u : ℂ) ∈ heightRegion (low sign j) (G.room sign j).side start sign → ∀ i, j ≤ i →
    (S sign j).background u i = D₀.background u i ∧
      fderiv ℝ (fun w => (S sign j).background w i) u = fderiv ℝ (fun w => D₀.background w i) u
  order : ℕ
  order_ge : 2 ≤ order
  flatness : ℝ
  flatness_nonneg : 0 ≤ flatness
  rowConstant : ℝ
  rowConstant_nonneg : 0 ≤ rowConstant
  rows : ∀ u, start < u → RowBounds F P rowConstant u
  numeric : ∀ u, start < u → ∀ i : Fin m,
    8 * flatness * 4 ^ (order + 1) * Real.sqrt (P.referenceLog i u) ≤ P.referenceLog i u
  dependent : ∀ sign j z, z ∈ heightRegion (low sign j) (G.room sign j).side start sign → 0 ≤ signedHeight sign z →
    ∀ i, j ≤ i → i ∉ range F.freeNode →
    ‖(S sign j).background z i - D₀.background z i‖ ≤ flatness / 2 * signedHeight sign z ^ (order + 1)
  dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
    2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ c.weight
  weight : c.weight = G₂.sideWeight
  upper : ℝ
  upper_le : upper ≤ G₂.sidePower
  power_lt : c.power < upper
  joins : ∀ p, 2 * c.join p ≤ G₂.epsilon p
  error₂ : ∀ u, start < u → G₂.error.value u ≤ 1 / 100
  large : ∀ u, start < u → ∀ l, sideFloor m c.weight c.power upper ≤ P.referenceLog l u
  closeSide : ∀ u, start < u → ∀ s l i, l ≤ i → ‖(S s l).logarithm i (atHeight s u ((G₂.room s l).side u)) -
    (G₂.determination s l).logarithm i (atHeight s u ((G₂.room s l).side u))‖ ≤
      sideTolerance m c.weight / (1 + P.referenceLog l u) ^ 6
  closeGood : ∀ u, start < u → ∀ s p, ‖(S s p).logarithm p (atHeight s u ((G₂.room s p).good u)) -
    (G₂.determination s p).logarithm p (atHeight s u ((G₂.room s p).good u))‖ ≤ G₂.epsilon p / (8 * P.rate p u)

/-- A determination of the plane which agrees with another one near a point has the same logarithms near it.
Source: `02-flags.tex:352–364`. -/
theorem logarithm_eventuallyEq_of_background {D S : BandDetermination P} (whole : D.domain = univ) {z : ℂ}
    (inside : z ∈ S.domain) (agree : D.background =ᶠ[𝓝 z] S.background) {j : Fin m} :
    ∀ i, j ≤ i → D.logarithm i =ᶠ[𝓝 z] S.logarithm i := by
  intro i hi
  filter_upwards [S.domain_open.mem_nhds inside, agree.eventuallyEq_nhds] with w hw same
  exact logarithm_eq_of_background (by rw [whole]; trivial) hw rfl
    (fun l _ => congrArg (· l) same.eq_of_nhds) i hi

/-- The determination with the backgrounds of a given one from a node on and those of a regular one before it.
Source: `02-flags.tex:352–364`. -/
def mixedDetermination (D₀ S : BandDetermination P) (smooth₀ : ContDiff ℝ (⊤ : ℕ∞) D₀.background)
    (inside : S.domain ⊆ P.domain) (j : Fin m) : BandDetermination P :=
  BandDetermination.ofBackground P (fun z i => if j ≤ i then S.background z i else D₀.background z i) S.domain_open
    (contDiffOn_pi.mpr fun i => by
      by_cases h : j ≤ i
      · simp only [h, if_true]
        exact contDiffOn_pi.mp S.background_smooth i
      · simp only [h, if_false]
        exact (contDiff_pi.mp smooth₀ i).contDiffOn) inside

theorem mixedDetermination_logarithm {D₀ S : BandDetermination P} {smooth₀ : ContDiff ℝ (⊤ : ℕ∞) D₀.background}
    {inside : S.domain ⊆ P.domain} {j : Fin m} {z : ℂ} (hz : z ∈ S.domain) :
    ∀ i, j ≤ i → (mixedDetermination D₀ S smooth₀ inside j).logarithm i =ᶠ[𝓝 z] S.logarithm i := by
  intro i hi
  filter_upwards [S.domain_open.mem_nhds hz] with w hw
  exact logarithm_eq_of_background (D := mixedDetermination D₀ S smooth₀ inside j) hw hw rfl
    (fun l hl => if_pos hl) i hi

theorem mixedDetermination_gap (D₀ S : BandDetermination P) (smooth₀ : ContDiff ℝ (⊤ : ℕ∞) D₀.background)
    (inside : S.domain ⊆ P.domain) (j : Fin m) {U : Set ℂ} (hU : IsOpen U) (u : ℝ) (i : Fin m) :
    backgroundGap (BandDetermination.cutTo (mixedDetermination D₀ S smooth₀ inside j) hU) D₀ u i =
      if j ≤ i then backgroundGap S D₀ u i else fun _ => 0 := by
  funext w
  by_cases h : j ≤ i
  · simp only [h, if_true]
    change (if j ≤ i then S.background _ i else D₀.background _ i) - D₀.background _ i =
      S.background _ i - D₀.background _ i
    rw [if_pos h]
  · simp only [h, if_false]
    change (if j ≤ i then S.background _ i else D₀.background _ i) - D₀.background _ i = 0
    rw [if_neg h, sub_self]

/-- Column estimates for determinations close to a regular one on the bands of a geometry, whose columns agree with
them near the working rooms. Source: `02-flags.tex:352–407,581–697,729–774`; `03-separation.tex:114–147`. -/
theorem exists_closedColumns : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {c : ContourSettings m} {D₀ : BandDetermination P} {N : ℕ} {start e M width : ℝ}
    (X : RegularColumns c P D₀ N start e M width) {G G₂ : AngularGeometry P} {S : Bool → Fin m → BandDetermination P}
    {low : Bool → Fin m → ℝ → ℝ} {floor : Bool → ℝ → ℝ} (B : CloseBands c D₀ start G G₂ S low floor), κ ≤ e →
    ∃ Y : ColumnEstimates c P N start, Y.error = X.contourError ∧
      Y.Near floor (fun sign j => BandDetermination.cutTo (S sign j) (heightRegion_open (B.low_continuous sign j) (G.room sign j).continuous_side start sign)) ∧
      (∀ u₀ sign j, (Y.determination u₀ sign j).domain = univ) ∧
      ∀ u₀ sign j z, (Y.determination u₀ sign j).background z = D₀.background z ∨
        z ∈ heightRegion (low sign j) (G.room sign j).side start sign ∧
        (∀ i, j ≤ i → ‖(Y.determination u₀ sign j).background z i - D₀.background z i‖ ≤
          ‖(S sign j).background z i - D₀.background z i‖) ∧
        ∀ i, i < j → (Y.determination u₀ sign j).background z i = D₀.background z i := by
  obtain ⟨κ, κ1, column⟩ := exists_columnDetermination
  refine ⟨κ, κ1, fun {m k F P c D₀ N start e M width} X {G G₂ S low floor} B κe => ?_⟩
  have e0 : M ≤ M + e := by linarith
  -- one determination of the plane for each column, sign and band
  have single : ∀ (u₀ : ℝ) (sign : Bool) (j : Fin m), ∃ D : BandDetermination P, D.domain = univ ∧
      (∀ u, start < u → TrialBackground P D u (M + e) width) ∧
      (∀ i, ∃ c' : ℝ, ∀ z ∈ {z : ℂ | start < z.re ∧ |z.im| < width},
        ‖fderiv ℝ (fun w => D.background w i) z 1 + Complex.I * fderiv ℝ (fun w => D.background w i) z Complex.I‖ ≤
          c' * |z.im|) ∧
      (∀ z, D.background z = D₀.background z ∨ z ∈ heightRegion (low sign j) (G.room sign j).side start sign ∧
        (∀ i, j ≤ i → ‖D.background z i - D₀.background z i‖ ≤ ‖(S sign j).background z i - D₀.background z i‖) ∧
        ∀ i, i < j → D.background z i = D₀.background z i) ∧
      (start < u₀ → ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, |z.re - u₀| < r →
        low sign j u₀ + B.lowSlack sign j u₀ / 2 < signedHeight sign z →
        signedHeight sign z < (G₂.room sign j).side u₀ + B.highSlack sign j u₀ / 4 →
        z ∈ (BandDetermination.cutTo (S sign j) (heightRegion_open (B.low_continuous sign j) (G.room sign j).continuous_side start sign)).domain ∧
          ∀ i, j ≤ i → D.logarithm i =ᶠ[𝓝 z] (S sign j).logarithm i) := by
    intro u₀ sign j
    by_cases h₀ : start < u₀
    swap
    · exact ⟨D₀, X.domain, fun u hu => (X.trial u hu).mono e0, X.defect, fun z => Or.inl rfl,
        fun h => absurd h h₀⟩
    have s0 := B.lowSlack_pos sign j u₀
    have s1 := B.lowSlack_le sign j u₀
    have h0 := B.highSlack_pos sign j u₀
    have h1 := B.highSlack_le sign j u₀
    have lowB := B.below sign j u₀ h₀
    have highB := B.high sign j u₀ h₀
    have late₂ : G₂.commonStart < u₀ := B.late₂.trans_lt h₀
    have inner := innerLow_lt_good G₂ B.floor_pos (sign := sign) (j := j) late₂
    have goodSide := geometry_good_lt_side G₂ (sign := sign) (j := j) late₂
    set a := low sign j u₀ + B.lowSlack sign j u₀ / 4 with ha
    set a₂ := low sign j u₀ + B.lowSlack sign j u₀ / 2 with ha₂
    set b₂ := (G₂.room sign j).side u₀ + B.highSlack sign j u₀ / 4 with hb₂
    set b := (G₂.room sign j).side u₀ + B.highSlack sign j u₀ / 2 with hb
    have region : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc a b, atHeight sign u t ∈ heightRegion (low sign j) (G.room sign j).side start sign := by
      have e1 : ∀ᶠ u in 𝓝 u₀, start < u := Ioi_mem_nhds h₀
      have e2 : ∀ᶠ u in 𝓝 u₀, low sign j u < a :=
        (B.low_continuous sign j).continuousAt.eventually_lt continuousAt_const (by rw [ha]; linarith)
      have e3 : ∀ᶠ u in 𝓝 u₀, b < (G.room sign j).side u :=
        continuousAt_const.eventually_lt (G.room sign j).continuous_side.continuousAt (by rw [hb]; linarith)
      filter_upwards [e1, e2, e3] with u hu lo hi t ht
      exact atHeight_mem_heightRegion hu (lo.trans_le ht.1) (ht.2.trans_lt hi)
    have lowNear : ∀ᶠ u in 𝓝 u₀, B.lowSlack sign j u < 2 * B.lowSlack sign j u₀ :=
      (B.lowSlack_continuous sign j).continuousAt.eventually_lt continuousAt_const (by linarith)
    have highNear : ∀ᶠ u in 𝓝 u₀, B.highSlack sign j u < 2 * B.highSlack sign j u₀ :=
      (B.highSlack_continuous sign j).continuousAt.eventually_lt continuousAt_const (by linarith)
    have margin : ∀ {x y : ℝ}, 0 < x → x < 2 * y → (x / 8) ^ 2 ≤ (y / 4) ^ 2 := fun x0 xy =>
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have underInner : ∀ᶠ u in 𝓝 u₀, a₂ < innerLow floor G₂ sign j u :=
      continuousAt_const.eventually_lt (innerLow_continuous G₂ B.floor_continuous sign j).continuousAt
        (by rw [ha₂]; linarith)
    have overSide : ∀ᶠ u in 𝓝 u₀, (G₂.room sign j).side u < b₂ :=
      (G₂.room sign j).continuous_side.continuousAt.eventually_lt continuousAt_const (by rw [hb₂]; linarith)
    have insideP : (S sign j).domain ⊆ P.domain := by rw [X.whole]; exact subset_univ _
    obtain ⟨D, cd⟩ := column D₀ (BandDetermination.cutTo (mixedDetermination D₀ (S sign j) X.smooth insideP j)
      (heightRegion_open (B.low_continuous sign j) (G.room sign j).continuous_side start sign)) X.whole X.domain X.smooth sign
      (u₀ := u₀) (a := a) (a₂ := a₂) (b₂ := b₂) (b := b) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
      (fun t ht => ⟨B.inside sign j (atHeight_mem_heightRegion h₀ (by linarith [ht.1]) (by linarith [ht.2])),
        atHeight_mem_heightRegion h₀ (by linarith [ht.1]) (by linarith [ht.2])⟩)
      (by
        filter_upwards [region, lowNear, underInner] with u reg sl inner t ht i r hr
        rw [mixedDetermination_gap]
        split_ifs with hi
        · refine (B.jetsLow sign j u t (reg t ⟨ht.1, by linarith [ht.2]⟩) (ht.2.trans_lt inner) i hi r hr).trans ?_
          rw [show a₂ - a = B.lowSlack sign j u₀ / 4 by rw [ha, ha₂]; ring]
          exact margin (B.lowSlack_pos sign j u) sl
        · rw [iteratedDeriv_fun_const_zero, norm_zero]
          positivity)
      (by
        filter_upwards [region] with u reg t ht i r hr
        rw [mixedDetermination_gap]
        split_ifs with hi
        · exact B.jets sign j u t (reg t ⟨by linarith [ht.1], by linarith [ht.2]⟩) i hi r hr
        · rw [iteratedDeriv_fun_const_zero, norm_zero]
          positivity)
      (by
        filter_upwards [region, highNear, overSide] with u reg sl over t ht i r hr
        rw [mixedDetermination_gap]
        split_ifs with hi
        · refine (B.jetsHigh sign j u t (reg t ⟨by linarith [ht.1], ht.2⟩) (over.trans_le ht.1) i hi r hr).trans ?_
          rw [show b - b₂ = B.highSlack sign j u₀ / 4 by rw [hb, hb₂]; ring]
          exact margin (B.highSlack_pos sign j u) sl
        · rw [iteratedDeriv_fun_const_zero, norm_zero]
          positivity)
      (by
        filter_upwards [region] with u reg zero
        have hu : ((u : ℝ) : ℂ) ∈ heightRegion (low sign j) (G.room sign j).side start sign := by
          simpa [atHeight] using reg 0 zero
        have hS : ((u : ℝ) : ℂ) ∈ (S sign j).domain := B.inside sign j hu
        have flat := B.flat sign j u hu
        have dS (i : Fin m) : DifferentiableAt ℝ (fun w => (S sign j).background w i) u :=
          differentiableAt_pi.1 (((S sign j).background_smooth.contDiffAt
            ((S sign j).domain_open.mem_nhds hS)).differentiableAt (by simp)) i
        have d₀ (i : Fin m) : DifferentiableAt ℝ (fun w => D₀.background w i) u :=
          differentiableAt_pi.1 (X.smooth.differentiable (by simp) (u : ℂ)) i
        have dM (i : Fin m) : DifferentiableAt ℝ
            (fun w => if j ≤ i then (S sign j).background w i else D₀.background w i) u := by
          by_cases h : j ≤ i
          · simp only [h, if_true]
            exact dS i
          · simp only [h, if_false]
            exact d₀ i
        constructor
        · funext i
          change (if j ≤ i then (S sign j).background u i else D₀.background u i) = D₀.background u i
          split_ifs with h
          · exact (flat i h).1
          · rfl
        · change fderiv ℝ (fun w i => if j ≤ i then (S sign j).background w i else D₀.background w i) u =
            fderiv ℝ (fun w i => D₀.background w i) u
          rw [fderiv_pi dM, fderiv_pi d₀]
          congr 1
          funext i
          by_cases h : j ≤ i
          · simp only [h, if_true]
            exact (flat i h).2
          · simp only [h, if_false])
    refine ⟨D, cd.whole, fun u hu => (cd.trial u M width (X.trial u hu)).mono (by linarith),
      fun i => cd.defect i _ (X.defect i), fun z => ?_, fun _ => ?_⟩
    · rcases cd.close z with same | ⟨inside, -, bound⟩
      · exact Or.inl same
      · refine Or.inr ⟨inside.2, fun i hi => ?_, fun i hi => ?_⟩
        · have h := bound i
          change _ ≤ ‖(if j ≤ i then (S sign j).background z i else D₀.background z i) - _‖ at h
          rwa [if_pos hi] at h
        · have h := bound i
          change _ ≤ ‖(if j ≤ i then (S sign j).background z i else D₀.background z i) - _‖ at h
          rw [if_neg (not_le.mpr hi), sub_self, norm_zero] at h
          exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
    · obtain ⟨r, r0, nr⟩ := cd.near
      refine ⟨r, r0, fun z h₁ h₂ h₃ => ?_⟩
      obtain ⟨inside, agree⟩ := nr z h₁ h₂ h₃
      exact ⟨⟨inside.1, inside.2⟩, fun i hi => (logarithm_eventuallyEq_of_background cd.whole inside.1 agree i hi).trans
        (mixedDetermination_logarithm (D₀ := D₀) (S := S sign j) (smooth₀ := X.smooth) (inside := insideP) inside.1 i hi)⟩
  choose Dc whole trial defect close near using single
  -- path estimates of the columns
  have serve : ∀ u₀, ∃ H : PathEstimates P (Dc u₀) N 4 start, H.constant = c.constant ∧
      H.polylogPower = c.polylog ∧ H.error = X.error ∧ H.exceptional_error = X.exceptional := fun u₀ =>
    exists_bandPathEstimates fun sign j => X.serve (Dc u₀ sign j) (trial u₀ sign j) (defect u₀ sign j)
  choose E Econst Epoly Eerr Eexc using serve
  -- the backgrounds of a column differ from the regular one only where the given ones do
  have dependentGap : ∀ u₀ sign j u t, 0 ≤ t → ∀ i, j ≤ i → i ∉ range F.freeNode →
      ‖(Dc u₀ sign j).background (atHeight sign u t) i - D₀.background (atHeight sign u t) i‖ ≤
        B.flatness / 2 * t ^ (B.order + 1) := by
    intro u₀ sign j u t t0 i ji free
    rcases close u₀ sign j (atHeight sign u t) with same | ⟨inside, bound, -⟩
    · rw [same, sub_self, norm_zero]
      exact mul_nonneg (by linarith [B.flatness_nonneg]) (pow_nonneg t0 _)
    · refine (bound i ji).trans ?_
      have h := B.dependent sign j _ inside (by rw [signedHeight_of_atHeight]; exact t0) i ji free
      rwa [signedHeight_of_atHeight] at h
  have compatible : ∀ u₀, BandCompatible (E u₀) start := fun u₀ =>
    compat_of_backgrounds (by norm_num) B.order_ge B.flatness_nonneg B.rowConstant_nonneg
      (fun u hu => X.regime (E u₀) (Eerr u₀) u hu) B.rows B.numeric
      (fun sign j h u _ t t0 _ i later free => by
        have one := dependentGap u₀ sign ⟨j.val + 1, h⟩ u t t0 i (Fin.le_def.mpr later) free
        have two := dependentGap u₀ sign j u t t0 i (Fin.le_def.mpr (by omega)) free
        calc _ ≤ ‖(Dc u₀ sign ⟨j.val + 1, h⟩).background (atHeight sign u t) i -
                D₀.background (atHeight sign u t) i‖ +
              ‖D₀.background (atHeight sign u t) i - (Dc u₀ sign j).background (atHeight sign u t) i‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ B.flatness / 2 * t ^ (B.order + 1) + B.flatness / 2 * t ^ (B.order + 1) := by
              rw [norm_sub_rev (D₀.background _ i)]
              exact add_le_add one two
          _ = B.flatness * t ^ (B.order + 1) := by ring)
  let Y : ColumnEstimates c P N start := {
    determination := Dc
    estimates := E
    constant_le := fun u => (Econst u).le
    polylog_le := fun u => (Epoly u).le
    regime := fun u v hv => X.regime (E u) (Eerr u) v hv
    compatible := compatible
    error := X.contourError
    control := fun u => X.control (E u) (Eerr u) (Eexc u) (Econst u).le (Epoly u).le
      (fun v hv => X.regime (E u) (Eerr u) v hv) rfl rfl }
  refine ⟨Y, rfl, ?_, whole, close⟩
  -- the given determinations at the contours of the second geometry are read by the column at its own real part
  have heights : ∀ u, start < u → ∀ sign j t, innerLow floor G₂ sign j u ≤ t → t ≤ (G₂.room sign j).side u →
      ∀ i, j ≤ i → (Dc u sign j).logarithm i (atHeight sign u t) = (S sign j).logarithm i (atHeight sign u t) := by
    intro u hu sign j t lo hi i hi'
    obtain ⟨r, r0, nr⟩ := near u sign j hu
    have lowB := B.below sign j u hu
    have s0 := B.lowSlack_pos sign j u
    have h0 := B.highSlack_pos sign j u
    obtain ⟨inside, agree⟩ := nr (atHeight sign u t) (by rw [re_atHeight, sub_self, abs_zero]; exact r0)
      (by rw [signedHeight_of_atHeight]; linarith) (by rw [signedHeight_of_atHeight]; linarith)
    exact (agree i hi').eq_of_nhds
  have nested : ∀ u, start < u → (∀ s p, (G₂.room s p).good u ≤ (Y.setup u).good s p u - (Y.setup u).cw p u) ∧
      ∀ s p, (Y.setup u).side s p u + 2 * (Y.setup u).sw p u ≤ (G₂.room s p).side u := by
    intro u hu
    have late₂ : G₂.commonStart < u := B.late₂.trans_lt hu
    refine setup_nested (Y.setup u) (Y.compatible u) B.pathStart B.dominance X.contourError (Y.control u) G₂ hu late₂
      (X.small u hu) (B.error₂ u hu) B.weight B.upper_le B.power_lt (B.large u hu) B.joins
      (fun s l i li => ?_) (fun s p => ?_)
    · change ‖(Dc u s l).logarithm i _ - _‖ ≤ _
      rw [heights u hu s l _ ((innerLow_lt_good G₂ B.floor_pos late₂).trans (geometry_good_lt_side G₂ late₂)).le le_rfl i li]
      exact B.closeSide u hu s l i li
    · change ‖(Dc u s p).logarithm p _ - _‖ ≤ _
      rw [heights u hu s p _ (innerLow_lt_good G₂ B.floor_pos late₂).le (geometry_good_lt_side G₂ late₂).le p le_rfl]
      exact B.closeGood u hu s p
  -- the working rooms of the neighbouring columns lie where the column agrees with the given determination
  intro u₀ h₀
  have each : ∀ sign j, ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Y.room floor sign j u,
      atHeight sign u t ∈ (BandDetermination.cutTo (S sign j) (heightRegion_open (B.low_continuous sign j) (G.room sign j).continuous_side start sign)).domain ∧
        ∀ i, j ≤ i → (Y.determination u₀ sign j).logarithm i =ᶠ[𝓝 (atHeight sign u t)] (S sign j).logarithm i := by
    intro sign j
    obtain ⟨r, r0, nr⟩ := near u₀ sign j h₀
    have lowB := B.below sign j u₀ h₀
    have s0 := B.lowSlack_pos sign j u₀
    have h0 := B.highSlack_pos sign j u₀
    have e1 : ∀ᶠ u in 𝓝 u₀, start < u := Ioi_mem_nhds h₀
    have e2 : ∀ᶠ u in 𝓝 u₀, |u - u₀| < r := by
      filter_upwards [Metric.ball_mem_nhds u₀ r0] with u hu
      simpa [Real.dist_eq] using hu
    have e3 : ∀ᶠ u in 𝓝 u₀, low sign j u₀ + B.lowSlack sign j u₀ / 2 < innerLow floor G₂ sign j u :=
      continuousAt_const.eventually_lt (innerLow_continuous G₂ B.floor_continuous sign j).continuousAt (by linarith)
    have e4 : ∀ᶠ u in 𝓝 u₀, (G₂.room sign j).side u < (G₂.room sign j).side u₀ + B.highSlack sign j u₀ / 4 :=
      (G₂.room sign j).continuous_side.continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [e1, e2, e3, e4] with u hu du lo hi t ht
    obtain ⟨good₂, side₂⟩ := nested u hu
    have top : t < (G₂.room sign j).side u := ht.2.trans_le (side₂ sign j)
    have bottom : innerLow floor G₂ sign j u ≤ Y.roomLow floor sign j u := by
      unfold innerLow ColumnEstimates.roomLow Setup.lowerF
      split_ifs with h
      · have hu' : (Y.setup u).S0 < u := hu
        have g : (Y.setup u).good sign j u < (Y.setup u).side sign j u :=
          ((Y.setup u).lroot_lt sign j (show (0 : Fin 4) < 1 by decide) hu').trans
            ((Y.setup u).side_spec sign j hu').1
        have w := (Y.setup u).sw_pos j hu'
        have s := side₂ sign j
        exact max_le_max (by linarith) le_rfl
      · exact good₂ sign _
    obtain ⟨inside, agree⟩ := nr (atHeight sign u t) (by rw [re_atHeight]; exact du)
      (by rw [signedHeight_of_atHeight]; linarith [ht.1]) (by rw [signedHeight_of_atHeight]; linarith)
    exact ⟨inside, agree⟩
  filter_upwards [eventually_all.2 fun sign => eventually_all.2 fun j => each sign j] with u h sign j
  exact h sign j

#print axioms exists_closedColumns

end Hilbert16.CleanRoom
