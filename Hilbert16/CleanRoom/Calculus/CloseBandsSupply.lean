import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.RegularNesting
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
/-! # Close bands over the nested geometries of a regular determination

The nested geometries of a regular determination fix the bands on which given determinations are compared with it:
the band of the wider geometry, from its lower edge on, and the first band from a given depth below the real ray on.
For each band, a slack at its lower edge below the collar width of the band under it, and one at its upper edge below
its side width, both in the narrower geometry, are explicit continuous functions of the rate and the logarithm of the
path in that band. Given determinations which are close to the regular one on these bands, from the node of
their band on, are close bands in the sense of the column estimates.
Source: `02-flags.tex:352–407,581–697,729–774`; `03-separation.tex:114–147,276–277`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours Hilbert16.PackageProofs.UniformContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The reciprocal lower bound of the collar width of a band. -/
def collarCost (G : AngularGeometry P) (j : Fin m) (u : ℝ) : ℝ := G.constant * P.rate j u ^ 2 / G.epsilon j

/-- The reciprocal lower bound of the side width of a band. -/
def sideCost (G : AngularGeometry P) (j : Fin m) (u : ℝ) : ℝ :=
  G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower

/-- A positive number with twice it below the reciprocal of a given positive number. -/
def costSlack (x : ℝ) : ℝ := 1 / (2 * (1 + |x|))

theorem costSlack_pos (x : ℝ) : 0 < costSlack x := by
  unfold costSlack
  positivity

theorem costSlack_le (x : ℝ) : costSlack x ≤ 1 / 2 := by
  unfold costSlack
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [abs_nonneg x]

theorem two_costSlack_le {x : ℝ} (x0 : 0 < x) : 2 * costSlack x ≤ 1 / x := by
  unfold costSlack
  rw [show 2 * (1 / (2 * (1 + |x|))) = 1 / (1 + |x|) by field_simp]
  exact one_div_le_one_div_of_le x0 (by linarith [le_abs_self x])

theorem continuous_costSlack {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun u => costSlack (f u) := by
  unfold costSlack
  exact continuous_const.div (continuous_const.mul (continuous_const.add (continuous_abs.comp hf))) fun u => by
    positivity

/-- The band under a band, and the first band for itself. -/
def lowerBand (j : Fin m) : Fin m := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

/-- The slack at the lower edge of a band. -/
def lowerSlack (G : AngularGeometry P) (j : Fin m) (u : ℝ) : ℝ := costSlack (collarCost G (lowerBand j) u)

/-- The slack at the upper edge of a band. -/
def upperSlack (G : AngularGeometry P) (j : Fin m) (u : ℝ) : ℝ := costSlack (sideCost G j u)

theorem lowerSlack_continuous (G : AngularGeometry P) (j : Fin m) : Continuous (lowerSlack G j) :=
  continuous_costSlack ((continuous_const.mul ((rate_continuous P _).pow 2)).div_const _)

theorem upperSlack_continuous (G : AngularGeometry P) (j : Fin m) : Continuous (upperSlack G j) :=
  continuous_costSlack ((continuous_const.mul (rate_continuous P j)).mul
    ((continuous_const.add (refLog_continuous P j)).pow _))

/-- Twice the slack of a collar width lies below it. -/
theorem collarSlack_le (G : AngularGeometry P) {u : ℝ} (late : G.commonStart < u) (sign : Bool) (j : Fin m) :
    2 * costSlack (collarCost G j u) ≤ (G.room sign j).collarWidth u := by
  have started : (G.room sign j).start < u := by rw [G.common_start]; exact late
  have rate := G.rates_positive sign j u started
  have constant := G.constant_positive
  have join := G.epsilon_positive j
  have x0 : 0 < collarCost G j u := by unfold collarCost; positivity
  refine (two_costSlack_le x0).trans ?_
  have lower := G.collar_width_lower sign j u started
  unfold collarCost
  rw [one_div_div]
  exact lower

/-- Twice the slack at the upper edge of a band lies below its side width. -/
theorem upperSlack_le_side (G : AngularGeometry P) {u : ℝ} (late : G.commonStart < u) (sign : Bool) (j : Fin m) :
    2 * upperSlack G j u ≤ (G.room sign j).sideWidth u := by
  have started : (G.room sign j).start < u := by rw [G.common_start]; exact late
  have rate := G.rates_positive sign j u started
  have log := G.reference_positive sign j j u started
  have constant := G.constant_positive
  have x0 : 0 < sideCost G j u := by unfold sideCost; positivity
  refine (two_costSlack_le x0).trans ?_
  exact G.side_width_lower sign j u started

/-- The lower heights of the bands: the lower edge of the wider geometry, and for the first band a depth below the
real ray, with twice the slack below it. -/
def nestLow (G : AngularGeometry P) (floor : Bool → ℝ → ℝ) (slack : Fin m → ℝ → ℝ) (sign : Bool) (j : Fin m)
    (u : ℝ) : ℝ :=
  if j.val = 0 then -floor sign u - 2 * slack j u else (G.room sign j).lower u

/-- Nested geometries of a determination carry close bands, from every later start on, for every family of
determinations which are close to it on their bands from the node of the band on.
Source: `02-flags.tex:352–407,581–697,729–774`; `03-separation.tex:114–147,276–277`. -/
theorem closeBands_of_nested {c : ContourSettings m} {D₀ : BandDetermination P} {G G₂ : AngularGeometry P} {s : ℝ}
    (pathStart : P.start ≤ s)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ c.weight)
    {p₂ : ℝ} (lower₂ : c.power < p₂) (commonG : G.commonStart = s) (common₂ : G₂.commonStart = s)
    (det₂ : G₂.determination = fun _ _ => D₀) (weight₂ : G₂.sideWeight = c.weight) (power₂ : G₂.sidePower = p₂)
    (join₂ : G₂.epsilon = fun j => 2 * c.join j)
    (nested : ∀ u, s < u → ∀ sign j,
      (G₂.room sign j).side u + 2 * (G₂.room sign j).sideWidth u ≤ (G.room sign j).side u ∧
        (G.room sign j).good u + (G₂.room sign j).collarWidth u ≤ (G₂.room sign j).good u)
    (large₂ : ∀ u, s < u → ∀ l, sideFloor m c.weight c.power p₂ ≤ P.referenceLog l u)
    {s' : ℝ} (later : s ≤ s') (small : ∀ u, s' < u → G₂.error.value u ≤ 1 / 100) {J : ℕ} (hJ : 2 ≤ J) {β0 A : ℝ} (hβ0 : 0 ≤ β0) (hA : 0 ≤ A)
    (rows : ∀ u, s' < u → RowBounds F P A u)
    (numeric : ∀ u, s' < u → ∀ i : Fin m, 8 * β0 * 4 ^ (J + 1) * Real.sqrt (P.referenceLog i u) ≤ P.referenceLog i u)
    (floor : Bool → ℝ → ℝ) (S : Bool → Fin m → BandDetermination P)
    (floorPos : ∀ sign u, 0 < floor sign u) (floorCont : ∀ sign, Continuous (floor sign))
    (slack : Fin m → ℝ → ℝ) (slackPos : ∀ j u, 0 < slack j u) (slackCont : ∀ j, Continuous (slack j))
    (slackLe : ∀ j u, j.val ≠ 0 → slack j u ≤ lowerSlack G₂ j u) (slackOne : ∀ j u, slack j u ≤ 1)
    (inside : ∀ sign j, heightRegion (nestLow G floor slack sign j) (G.room sign j).side s' sign ⊆
      (S sign j).domain)
    (jets : ∀ sign j u t, atHeight sign u t ∈ heightRegion (nestLow G floor slack sign j) (G.room sign j).side s' sign →
      ∀ i, j ≤ i → ∀ r ≤ 2,
        ‖iteratedDeriv r (backgroundGap (S sign j) D₀ u i) (lateralSign sign * t)‖ ≤ 1)
    (jetsLow : ∀ sign j u t, atHeight sign u t ∈ heightRegion (nestLow G floor slack sign j) (G.room sign j).side s' sign →
      t < innerLow floor G₂ sign j u → ∀ i, j ≤ i → ∀ r ≤ 2,
        ‖iteratedDeriv r (backgroundGap (S sign j) D₀ u i) (lateralSign sign * t)‖ ≤ (slack j u / 8) ^ 2)
    (jetsHigh : ∀ sign j u t, atHeight sign u t ∈ heightRegion (nestLow G floor slack sign j) (G.room sign j).side s' sign →
      (G₂.room sign j).side u < t → ∀ i, j ≤ i → ∀ r ≤ 2,
        ‖iteratedDeriv r (backgroundGap (S sign j) D₀ u i) (lateralSign sign * t)‖ ≤ (upperSlack G₂ j u / 8) ^ 2)
    (flat : ∀ sign j (u : ℝ), (u : ℂ) ∈ heightRegion (nestLow G floor slack sign j) (G.room sign j).side s' sign →
      ∀ i, j ≤ i → (S sign j).background u i = D₀.background u i ∧
        fderiv ℝ (fun w => (S sign j).background w i) u = fderiv ℝ (fun w => D₀.background w i) u)
    (dependent : ∀ sign j z, z ∈ heightRegion (nestLow G floor slack sign j) (G.room sign j).side s' sign →
      0 ≤ signedHeight sign z → ∀ i, j ≤ i → i ∉ range F.freeNode →
        ‖(S sign j).background z i - D₀.background z i‖ ≤ β0 / 2 * signedHeight sign z ^ (J + 1))
    (logs : ∀ sign j z, z ∈ heightRegion (nestLow G floor slack sign j) (G.room sign j).side s' sign →
      ∀ i, j ≤ i → ‖(S sign j).logarithm i z - D₀.logarithm i z‖ ≤
        min (sideTolerance m c.weight / (1 + P.referenceLog j z.re) ^ 6) (c.join j / (4 * P.rate j z.re))) :
    Nonempty (CloseBands c D₀ s' G G₂ S (nestLow G floor slack) floor) := by
  have lateG {u : ℝ} (hu : s < u) : G.commonStart < u := by rw [commonG]; exact hu
  have late₂ {u : ℝ} (hu : s < u) : G₂.commonStart < u := by rw [common₂]; exact hu
  have regionPoint {sign : Bool} {j : Fin m} {u t : ℝ} (hu : s' < u)
      (lo : nestLow G floor slack sign j u < t) (hi : t < (G.room sign j).side u) :
      atHeight sign u t ∈ heightRegion (nestLow G floor slack sign j) (G.room sign j).side s' sign := by
    simp only [heightRegion, Set.mem_ofPred_eq]
    rw [show (atHeight sign u t).re = u by simp [atHeight],
      show signedHeight sign (atHeight sign u t) = t by cases sign <;> simp [signedHeight, atHeight, lateralSign]]
    exact ⟨hu, lo, hi⟩
  have below : ∀ sign j u, s < u → nestLow G floor slack sign j u + slack j u < innerLow floor G₂ sign j u := by
    intro sign j u hu
    have positive : 0 < slack j u := slackPos j u
    unfold nestLow innerLow
    by_cases h : j.val = 0
    · simp only [h, if_true, dite_true]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · simp only [h, if_false, dite_false]
      have h0 : 0 < j.val := Nat.pos_of_ne_zero h
      let p : Fin m := ⟨j.val - 1, by omega⟩
      have edge := G.entering_boundary sign j h0 u (lateG hu)
      have step := (nested u hu sign p).2
      have collarG := (G.room sign p).collar_positive u (by rw [G.common_start]; exact lateG hu)
      have collar₂ : 2 * slack j u ≤ (G₂.room sign p).collarWidth u := by
        have hc : 2 * lowerSlack G₂ j u ≤ (G₂.room sign p).collarWidth u := collarSlack_le G₂ (late₂ hu) sign p
        linarith [slackLe j u h]
      change (G.room sign j).lower u = (G.room sign p).good u - (G.room sign p).collarWidth u at edge
      change (G.room sign j).lower u + slack j u < (G₂.room sign p).good u
      linarith
  have high : ∀ sign j u, s < u → (G₂.room sign j).side u + upperSlack G₂ j u < (G.room sign j).side u := by
    intro sign j u hu
    have step := (nested u hu sign j).1
    have width := upperSlack_le_side G₂ (late₂ hu) sign j
    have positive : 0 < upperSlack G₂ j u := costSlack_pos _
    linarith
  have inRegion (sign : Bool) (j : Fin m) {u t : ℝ} (hu : s' < u) (lo : innerLow floor G₂ sign j u ≤ t)
      (hi : t ≤ (G₂.room sign j).side u) :
      atHeight sign u t ∈ heightRegion (nestLow G floor slack sign j) (G.room sign j).side s' sign := by
    have b := below sign j u (later.trans_lt hu)
    have h := high sign j u (later.trans_lt hu)
    have positive : 0 < slack j u := slackPos j u
    have positive' : 0 < upperSlack G₂ j u := costSlack_pos _
    exact regionPoint hu (by linarith) (by linarith)
  refine ⟨{
    low_continuous := fun sign j => by
      unfold nestLow
      by_cases h : j.val = 0
      · simp only [h, if_true]
        exact ((floorCont sign).neg.sub (continuous_const.mul (slackCont j)))
      · simp only [h, if_false]
        exact (G.room sign j).continuous_lower
    floor_pos := floorPos
    floor_continuous := floorCont
    lowSlack := fun _ => slack
    highSlack := fun _ => upperSlack G₂
    lowSlack_continuous := fun _ j => slackCont j
    highSlack_continuous := fun _ j => upperSlack_continuous G₂ j
    lowSlack_pos := fun _ j u => slackPos j u
    highSlack_pos := fun _ _ _ => costSlack_pos _
    lowSlack_le := fun _ j u => slackOne j u
    highSlack_le := fun _ _ _ => (costSlack_le _).trans (by norm_num)
    late := commonG.le.trans later
    late₂ := common₂.le.trans later
    pathStart := pathStart.trans later
    below := fun sign j u hu => below sign j u (later.trans_lt hu)
    high := fun sign j u hu => high sign j u (later.trans_lt hu)
    inside := inside
    jets := jets
    jetsLow := jetsLow
    jetsHigh := jetsHigh
    flat := flat
    order := J
    order_ge := hJ
    flatness := β0
    flatness_nonneg := hβ0
    rowConstant := A
    rowConstant_nonneg := hA
    rows := rows
    numeric := numeric
    dependent := dependent
    dominance := dominance
    weight := weight₂.symm
    upper := p₂
    upper_le := power₂.ge
    power_lt := lower₂
    joins := fun p => by rw [join₂]
    error₂ := small
    large := fun u hu => large₂ u (later.trans_lt hu)
    closeSide := fun u hu sign l i li => by
      rw [det₂]
      have point := inRegion sign l hu ((innerLow_lt_good G₂ floorPos (late₂ (later.trans_lt hu))).trans
        (geometry_good_lt_side G₂ (late₂ (later.trans_lt hu)))).le le_rfl
      have h := (logs sign l _ point i li).trans (min_le_left _ _)
      rwa [show (atHeight sign u ((G₂.room sign l).side u)).re = u by simp [atHeight]] at h
    closeGood := fun u hu sign p => by
      rw [det₂, join₂]
      have point := inRegion sign p hu (innerLow_lt_good G₂ floorPos (late₂ (later.trans_lt hu))).le
        (geometry_good_lt_side G₂ (late₂ (later.trans_lt hu))).le
      have h := (logs sign p _ point p le_rfl).trans (min_le_right _ _)
      rw [show (atHeight sign u ((G₂.room sign p).good u)).re = u by simp [atHeight]] at h
      refine h.trans (le_of_eq ?_)
      ring }⟩

#print axioms collarSlack_le
#print axioms upperSlack_le_side
#print axioms closeBands_of_nested

end Hilbert16.CleanRoom
