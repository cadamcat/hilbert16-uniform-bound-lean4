import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.AxisGaps
import Hilbert16.CleanRoom.Calculus.AxisJets
import Hilbert16.CleanRoom.Calculus.BandSlack
import Hilbert16.CleanRoom.Calculus.CloseBandsSupply
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.FirstBandSlack
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
/-! # Close bands from a bound of the gaps by a power of the height

Determinations whose gap jets to a Taylor determination are bounded by one power of the height, above the real ray
of each band and below it in the first band, carry close bands from some later start on. The first band is read to
a depth of three times a slack of its own; at the real ray the gaps vanish to first order.
Source: `02-flags.tex:352–407,581–697,729–774`; `03-separation.tex:114–147,276–277`;
`04-calculus.tex:46–77,675–687,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.UniformContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The slacks of the bands: a given one for the first band, the collar slack of the band under it for the others. -/
def firstSlack (G₂ : AngularGeometry P) (σ : ℝ → ℝ) (j : Fin m) (u : ℝ) : ℝ :=
  if j.val = 0 then σ u else lowerSlack G₂ j u

theorem firstSlack_pos (G₂ : AngularGeometry P) {σ : ℝ → ℝ} (σPos : ∀ u, 0 < σ u) (j : Fin m) (u : ℝ) :
    0 < firstSlack G₂ σ j u := by
  unfold firstSlack
  split_ifs
  · exact σPos u
  · exact costSlack_pos _

theorem firstSlack_continuous (G₂ : AngularGeometry P) {σ : ℝ → ℝ} (σCont : Continuous σ) (j : Fin m) :
    Continuous (firstSlack G₂ σ j) := by
  unfold firstSlack
  split_ifs
  · exact σCont
  · exact lowerSlack_continuous G₂ j

theorem firstSlack_le_one (G₂ : AngularGeometry P) {σ : ℝ → ℝ} {Cg : ℝ} {T : ℕ}
    (σSize : ∀ u, σ u ≤ firstSlackSize Cg T) (j : Fin m) (u : ℝ) : firstSlack G₂ σ j u ≤ 1 := by
  unfold firstSlack
  split_ifs
  · exact (σSize u).trans (min_le_left _ _)
  · exact (costSlack_le _).trans (by norm_num)

theorem firstSlack_le (G₂ : AngularGeometry P) {σ : ℝ → ℝ}
    (σSlack : ∀ (j : Fin m), j.val = 0 → ∀ u, σ u ≤ lowerSlack G₂ j u / 2) (j : Fin m) (u : ℝ) :
    firstSlack G₂ σ j u ≤ lowerSlack G₂ j u := by
  unfold firstSlack
  split_ifs with h
  · have pos : 0 < lowerSlack G₂ j u := costSlack_pos _
    linarith [σSlack j h u]
  · exact le_rfl

private theorem re_atHeight' (sign : Bool) (u t : ℝ) : (atHeight sign u t).re = u := by simp [atHeight]

private theorem im_atHeight' (sign : Bool) (u t : ℝ) : (atHeight sign u t).im = lateralSign sign * t := by
  simp [atHeight]

private theorem signedHeight_atHeight' (sign : Bool) (u t : ℝ) : signedHeight sign (atHeight sign u t) = t := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private theorem abs_im_atHeight (sign : Bool) (u t : ℝ) : |(atHeight sign u t).im| = |t| := by
  rw [im_atHeight', abs_mul, lateralSign_abs, one_mul]

theorem nestLow_first {G G₂ : AngularGeometry P} {σ : ℝ → ℝ} {sign : Bool} {j : Fin m} (zero : j.val = 0) (u : ℝ) :
    nestLow G (fun _ => σ) (firstSlack G₂ σ) sign j u = -(3 * σ u) := by
  simp only [nestLow, firstSlack, zero, if_true]
  ring

theorem nestLow_later {G : AngularGeometry P} {σ : ℝ → ℝ} {slack : Fin m → ℝ → ℝ} {sign : Bool} {j : Fin m}
    (h : j.val ≠ 0) (u : ℝ) : nestLow G (fun _ => σ) slack sign j u = (G.room sign j).lower u := by
  simp [nestLow, h]

/-- The lower heights of the later bands are positive. -/
theorem lower_pos_of_later (G : AngularGeometry P) {sign : Bool} {j : Fin m} (h : j.val ≠ 0) {u : ℝ}
    (late : G.commonStart < u) : 0 < (G.room sign j).lower u := by
  have h0 : 0 < j.val := Nat.pos_of_ne_zero h
  have edge := G.entering_boundary sign j h0 u late
  let p : Fin m := ⟨j.val - 1, by omega⟩
  have st : (G.room sign p).start < u := by rw [G.common_start]; exact late
  have small := (G.room sign p).collar_small u st
  change (G.room sign j).lower u = (G.room sign p).good u - (G.room sign p).collarWidth u at edge
  rw [edge]
  linarith [small.1, small.2]

/-- Close bands from a bound of the gaps by a power of the height.
Source: `02-flags.tex:352–407,581–697,729–774`; `03-separation.tex:114–147,276–277`;
`04-calculus.tex:46–77,675–687,927–1004`. -/
theorem exists_gapBoundLevels {K K₂ Cg : ℝ} {ε : Fin m → ℝ} {q T : ℕ} (K0 : 0 < K) (K₂0 : 0 < K₂)
    (ε0 : ∀ j, 0 < ε j) (Cg0 : 0 ≤ Cg) (deep : 2 * (q + 1) + 6 ≤ T) :
    ∃ X₀ Y : ℝ, 1 ≤ X₀ ∧ 1 ≤ Y ∧ ∀ {P : FreePath F} {c : ContourSettings m} {D₀ : BandDetermination P} {G G₂ : AngularGeometry P} {s : ℝ},
    G.constant = K → G₂.constant = K₂ → G₂.epsilon = ε → G₂.bufferPower = q →
    ∀ (whole : D₀.domain = univ) (pathStart : P.start ≤ s)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ c.weight)
    {p₂ : ℝ} (lower₂ : c.power < p₂) (commonG : G.commonStart = s) (common₂ : G₂.commonStart = s)
    (det₂ : G₂.determination = fun _ _ => D₀) (weight₂ : G₂.sideWeight = c.weight) (power₂ : G₂.sidePower = p₂)
    (join₂ : G₂.epsilon = fun j => 2 * c.join j)
    (nested : ∀ u, s < u → ∀ sign j,
      (G₂.room sign j).side u + 2 * (G₂.room sign j).sideWidth u ≤ (G.room sign j).side u ∧
        (G.room sign j).good u + (G₂.room sign j).collarWidth u ≤ (G₂.room sign j).good u)
    (large₂ : ∀ u, s < u → ∀ l, sideFloor m c.weight c.power p₂ ≤ P.referenceLog l u)
    {s₁ : ℝ} (later₁ : s ≤ s₁) (small : ∀ u, s₁ < u → G₂.error.value u ≤ 1 / 100)
    (rates : ∀ u, s₁ < u → ∀ i, X₀ ≤ P.rate i u) (refs : ∀ u, s₁ < u → ∀ i, Y ≤ P.referenceLog i u)
    {σ : ℝ → ℝ} (σPos : ∀ u, 0 < σ u) (σCont : Continuous σ)
    (σSize : ∀ u, σ u ≤ firstSlackSize Cg T)
    (S : Bool → Fin m → BandDetermination P)
    (inside : ∀ sign j, heightRegion (nestLow G (fun _ => σ) (firstSlack G₂ σ) sign j) (G.room sign j).side s₁ sign ⊆
      (S sign j).domain)
    (gaps : ∀ sign j z, z ∈ heightRegion (nestLow G (fun _ => σ) (firstSlack G₂ σ) sign j) (G.room sign j).side s₁ sign →
      (0 < signedHeight sign z ∨ (j.val = 0 ∧ signedHeight sign z < 0)) → ∀ i, j ≤ i → ∀ r ≤ 2,
        ‖iteratedDeriv r (backgroundGap (S sign j) D₀ z.re i) z.im‖ ≤ Cg * |z.im| ^ (T - 1))
    (logs : ∀ sign j z, z ∈ heightRegion (nestLow G (fun _ => σ) (firstSlack G₂ σ) sign j) (G.room sign j).side s₁ sign →
      ∀ i, j ≤ i → ‖(S sign j).logarithm i z - D₀.logarithm i z‖ ≤
        min (sideTolerance m c.weight / (1 + P.referenceLog j z.re) ^ 6) (c.join j / (4 * P.rate j z.re)))
    {A : ℝ} (hA : 0 ≤ A) (rows : ∀ u, s₁ < u → RowBounds F P A u),
    Nonempty (CloseBands c D₀ s₁ G G₂ S (nestLow G (fun _ => σ) (firstSlack G₂ σ)) (fun _ => σ)) := by
  classical
  -- one rate for the slacks of the bands
  obtain ⟨X₀, X₀1, slacks⟩ := exists_bandSlack (F := F) (K := K) (K₂ := K₂) (Cg := Cg) (ε := ε) (q := q) (T := T)
    K0 K₂0 ε0 Cg0 deep
  refine ⟨X₀, (8 * (2 * Cg) * 4 ^ (T - 2 + 1)) ^ 2 + 1, X₀1, by nlinarith [sq_nonneg (8 * (2 * Cg) * 4 ^ (T - 2 + 1))],
    ?_⟩
  intro P c D₀ G G₂ s hK hK₂ hε hq whole pathStart dominance p₂ lower₂ commonG common₂ det₂ weight₂ power₂ join₂ nested
    large₂ s₁ later₁ small rates refs σ σPos σCont σSize S inside gaps logs A hA rows
  let J := T - 2
  let β0 := 2 * Cg
  have hβ0 : 0 ≤ β0 := by positivity
  let s' := s₁
  have hs₁ : s₁ ≤ s' := le_rfl
  have later : s ≤ s' := later₁
  have hsR : ∀ u, s' < u → ∀ i, X₀ ≤ P.rate i u := rates
  have hsF : ∀ u, s' < u → ∀ i, (8 * β0 * 4 ^ (J + 1)) ^ 2 + 1 ≤ P.referenceLog i u := refs
  have hsE : ∀ u, s' < u → G₂.error.value u ≤ 1 / 100 := small
  show Nonempty (CloseBands c D₀ s' G G₂ S (nestLow G (fun _ => σ) (firstSlack G₂ σ)) (fun _ => σ))
  set low := nestLow G (fun _ => σ) (firstSlack G₂ σ) with hlow
  have lowCont (sign : Bool) (j : Fin m) : Continuous (low sign j) := by
    rw [hlow]
    unfold nestLow
    by_cases h : j.val = 0
    · simp only [h, if_true]
      exact (σCont.neg.sub (continuous_const.mul (firstSlack_continuous G₂ σCont j)))
    · simp only [h, if_false]
      exact (G.room sign j).continuous_lower
  -- the region at the later start lies in the region at the first one
  have region_mono {sign : Bool} {j : Fin m} {z : ℂ}
      (hz : z ∈ heightRegion (low sign j) (G.room sign j).side s' sign) :
      z ∈ heightRegion (low sign j) (G.room sign j).side s₁ sign :=
    ⟨hs₁.trans_lt hz.1, hz.2⟩
  have regionOpen (sign : Bool) (j : Fin m) : IsOpen (heightRegion (low sign j) (G.room sign j).side s' sign) :=
    heightRegion_open (lowCont sign j) (G.room sign j).continuous_side s' sign
  -- heights in a region
  have pointOf {sign : Bool} {j : Fin m} {u t : ℝ}
      (hz : atHeight sign u t ∈ heightRegion (low sign j) (G.room sign j).side s' sign) :
      s' < u ∧ low sign j u < t ∧ t < (G.room sign j).side u := by
    have h := hz
    simp only [heightRegion, Set.mem_setOf_eq, re_atHeight', signedHeight_atHeight'] at h
    exact h
  -- the gap bounds at points of the region off the real ray
  have gapAt {sign : Bool} {j : Fin m} {u t : ℝ}
      (hz : atHeight sign u t ∈ heightRegion (low sign j) (G.room sign j).side s' sign) (ht : t ≠ 0) :
      ∀ i, j ≤ i → ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap (S sign j) D₀ u i) (lateralSign sign * t)‖ ≤
        Cg * |t| ^ (T - 1) := by
    intro i ji r hr
    obtain ⟨hu, lo, hi⟩ := pointOf hz
    have side : 0 < signedHeight sign (atHeight sign u t) ∨
        (j.val = 0 ∧ signedHeight sign (atHeight sign u t) < 0) := by
      rw [signedHeight_atHeight']
      rcases lt_or_gt_of_ne ht with neg | pos
      · right
        refine ⟨?_, neg⟩
        by_contra h
        have lowPos := lower_pos_of_later G (sign := sign) h (by rw [commonG]; exact later.trans_lt hu)
        rw [hlow, nestLow_later h] at lo
        linarith
      · exact Or.inl pos
    have h := gaps sign j _ (region_mono hz) side i ji r hr
    rwa [re_atHeight', im_atHeight', abs_mul, lateralSign_abs, one_mul] at h
  -- at the real ray the gaps vanish to second order
  have axis {sign : Bool} {j : Fin m} {u : ℝ}
      (hz : atHeight sign u 0 ∈ heightRegion (low sign j) (G.room sign j).side s' sign) :
      ∀ i, j ≤ i → ∀ r ≤ 2, iteratedDeriv r (backgroundGap (S sign j) D₀ u i) 0 = 0 := by
    intro i ji r hr
    have real : atHeight sign u 0 = (u : ℂ) := by simp [atHeight]
    have hS : (u : ℂ) ∈ (S sign j).domain := by rw [← real]; exact inside sign j (region_mono hz)
    have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), atHeight sign u t ∈ heightRegion (low sign j) (G.room sign j).side s' sign := by
      have cont : Continuous fun t : ℝ => atHeight sign u t := by
        unfold atHeight
        fun_prop
      exact nhdsWithin_le_nhds ((cont.tendsto 0).eventually ((regionOpen sign j).mem_nhds hz))
    refine backgroundGap_axis_zero (S sign j) D₀ whole hS sign i r (C := Cg) (e := T - 1) (by omega) ?_
    filter_upwards [near, self_mem_nhdsWithin] with t ht pos
    have pos' : 0 < t := pos
    have h := gapAt ht pos'.ne' i ji r hr
    rwa [abs_of_pos pos'] at h
  -- the bounds of the slacks
  have slackAt {sign : Bool} {j : Fin m} {u t : ℝ}
      (hz : atHeight sign u t ∈ heightRegion (low sign j) (G.room sign j).side s' sign) :
      Cg * |t| ^ (T - 1) ≤ 1 ∧
        (t < innerLow (fun _ => σ) G₂ sign j u → Cg * |t| ^ (T - 1) ≤ (firstSlack G₂ σ j u / 8) ^ 2) ∧
        ((G₂.room sign j).side u < t → Cg * |t| ^ (T - 1) ≤ (upperSlack G₂ j u / 8) ^ 2) := by
    obtain ⟨hu, lo, hi⟩ := pointOf hz
    have hs : s < u := later.trans_lt hu
    have rate : ∀ i, X₀ ≤ P.rate i u := hsR u hu
    -- a floor below the slack of the first band, for the bounds above the real ray
    let floor' : Bool → ℝ → ℝ := fun _ v => min (σ v) (lowerSlack G₂ ⟨0, P.smallestNode.pos⟩ v / 2)
    have floor'Pos : ∀ sign v, 0 < floor' sign v := fun _ v => lt_min (σPos v) (half_pos (costSlack_pos _))
    have floor'Le : ∀ sign (j : Fin m), j.val = 0 → ∀ v, floor' sign v ≤ lowerSlack G₂ j v / 2 := by
      intro sign j hj v
      have e : j = ⟨0, P.smallestNode.pos⟩ := Fin.ext hj
      rw [e]
      exact min_le_right _ _
    by_cases h : j.val = 0
    · have e1 : low sign j u = -(3 * σ u) := by rw [hlow]; exact nestLow_first h u
      rw [e1] at lo
      have first : firstSlack G₂ σ j u = σ u := by simp [firstSlack, h]
      have st₂ : (G₂.room sign j).start < u := by rw [G₂.common_start, common₂]; exact hs
      have o := (G₂.room sign j).ordered u st₂
      have cw := (G₂.room sign j).collar_small u st₂
      have cp := (G₂.room sign j).collar_positive u st₂
      have sw := (G₂.room sign j).side_positive u st₂
      by_cases tpos : 0 < t
      · have loOld : nestLow G floor' (lowerSlack G₂) sign j u < t := by
          have e2 : nestLow G floor' (lowerSlack G₂) sign j u = -floor' sign u - 2 * lowerSlack G₂ j u := by
            simp [nestLow, h]
          rw [e2]
          have p1 := floor'Pos sign u
          have p2 : 0 < lowerSlack G₂ j u := costSlack_pos _
          linarith
        obtain ⟨one, -, highZone⟩ := slacks G G₂ hK hK₂ hε hq commonG common₂ floor'Pos floor'Le u hs rate sign j t
          loOld hi (nested u hs sign j).2
        refine ⟨one, fun below => ?_, highZone⟩
        have innerNeg : innerLow (fun _ => σ) G₂ sign j u ≤ 0 := by
          have hsl : innerLow (fun _ => σ) G₂ sign j u = max (-((G₂.room sign j).side u / 4)) (-σ u) := by
            simp [innerLow, h]
          rw [hsl]
          exact max_le (by linarith) (by linarith [σPos u])
        linarith
      · have abs_le : |t| ≤ 3 * σ u := by
          rw [abs_le]
          constructor <;> linarith
        have p := power_le_firstSlack Cg0 (by omega) (σPos u).le (σSize u) abs_le
        have σ1 : σ u ≤ 1 := (σSize u).trans (min_le_left _ _)
        have sq1 : (σ u / 8) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ σ u / 8 := by linarith [σPos u]
          have h1 : σ u / 8 ≤ 1 := by linarith
          nlinarith
        refine ⟨p.trans sq1, fun _ => by rw [first]; exact p, fun above => ?_⟩
        exfalso
        have : 0 < (G₂.room sign j).side u := by linarith
        linarith
    · have loOld : nestLow G floor' (lowerSlack G₂) sign j u < t := by
        rw [hlow, nestLow_later h] at lo
        rw [nestLow_later h]
        exact lo
      obtain ⟨one, lowZone, highZone⟩ := slacks G G₂ hK hK₂ hε hq commonG common₂ floor'Pos floor'Le u hs rate sign j t
        loOld hi (nested u hs sign j).2
      refine ⟨one, fun below => ?_, highZone⟩
      have first : firstSlack G₂ σ j u = lowerSlack G₂ j u := by simp [firstSlack, h]
      have innerEq : innerLow floor' G₂ sign j u = innerLow (fun _ => σ) G₂ sign j u := by
        simp [innerLow, h]
      rw [first]
      exact lowZone (by rw [innerEq]; exact below)
  have JT : J + 1 = T - 1 := by show T - 2 + 1 = T - 1; omega
  refine closeBands_of_nested pathStart dominance lower₂ commonG common₂ det₂ weight₂ power₂ join₂ nested
      large₂ later (fun u hu => hsE u hu) (J := J) (show 2 ≤ T - 2 by omega) (β0 := β0) hβ0 hA (fun u hu => rows u (hs₁.trans_lt hu)) ?_
      (fun _ => σ) S (fun _ u => σPos u) (fun _ => σCont) (firstSlack G₂ σ) (firstSlack_pos G₂ σPos)
      (firstSlack_continuous G₂ σCont) (fun j u hj => by simp [firstSlack, hj])
      (fun j u => firstSlack_le_one G₂ σSize j u) (fun sign j z hz => inside sign j (region_mono hz))
      ?_ ?_ ?_ ?_ ?_ (fun sign j z hz i ji => logs sign j z (region_mono hz) i ji)
  · -- numeric
    intro u hu i
    have big := hsF u hu i
    have f0 : 0 ≤ P.referenceLog i u := le_trans (by positivity) big
    have a0 : 0 ≤ 8 * β0 * 4 ^ (J + 1) := mul_nonneg (mul_nonneg (by norm_num) hβ0) (by positivity)
    have sq : 8 * β0 * 4 ^ (J + 1) ≤ Real.sqrt (P.referenceLog i u) := by
      calc 8 * β0 * 4 ^ (J + 1) = Real.sqrt ((8 * β0 * 4 ^ (J + 1)) ^ 2) := (Real.sqrt_sq a0).symm
        _ ≤ Real.sqrt (P.referenceLog i u) := Real.sqrt_le_sqrt (by linarith)
    calc 8 * β0 * 4 ^ (J + 1) * Real.sqrt (P.referenceLog i u)
        ≤ Real.sqrt (P.referenceLog i u) * Real.sqrt (P.referenceLog i u) :=
          mul_le_mul_of_nonneg_right sq (Real.sqrt_nonneg _)
      _ = P.referenceLog i u := Real.mul_self_sqrt f0
  · -- jets
    intro sign j u t hz i ji r hr
    by_cases ht : t = 0
    · subst ht
      rw [mul_zero, axis hz i ji r hr, norm_zero]
      exact zero_le_one
    · exact (gapAt hz ht i ji r hr).trans (slackAt hz).1
  · -- below the inner edge
    intro sign j u t hz below i ji r hr
    by_cases ht : t = 0
    · subst ht
      rw [mul_zero, axis hz i ji r hr, norm_zero]
      positivity
    · exact (gapAt hz ht i ji r hr).trans ((slackAt hz).2.1 below)
  · -- above the side
    intro sign j u t hz above i ji r hr
    by_cases ht : t = 0
    · subst ht
      rw [mul_zero, axis hz i ji r hr, norm_zero]
      positivity
    · exact (gapAt hz ht i ji r hr).trans ((slackAt hz).2.2 above)
  · -- flat at the real ray
    intro sign j u hu i ji
    have real : atHeight sign u 0 = (u : ℂ) := by simp [atHeight]
    have hz : atHeight sign u 0 ∈ heightRegion (low sign j) (G.room sign j).side s' sign := by rw [real]; exact hu
    have zero := axis hz i ji 0 (by norm_num)
    have one := axis hz i ji 1 (by norm_num)
    have hS : (u : ℂ) ∈ (S sign j).domain := inside sign j (region_mono hu)
    have hD : (u : ℂ) ∈ D₀.domain := by rw [whole]; exact mem_univ _
    have value : (S sign j).background u i = D₀.background u i := by
      have h := zero
      simp only [iteratedDeriv_zero] at h
      rw [backgroundGap_zero] at h
      exact sub_eq_zero.mp h
    refine ⟨value, fderiv_eq_of_axis (S sign j) D₀ hS hD i ?_ one⟩
    -- agreement on the real line near the point
    have nearReal : ∀ᶠ t : ℝ in 𝓝 u, ((t : ℝ) : ℂ) ∈ heightRegion (low sign j) (G.room sign j).side s' sign :=
      (Complex.continuous_ofReal.tendsto u).eventually ((regionOpen sign j).mem_nhds hu)
    filter_upwards [nearReal] with t ht
    have hzt : atHeight sign t 0 ∈ heightRegion (low sign j) (G.room sign j).side s' sign := by
      rw [show atHeight sign t 0 = (t : ℂ) by simp [atHeight]]
      exact ht
    have h := axis hzt i ji 0 (by norm_num)
    simp only [iteratedDeriv_zero] at h
    rw [backgroundGap_zero] at h
    exact sub_eq_zero.mp h
  · -- the dependent nodes
    intro sign j z hz upward i ji _
    have hl : lateralSign sign * signedHeight sign z = z.im := by
      cases sign <;> simp [signedHeight, lateralSign]
    have zr : atHeight sign z.re (signedHeight sign z) = z := by
      apply Complex.ext
      · simp [atHeight]
      · rw [im_atHeight', hl]
    have hz' : atHeight sign z.re (signedHeight sign z) ∈ heightRegion (low sign j) (G.room sign j).side s' sign := by
      rw [zr]; exact hz
    have gapEq : (S sign j).background z i - D₀.background z i =
        backgroundGap (S sign j) D₀ z.re i (lateralSign sign * signedHeight sign z) := by
      have e : ((z.re : ℂ) + Complex.I * ((lateralSign sign * signedHeight sign z : ℝ) : ℂ)) = z := by
        rw [hl, mul_comm]
        exact Complex.re_add_im z
      simp only [backgroundGap, e]
    rw [gapEq]
    rcases upward.lt_or_eq with pos | zero
    · have h := gapAt hz' pos.ne' i ji 0 (by norm_num)
      rw [iteratedDeriv_zero, abs_of_pos pos] at h
      rw [JT]
      calc _ ≤ Cg * signedHeight sign z ^ (T - 1) := h
        _ = β0 / 2 * signedHeight sign z ^ (T - 1) := by simp only [β0]; ring
    · rw [← zero] at hz' ⊢
      have h := axis hz' i ji 0 (by norm_num)
      rw [iteratedDeriv_zero] at h
      rw [mul_zero, h, norm_zero]
      simp

end Hilbert16.CleanRoom
