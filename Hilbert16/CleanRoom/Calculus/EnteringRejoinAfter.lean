import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.EnteringRejoinContour
import Hilbert16.CleanRoom.Calculus.EnteringRejoinOne
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedCosts
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedError
import Hilbert16.CleanRoom.Calculus.SideRoomsAtLargerConstant
import Hilbert16.CleanRoom.Calculus.SmallerSideRooms
import Hilbert16.CleanRoom.Calculus.TerminalFreeGoodHeight
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Rooms
import Hilbert16.Separation.GoodPhase
/-! # The prescribed good collar on a forward trial range

After the side phase has reached the prescribed level with room for its
buffer, the old trial supports the canonical entering collar at the
smaller angle. The rejoined rooms restrict the original determinations.
Source: `02-flags.tex:581–619,636–697`; `03-separation.tex:115–124`;
`04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.FlagContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Reserve the fixed increase in the later-scale costs of the moved
collar. The same modulus bounds the unchanged rooms. -/
def rejoinedError (e : VanishingModulus) : VanishingModulus where
  value u := Real.exp 2 * e.value u
  nonnegative u := mul_nonneg (Real.exp_pos _).le (e.nonnegative u)
  tends_zero := by
    simpa only [mul_zero] using tendsto_const_nhds.mul e.tends_zero

theorem error_le_rejoinedError (e : VanishingModulus) (u : ℝ) :
    e.value u ≤ (rejoinedError e).value u := by
  change e.value u ≤ Real.exp 2 * e.value u
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)) (e.nonnegative u)

/-- Place the canonical collar at a prescribed angle on the later range.
There is one geometry constant, chosen before the column, and the same
side and determination are used at every column of that range. -/
theorem AngularGeometry.exists_rejoin_from (G : AngularGeometry P) (p : Fin m) {s S ε M : ℝ}
    (start : G.commonStart ≤ s) (cut : s ≤ S)
    (closed : s < S ∨ (p.val + 1 = m ∧ FollowsFreeRules P)) (ε0 : 0 < ε) (angleSmall : 4 * ε ≤ G.epsilon p)
    (larger : G.constant ≤ M) (four : 4 ≤ M) (factor : 2 * Real.exp 1 ≤ M)
    (error : ∀ u > s, G.error.value u ≤ 1 / 100)
    (fast : ∀ u > s, 2 ≤ P.rate p u ∧ 4 * G.epsilon p ≤ P.rate p u)
    (side : ∀ sign u, s < u →
      P.rate p u * Real.cos (signedPhase G sign p p u ((G.room sign p).side u)) ≤ ε / 4)
    (bufferSmall : ∀ sign u, s < u → (G.room sign p).sideWidth u ≤ ε / (8 * (P.rate p u) ^ 2)) :
    ∃ H : AngularGeometry P, H.commonStart = S ∧ H.determination = G.determination ∧
      H.sideWeight = G.sideWeight ∧ H.sidePower = G.sidePower ∧
      H.epsilon = (fun j => if j = p then ε else G.epsilon j) ∧ H.constant = M ∧
      H.error = rejoinedError G.error ∧ H.jetOrder = G.jetOrder ∧ H.polylogPower = G.polylogPower ∧
      H.bufferPower = G.bufferPower ∧ (∀ sign j, (H.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j, (H.room sign j).side = (G.room sign j).side ∧
        (∀ u, (H.room sign j).sideWidth u = G.constant / M * (G.room sign j).sideWidth u) ∧
        (∀ u, (H.room sign j).upper u = (G.room sign j).side u +
          (G.constant / M) * ((G.room sign j).upper u - (G.room sign j).side u))) ∧
      (∀ sign j, j.val = 0 → (H.room sign j).lower = (G.room sign j).lower) ∧
      (∀ sign j, j.val ≠ p.val + 1 → (H.room sign j).lower = (G.room sign j).lower) ∧
      (∀ sign j, j ≠ p → (H.room sign j).good = (G.room sign j).good ∧
        (H.room sign j).collarWidth = (G.room sign j).collarWidth) ∧
      ∀ sign u, S < u →
        (H.room sign p).collarWidth u = ε / (4 * (P.rate p u) ^ 2) ∧
        (G.room sign p).good u + (G.room sign p).collarWidth u <
          (H.room sign p).good u - (H.room sign p).collarWidth u := by
  obtain ⟨B, _, bM, bStart, bDet, bWeight, bPower, bAngle, bErr, bOrder, bLog, bBuf, bInside, bRooms⟩ :=
    Hilbert16.OneRateLayers.PathSupply.AngularGeometry.enlargeConstant_retainingSide G M larger
  have bCut : B.commonStart ≤ S := bStart.trans_le (start.trans cut)
  let B₀ := (AngularGeometry.withLargerError B (rejoinedError G.error) (fun u => by rw [bErr]; exact error_le_rejoinedError _ _)).restrictStart S bCut
  have b₀Inside (sign : Bool) (j : Fin m) : (B₀.room sign j).domain ⊆ (G.room sign j).domain :=
    fun z hz => bInside sign j (AngularGeometry.restrictStart_domain_subset _ S bCut hz)
  have started (sign : Bool) {u : ℝ} (hu : s < u) : (G.room sign p).start < u :=
    (G.common_start sign p).trans_lt (start.trans_lt hu)
  have rate {u : ℝ} (hu : s < u) : 0 < P.rate p u := by linarith [(fast u hu).1]
  have rateClosed (u : ℝ) (hu : u ∈ Ici S) : 2 ≤ P.rate p u := by
    have closedRate : IsClosed {v | (2 : ℝ) ≤ P.rate p v} :=
      isClosed_le continuous_const (rate_continuous P p)
    apply closure_minimal (fun v hv => (fast v hv).1) closedRate
    change u ∈ closure (Ioi s)
    rw [closure_Ioi]
    exact cut.trans hu
  have widthCont : ContinuousOn (fun u => ε / (4 * (P.rate p u) ^ 2)) (Ici S) :=
    continuousOn_const.div (continuousOn_const.mul ((rate_continuous P p).continuousOn.pow 2))
      (fun _ hu => by have := rateClosed _ hu; positivity)
  have selectors (sign : Bool) := exists_rejoined_good_contour G sign p start ε0 angleSmall
    (fun u hu => (error u hu).trans (by norm_num)) (side sign)
  choose g gSmooth gFits using selectors
  have extension : ∃ good : Bool → ℝ → ℝ, (∀ sign, Continuous (good sign)) ∧
      ∀ sign u, S < u → good sign u = g sign u := by
    rcases closed with strict | ⟨terminal, rules⟩
    · exact ⟨fun sign => frz (g sign) S,
        fun sign => frz_continuous (gSmooth sign).continuousOn strict,
        fun _ _ hu => frz_of_le hu.le⟩
    · refine ⟨fun _ => terminalFreeGoodHeight ε, fun _ => terminalFreeGoodHeight_continuous ε, ?_⟩
      intro sign u hu
      have past := cut.trans_lt hu
      obtain ⟨lower, upper, phase0, phaseTop, angle⟩ := gFits sign u past
      have B := (G.room sign p).ordered u (started sign past)
      have good0 := ((G.room sign p).collar_small u (started sign past)).1
      have collar0 := (G.room sign p).collar_positive u (started sign past)
      have side0 := (G.room sign p).side_positive u (started sign past)
      have narrow0 : 0 ≤ ε / (4 * (P.rate p u) ^ 2) := by positivity
      have buffer0 : 0 ≤ ε / (8 * (P.rate p u) ^ 2) := by positivity
      have inside := (atHeight_mem_band_iff (G.room sign p) u (g sign u)).mpr
        ⟨started sign past, by linarith only [B.1, lower, collar0, narrow0],
          by linarith only [B.2.2, upper, side0, narrow0, buffer0]⟩
      exact (eq_terminalFreeGoodHeight G rules terminal inside (by linarith only [lower, good0, collar0, narrow0])
        ((error u past).trans (by norm_num)) (fast u past).1 ⟨phase0, phaseTop⟩ angle).symm
  obtain ⟨good, goodCont, good_eq⟩ := extension
  let width (_ : Bool) := frz (fun u => ε / (4 * (P.rate p u) ^ 2)) S
  have widthContinuous (sign : Bool) : Continuous (width sign) :=
    widthCont.comp_continuous (continuous_id.max continuous_const) fun u => le_max_right u S
  have width_eq (sign : Bool) {u : ℝ} (hu : S < u) :
      width sign u = ε / (4 * (P.rate p u) ^ 2) := frz_of_le hu.le
  have smooth (sign : Bool) : ContDiffOn ℝ (⊤ : ℕ∞) (good sign) (Ioi S) :=
    ((gSmooth sign).mono (Ioi_subset_Ioi cut)).congr (fun _ hu => good_eq sign _ hu)
  have placement (sign : Bool) {u : ℝ} (hu : S < u) :
      (G.room sign p).good u + (G.room sign p).collarWidth u < good sign u - width sign u ∧
      good sign u + width sign u + ε / (8 * (P.rate p u) ^ 2) < (G.room sign p).side u ∧
      0 < signedPhase G sign p p u (good sign u) ∧
      signedPhase G sign p p u (good sign u) < Real.pi / 2 ∧
      Real.cos (signedPhase G sign p p u (good sign u)) = ε / P.rate p u := by
    rw [width_eq sign hu, good_eq sign _ hu]
    exact gFits sign u (cut.trans_lt hu)
  have width0 (sign : Bool) {u : ℝ} (hu : S < u) : 0 < width sign u := by
    rw [width_eq sign hu]
    have := rate (cut.trans_lt hu)
    positivity
  have oldGood (sign : Bool) {u : ℝ} (hu : S < u) : (G.room sign p).good u < good sign u := by
    linarith [(placement sign hu).1, (G.room sign p).collar_positive u (started sign (cut.trans_lt hu)), width0 sign hu]
  have signCos (sign : Bool) (u v : ℝ) :
      Real.cos (((B₀.determination sign p).logarithm p (atHeight sign u v)).im) =
        Real.cos (signedPhase G sign p p u v) := by
    change Real.cos (((B.determination sign p).logarithm p (atHeight sign u v)).im) = _
    rw [bDet]
    cases sign <;> simp [signedPhase, lateralSign, Real.cos_neg]
  have basePlacement (sign : Bool) (u : ℝ) (hu : S < u) :
      (B₀.room sign p).good u ≤ good sign u ∧
      (B₀.room sign p).good u - (B₀.room sign p).collarWidth u ≤ good sign u - width sign u ∧
      good sign u + width sign u < (B₀.room sign p).side u - (B₀.room sign p).sideWidth u := by
    obtain ⟨_, bg, bs, bw, bwidth, _⟩ := bRooms sign p
    change (B.room sign p).good u ≤ _ ∧ (B.room sign p).good u - (B.room sign p).collarWidth u ≤ _ ∧
      _ < (B.room sign p).side u - (B.room sign p).sideWidth u
    rw [bg, bs, bw, bwidth]
    have ws := (G.room sign p).side_positive u (started sign (cut.trans_lt hu))
    have ratio : G.constant / M ≤ 1 := (div_le_one (by linarith)).mpr larger
    have ws' := mul_le_mul_of_nonneg_right ratio ws.le
    refine ⟨(oldGood sign hu).le, ?_, ?_⟩
    · linarith [(placement sign hu).1, (G.room sign p).collar_positive u (started sign (cut.trans_lt hu))]
    · linarith [(placement sign hu).2.1, bufferSmall sign u (cut.trans_lt hu)]
  have narrow (sign : Bool) (u : ℝ) (hu : S < u) : 0 < width sign u ∧ width sign u < good sign u / 4 := by
    refine ⟨width0 sign hu, ?_⟩
    have big := fast u (cut.trans_lt hu)
    have Λ0 := rate (cut.trans_lt hu)
    have old := AngularGeometry.rate_inv_le_good G sign p (start.trans_lt (cut.trans_lt hu)) (error u (cut.trans_lt hu)) big.1 big.2
    have epsRate : ε < P.rate p u := by linarith [G.epsilon_positive p]
    have widthLt : ε / (4 * (P.rate p u) ^ 2) < (1 / P.rate p u) / 4 := by
      have h := div_lt_div_of_pos_right epsRate (show 0 < 4 * (P.rate p u) ^ 2 by positivity)
      convert h using 1
      field_simp [Λ0.ne']
    rw [width_eq sign hu]
    exact widthLt.trans_le (div_le_div_of_nonneg_right (old.trans (oldGood sign hu).le) (by norm_num))
  have sizes (sign : Bool) (u : ℝ) (hu : S < u) :
      ε / (B₀.constant * (P.rate p u) ^ 2) ≤ width sign u ∧
      width sign u ≤ B₀.constant * ε / (P.rate p u) ^ 2 ∧ width sign u ≤ ε / (4 * (P.rate p u) ^ 2) := by
    change ε / (B.constant * (P.rate p u) ^ 2) ≤ _ ∧ _ ≤ B.constant * ε / (P.rate p u) ^ 2 ∧ _
    rw [bM, width_eq sign hu]
    have Λ0 := rate (cut.trans_lt hu)
    refine ⟨div_le_div_of_nonneg_left ε0.le (by positivity)
      (mul_le_mul_of_nonneg_right four (sq_nonneg _)), ?_, le_rfl⟩
    rw [show ε / (4 * (P.rate p u) ^ 2) = (ε / 4) / (P.rate p u) ^ 2 by rw [div_div]]
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right four ε0.le, ε0]) (sq_nonneg _)
  have point (sign : Bool) {u : ℝ} (hu : S < u) : atHeight sign u (good sign u) ∈ (G.room sign p).domain := by
    have past := started sign (cut.trans_lt hu)
    have ord := (G.room sign p).ordered u past
    have w0 := (G.room sign p).collar_positive u past
    have s0 := (G.room sign p).side_positive u past
    exact (atHeight_mem_band_iff _ _ _).mpr ⟨past, by linarith [ord.1, oldGood sign hu],
      by
        have h : 0 ≤ ε / (8 * (P.rate p u) ^ 2) := by positivity
        linarith [ord.2.2, (placement sign hu).2.1, width0 sign hu]⟩
  have owning (sign : Bool) (z : ℂ) (hz : z ∈ (B₀.room sign p).domain)
      (hw : |signedHeight sign z - good sign z.re| < width sign z.re) :
      ((B₀.determination sign p).scale p z).re ≤ B₀.constant * ε * P.joinCost p z.re := by
    have hu : S < z.re := hz.1
    have zin := b₀Inside sign p hz
    have rate0 := rate (cut.trans_lt hu)
    have estimate := own_cost_at_rejoined_collar G ε0 zin (point sign hu) (placement sign hu).2.2.2.2
      (hw.le.trans_eq (width_eq sign hu)) ((error z.re (cut.trans_lt hu)).trans (by norm_num))
    change ((B.determination sign p).scale p z).re ≤ B.constant * ε * P.joinCost p z.re
    rw [bDet, bM]
    exact estimate.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right factor ε0.le)
      (div_pos (Real.exp_pos _) rate0).le)
  have later (sign : Bool) (i : Fin m) (z : ℂ) (hi : p < i) (hz : z ∈ (B₀.room sign p).domain)
      (hw : |signedHeight sign z - good sign z.re| < width sign z.re) :
      |((B₀.determination sign p).scale i z).re| ≤ B₀.error.value z.re * P.joinCost p z.re := by
    have hu : S < z.re := hz.1
    have over : (G.room sign p).good z.re ≤ signedHeight sign z := by
      linarith [(abs_lt.mp hw).1, (placement sign hu).1, (G.room sign p).collar_positive z.re (started sign (cut.trans_lt hu))]
    change |((B.determination sign p).scale i z).re| ≤ (rejoinedError G.error).value z.re * P.joinCost p z.re
    rw [bDet]
    exact later_cost_at_rejoined_collar G hi (b₀Inside sign p hz) over ((error z.re (cut.trans_lt hu)).trans (by norm_num))
  obtain ⟨H, hStart, hDet, hWeight, hPower, hAngles, hC, hErr, hJets, hLog, hBuf, hInside, hSides, hFirst, hLower, hOthers, hGood⟩ :=
    AngularGeometry.exists_rejoin_one_with_joins B₀ p ε ε0 good width goodCont
      smooth widthContinuous basePlacement narrow sizes
      (fun sign u hu => (signCos sign u _).trans (placement sign hu).2.2.2.2)
      (fun sign u hu => by
        change 0 < lateralSign sign * ((B.determination sign p).logarithm p (atHeight sign u (good sign u))).im ∧
          lateralSign sign * ((B.determination sign p).logarithm p (atHeight sign u (good sign u))).im < Real.pi / 2
        rw [bDet]
        exact ⟨(placement sign hu).2.2.1, (placement sign hu).2.2.2.1⟩) owning later
  refine ⟨H, hStart, hDet.trans bDet, hWeight.trans bWeight, hPower.trans bPower, ?_, hC.trans bM, hErr,
    hJets.trans bOrder, hLog.trans bLog, hBuf.trans bBuf, fun sign j => (hInside sign j).trans (b₀Inside sign j),
    ?_, fun sign j hj => (hFirst sign j hj).trans (bRooms sign j).1, ?_, ?_, ?_⟩
  · rw [hAngles]
    change (fun j => if j = p then ε else B.epsilon j) = _
    rw [bAngle]
  · intro sign j
    obtain ⟨hs, hw, hu⟩ := hSides sign j
    exact ⟨hs.trans (bRooms sign j).2.2.1, fun u =>
      (congrFun hw u).trans ((bRooms sign j).2.2.2.2.1 u), fun u =>
      (congrFun hu u).trans ((bRooms sign j).2.2.2.2.2 u)⟩
  · exact fun sign j notNext => (hLower sign j notNext).trans (bRooms sign j).1
  · intro sign j other
    obtain ⟨sameGood, sameCollar⟩ := hOthers sign j other
    exact ⟨sameGood.trans (bRooms sign j).2.1, sameCollar.trans (bRooms sign j).2.2.2.1⟩
  · intro sign u hu
    rw [(hGood sign).1, (hGood sign).2]
    exact ⟨width_eq sign hu, (placement sign hu).1⟩

/-- The good collar can be moved at a cut strictly after its preparation. -/
theorem AngularGeometry.exists_rejoin_after (G : AngularGeometry P) (p : Fin m) {s S ε M : ℝ}
    (start : G.commonStart ≤ s) (cut : s < S) (ε0 : 0 < ε) (angleSmall : 4 * ε ≤ G.epsilon p)
    (larger : G.constant ≤ M) (four : 4 ≤ M) (factor : 2 * Real.exp 1 ≤ M)
    (error : ∀ u > s, G.error.value u ≤ 1 / 100)
    (fast : ∀ u > s, 2 ≤ P.rate p u ∧ 4 * G.epsilon p ≤ P.rate p u)
    (side : ∀ sign u, s < u →
      P.rate p u * Real.cos (signedPhase G sign p p u ((G.room sign p).side u)) ≤ ε / 4)
    (bufferSmall : ∀ sign u, s < u → (G.room sign p).sideWidth u ≤ ε / (8 * (P.rate p u) ^ 2)) :
    ∃ H : AngularGeometry P, H.commonStart = S ∧ H.determination = G.determination ∧
      H.sideWeight = G.sideWeight ∧ H.sidePower = G.sidePower ∧
      H.epsilon = (fun j => if j = p then ε else G.epsilon j) ∧ H.constant = M ∧
      H.error = rejoinedError G.error ∧ H.jetOrder = G.jetOrder ∧ H.polylogPower = G.polylogPower ∧
      H.bufferPower = G.bufferPower ∧ (∀ sign j, (H.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j, (H.room sign j).side = (G.room sign j).side ∧
        (∀ u, (H.room sign j).sideWidth u = G.constant / M * (G.room sign j).sideWidth u) ∧
        (∀ u, (H.room sign j).upper u = (G.room sign j).side u +
          (G.constant / M) * ((G.room sign j).upper u - (G.room sign j).side u))) ∧
      (∀ sign j, j.val = 0 → (H.room sign j).lower = (G.room sign j).lower) ∧
      ∀ sign u, S < u →
        (H.room sign p).collarWidth u = ε / (4 * (P.rate p u) ^ 2) ∧
        (G.room sign p).good u + (G.room sign p).collarWidth u <
          (H.room sign p).good u - (H.room sign p).collarWidth u := by
  obtain ⟨H, a, b, c, d, e, f, g, h, i, j, k, l, o, _, _, q⟩ :=
    AngularGeometry.exists_rejoin_from G p start cut.le (Or.inl cut) ε0 angleSmall larger four factor
      error fast side bufferSmall
  exact ⟨H, a, b, c, d, e, f, g, h, i, j, k, l, o, q⟩

#print axioms AngularGeometry.exists_rejoin_from
#print axioms AngularGeometry.exists_rejoin_after

end Hilbert16.CleanRoom
