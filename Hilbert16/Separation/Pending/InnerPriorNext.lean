import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoupledPieceGrowth
import Hilbert16.Separation.Pending.CoupledValueNearBand
import Hilbert16.Separation.Pending.InnerGoodBandPiece
import Hilbert16.Separation.Pending.InnerGoodProxyDomain
import Hilbert16.Separation.Pending.OuterCoupledGrowth
/-!
The conclusion at an inner level, with the raw bound of the next band above
its good contour, is the prior growth at the next level.
Source: 03-separation.tex:443–447, 450–458.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private theorem logPlusNorm_add_le (a e : ℂ) :
    logPlusNorm (a + e) ≤ logPlusNorm a + Real.log (1 + ‖e‖) := by
  let A' : ℝ := max 1 ‖a‖
  have hA' : 1 ≤ A' := le_max_left _ _
  have ha : ‖a‖ ≤ A' := le_max_right _ _
  have he : 0 ≤ ‖e‖ := norm_nonneg _
  have hnorm : ‖a + e‖ ≤ A' * (1 + ‖e‖) := by
    calc
      ‖a + e‖ ≤ ‖a‖ + ‖e‖ := norm_add_le _ _
      _ ≤ A' * (1 + ‖e‖) := by nlinarith
  have hmax : max 1 ‖a + e‖ ≤ A' * (1 + ‖e‖) :=
    max_le (by nlinarith) hnorm
  have hpos : 0 < max 1 ‖a + e‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hApos : 0 < A' := lt_of_lt_of_le zero_lt_one hA'
  have hepos : 0 < 1 + ‖e‖ := by linarith
  calc
    logPlusNorm (a + e) = Real.log (max 1 ‖a + e‖) := rfl
    _ ≤ Real.log (A' * (1 + ‖e‖)) := Real.log_le_log hpos hmax
    _ = Real.log A' + Real.log (1 + ‖e‖) :=
      Real.log_mul hApos.ne' hepos.ne'
    _ = logPlusNorm a + Real.log (1 + ‖e‖) := rfl

private theorem logPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z := by
  unfold logPlusNorm
  exact Real.log_nonneg (le_max_left _ _)

private theorem absorb_log_constant {a K x L : ℝ}
    (hL : 0 ≤ L) (hx : 1 / 2 ≤ x) (hreserve : 2 * L ≤ K - a) :
    a * x + L ≤ K * x := by
  have hA : 0 ≤ K - a - 2 * L := by linarith
  have hX : 0 ≤ x - 1 / 2 := by linarith
  have h1 : 0 ≤ (K - a - 2 * L) * x := mul_nonneg hA (by linarith)
  have h2 : 0 ≤ (2 * L) * (x - 1 / 2) := mul_nonneg (by positivity) hX
  nlinarith

/- Proof sketch. `M := Q.inner_proxies hp`, `r := innerNext p q hq`. Take `s`
past both level constants `s₁` (growth) and `s₂` (safe), past readiness of
`M.far.threshold` (`Q.forward_ready hp`) and past `M.error.value ≤ 1`.
Let `z` be in the level-`r` good-contour domain, `sign := decide (0 ≤ z.im)`, so
`0 ≤ signedHeight sign z` and `signedHeight (!sign) z ≤ 0 < good`.
(1) If `signedHeight sign z < good_q^sign`, then `z` is in the level-`q`
good-contour domain and `hgrowth` gives `K₁ Re Ẑ_r + K₁ exceptional q`, and
`enteringExceptional r = exceptional q` by unfolding (`r.val = q.val + 1`).
(2) Otherwise `good_q ≤ signedHeight sign z < good_r`; then `z ∈ room sign r`
(lower edge `good_q - collar_q` by `entering_boundary`, upper edge by `ordered`),
`z ∈ coupledDomain sign p` (`r < p`, height `< good_r + collar_r`), and
`coupled_value_near_band` + `coupled_piece_growth` at `r` give
`K' Re Z_{r,r} + K' D_r + log (1 + commonBound)`; `M.scale_approximation` at
level `r` (`l = r`, `j = r`, proxy domain since heights are below the sides)
gives `Re Z_{r,r} ≤ Re (M.scale i r z) + 1`. The safe-column part is the same
with `hsafe` in case (1) and the safe conjunct of `coupled_piece_growth` in case (2). -/
set_option maxHeartbeats 0
/-- The conclusion at level `q` is the prior growth at level `q + 1`. -/
theorem innerPriorGrowth_within_next (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (hq1 : innerNext p q hq < p) {S_g S_s : ℝ}
    (hgrowth : InnerLevelGrowthWithin G (Q.inner_proxies hp) q hq S_g)
    (hsafe : InnerLevelSafeWithin G (Q.inner_proxies hp) q hq S_s) :
    InnerPriorGrowthWithin G (Q.inner_proxies hp) (innerNext p q hq) (max 1 (max S_g S_s)) := by
  let M := Q.inner_proxies hp
  let r := innerNext p q hq
  obtain ⟨Kg, sg, Hg, hKg, hsg, hsgle, hHg, hgrowth'⟩ := hgrowth
  obtain ⟨Ks, ss, Hs, hKs, hss, hssle, hHs, hsafe'⟩ := hsafe
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (M.error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let last : Fin m := ⟨m - 1, by have := p.isLt; omega⟩
  have hlast (P : FreePath F) : P.smallestNode = last := by
    apply Fin.ext
    have h := P.smallest_last
    dsimp [last]
    omega
  let H : RateThreshold m :=
    ⟨M.far.threshold.comparisons ++ [(.logarithm last, Real.exp U)]⟩
  have hHexpressions : ∀ e ∈ H.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ M.far.threshold.comparisons ++ [(.logarithm last, Real.exp U)] at he
    rcases List.mem_append.mp he with he | he
    · exact M.far.expressions e he
    · simp only [List.mem_singleton] at he
      subst e
      obtain ⟨e, he, hlog⟩ := A.logarithm_comparisons last
      exact ⟨e, he, hlog.symm⟩
  -- the thresholds of both inner statements and of the error position, read at the point
  let Hz : RateThreshold m := ⟨H.comparisons ++ Hg.comparisons ++ Hs.comparisons⟩
  let s := max 1 (max sg ss)
  let C' : ℝ := G.bounds.constant + ∑ l, |ell l|
  let L : ℝ := Real.log (1 + G.commonBound)
  let K : ℝ := Kg + Ks + C' + 2 * L + 1
  have hs : 0 ≤ s := by
    dsimp [s]
    exact le_trans (by norm_num) (le_max_left _ _)
  have hsone : 1 ≤ s := by
    dsimp [s]
    exact le_max_left _ _
  have hsgs : sg ≤ s := by
    dsimp [s]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hsss : ss ≤ s := by
    dsimp [s]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hC'nonneg : 0 ≤ C' := by
    have hsum : 0 ≤ ∑ l, |ell l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [C']
    exact add_nonneg G.bounds.constant_positive.le hsum
  have hCbC' : G.bounds.constant ≤ C' := by
    dsimp [C']
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    linarith [G.commonBound_positive]
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hKgK : Kg ≤ K := by
    dsimp [K]
    linarith [hKs, hC'nonneg, hL]
  have hKsK : Ks ≤ K := by
    dsimp [K]
    linarith [hKg, hC'nonneg, hL]
  have hC'K : C' ≤ K := by
    dsimp [K]
    linarith [hKg, hKs, hL]
  have hreserve : 2 * L ≤ K - C' := by
    dsimp [K]
    linarith [hKg, hKs]
  have hreserveSafe : 2 * L ≤ K - Ks := by
    dsimp [K]
    linarith [hKg, hC'nonneg, hL]
  have hreserveGrowth : 2 * L ≤ K - Kg := by
    dsimp [K]
    linarith [hKs, hC'nonneg, hL]
  have hclaims (i : ι) (z : ℂ)
      (hz : z ∈ innerGoodDomain (A.test i).geometry r)
      (hzwin : (A.test i).workingAnchor - R.backstep + s ≤ z.re)
      (hzr : Hz.Ready (A.test i).path z.re) :
      logPlusNorm (fullCoupledValue G i z) ≤
          K * (M.scale i r z).re + K * (1 + (A.test i).path.enteringExceptional r) ∧
        (∀ hsafeCol : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re,
          logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i r z).re + K) := by
    let geom := (A.test i).geometry
    have hzstart : geom.commonStart + s ≤ z.re := by
      linarith [(A.test i).geometry_backstep]
    have hanchor : (A.test i).workingAnchor - R.backstep ≤ z.re := by linarith
    change geom.commonStart < z.re ∧
      ∀ t, signedHeight t z < (geom.room t r).good z.re at hz
    have hcommon : geom.commonStart < z.re := by
      have h1 : geom.commonStart < geom.commonStart + s := by linarith [hsone]
      exact h1.trans_le hzstart
    have hstartRoom (t : Bool) (j : Fin m) : (geom.room t j).start < z.re := by
      rw [geom.common_start]
      exact hcommon
    let sign : Bool := decide (0 ≤ z.im)
    have hsignNonneg : 0 ≤ signedHeight sign z := by
      by_cases him : 0 ≤ z.im
      · simp [sign, signedHeight, lateralSign, him]
      · have himlt : z.im < 0 := lt_of_not_ge him
        simp [sign, signedHeight, lateralSign, him]
        linarith
    have hotherNonpos : signedHeight (!sign) z ≤ 0 := by
      by_cases him : 0 ≤ z.im
      · simp [sign, signedHeight, lateralSign, him]
      · have himlt : z.im < 0 := lt_of_not_ge him
        simp [sign, signedHeight, lateralSign, him]
        linarith
    have hgoodqpos (t : Bool) : 0 < (geom.room t q).good z.re :=
      ((geom.room t q).collar_small z.re (hstartRoom t q)).1
    by_cases hbelow : signedHeight sign z < (geom.room sign q).good z.re
    · have hbelowAll : ∀ t, signedHeight t z < (geom.room t q).good z.re := by
        intro t
        rcases (show t = sign ∨ t = !sign by cases sign <;> cases t <;> simp) with ht | ht
        · subst t
          exact hbelow
        · subst t
          exact lt_of_le_of_lt hotherNonpos (hgoodqpos (!sign))
      have hzq : z ∈ innerGoodDomain geom q := ⟨hcommon, hbelowAll⟩
      have hgrowthBound := hgrowth' i z hzq (by
        have hs' : sg ≤ s := hsgs
        linarith [hzwin]) (ready_of_subset (fun e he => by simp [Hz, he]) hzr)
      have hsafeBound (hsafeCol : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re) :=
        hsafe' i z.re (by have hs' : ss ≤ s := hsss; linarith [hzwin])
          (ready_of_subset (fun e he => by simp [Hz, he]) hzr) hsafeCol z hzq rfl
      have hprev : (⟨r.val - 1, by omega⟩ : Fin m) = q := by
        apply Fin.ext
        dsimp [r, innerNext]
      have hrpos : 0 < r.val := by
        dsimp [r, innerNext]
        omega
      have hExceptional : (A.test i).path.enteringExceptional r =
          (A.test i).path.exceptional q := by
        unfold FreePath.enteringExceptional
        simp only [dif_pos hrpos]
        rw [hprev]
      have hgrowthBound' : logPlusNorm (fullCoupledValue G i z) ≤
          Kg * (M.scale i r z).re + Kg * (A.test i).path.enteringExceptional r := by
        rw [hExceptional]
        exact hgrowthBound
      have hgrowthArgument : 0 ≤ (M.scale i r z).re +
          (A.test i).path.enteringExceptional r := by
        have hnonneg := logPlusNorm_nonneg (fullCoupledValue G i z)
        nlinarith [hgrowthBound', hKg]
      have hmain : logPlusNorm (fullCoupledValue G i z) ≤
          K * (M.scale i r z).re + K * (1 + (A.test i).path.enteringExceptional r) := by
        calc
          logPlusNorm (fullCoupledValue G i z) ≤
              Kg * (M.scale i r z).re + Kg * (A.test i).path.enteringExceptional r := hgrowthBound'
          _ = Kg * ((M.scale i r z).re + (A.test i).path.enteringExceptional r) := by ring
          _ ≤ K * ((M.scale i r z).re + (A.test i).path.enteringExceptional r) :=
            mul_le_mul_of_nonneg_right hKgK hgrowthArgument
          _ ≤ K * ((M.scale i r z).re + (A.test i).path.enteringExceptional r + 1) := by
            nlinarith [hK]
          _ = K * (M.scale i r z).re + K * (1 + (A.test i).path.enteringExceptional r) := by ring
      have hsafeMain (hsafeCol : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re) :
          logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i r z).re + K := by
        have hsafeBound' := hsafeBound hsafeCol
        have hproxyNonneg : 0 ≤ (M.scale i r z).re := by
          have hnonneg := logPlusNorm_nonneg (fullCoupledValue G i z)
          nlinarith [hsafeBound', hKs]
        calc
          logPlusNorm (fullCoupledValue G i z) ≤ Ks * (M.scale i r z).re := hsafeBound'
          _ ≤ K * (M.scale i r z).re := mul_le_mul_of_nonneg_right hKsK hproxyNonneg
          _ ≤ K * (M.scale i r z).re + K := by linarith [hK]
      exact ⟨hmain, hsafeMain⟩
    · have hqle : (geom.room sign q).good z.re ≤ signedHeight sign z := le_of_not_gt hbelow
      have htopr := hz.2 sign
      have hnext : 0 < r.val := by
        dsimp [r, innerNext]
        omega
      have hprev : (⟨r.val - 1, by omega⟩ : Fin m) = q := by
        apply Fin.ext
        dsimp [r, innerNext]
      have henter := geom.entering_boundary sign r hnext z.re hcommon
      rw [hprev] at henter
      have hcollarq : 0 < (geom.room sign q).collarWidth z.re :=
        (geom.room sign q).collar_positive z.re (hstartRoom sign q)
      have hlow : (geom.room sign r).lower z.re < signedHeight sign z := by
        rw [henter]
        linarith
      have hcollarr : 0 < (geom.room sign r).collarWidth z.re :=
        (geom.room sign r).collar_positive z.re (hstartRoom sign r)
      have hsideWidth : 0 < (geom.room sign r).sideWidth z.re :=
        (geom.room sign r).side_positive z.re (hstartRoom sign r)
      have hordered := (geom.room sign r).ordered z.re (hstartRoom sign r)
      have hgoodSide : (geom.room sign r).good z.re < (geom.room sign r).side z.re := by
        linarith [hordered.2.1]
      have hsideUpper : (geom.room sign r).side z.re < (geom.room sign r).upper z.re := by
        linarith [hordered.2.2]
      have hroom : z ∈ (geom.room sign r).domain :=
        ⟨hstartRoom sign r, hlow, htopr.trans (hgoodSide.trans hsideUpper)⟩
      have hcoupled : z ∈ coupledDomain geom sign p := by
        refine ⟨r, hq1.le, hroom, ?_⟩
        have hrp : r < p := hq1
        have htop : signedHeight sign z < (geom.room sign r).good z.re +
            (geom.room sign r).collarWidth z.re := by linarith
        rw [if_pos hrp]
        exact htop
      have hproxy : z ∈ innerProxyDomain geom r := by
        refine ⟨hcommon, ?_⟩
        intro t
        have htgood := hz.2 t
        have htstart := hstartRoom t r
        have htordered := (geom.room t r).ordered z.re htstart
        have htcollar := (geom.room t r).collar_positive z.re htstart
        have htwidth := (geom.room t r).side_positive z.re htstart
        linarith [htordered.2.1, htcollar]
      have hHready : H.Ready (A.test i).path z.re :=
        ready_of_subset (fun e he => by simp [Hz, he]) hzr
      have hfarReady : M.far.threshold.Ready (A.test i).path z.re := by
        intro e he
        exact hHready e (by simp [H, he])
      have hclock : Real.exp U ≤
          RateExpression.eval (A.test i).path (.logarithm last) z.re := by
        exact hHready (.logarithm last, Real.exp U) (by simp [H])
      have hclock' : Real.exp U ≤ (A.test i).path.referenceLog last z.re := by
        simpa [RateExpression.eval] using hclock
      have hpathStart : (A.test i).path.start < z.re := by
        have hpathle := geom.path_start
        have hcommonlt : geom.commonStart < z.re := hcommon
        linarith
      have hsmallest : (A.test i).path.referenceLog last z.re = Real.exp z.re := by
        rw [← hlast (A.test i).path]
        exact (A.test i).path.smallest_log z.re hpathStart
      have hUle : U ≤ z.re := by
        rw [hsmallest] at hclock'
        exact Real.exp_le_exp.mp hclock'
      have herror : M.error.value z.re ≤ 1 / 2 := (hU z.re hUle).le
      have hreadyG : G.bounds.threshold.Ready (A.test i).path z.re :=
        M.far.packet_ready i z.re hfarReady
      have hscaleApprox := M.scale_approximation i r r sign r z hq1
        (Or.inl rfl) (by omega) hproxy hsignNonneg (by linarith [htopr, hcollarr])
        hroom (by linarith [herror]) hfarReady
      have hscaleReal : |(M.scale i r z).re -
          ((geom.determination sign r).scale r z).re| ≤ 1 / 2 := by
        calc
          |(M.scale i r z - (geom.determination sign r).scale r z).re| ≤
              ‖M.scale i r z - (geom.determination sign r).scale r z‖ :=
            Complex.abs_re_le_norm _
          _ ≤ M.error.value z.re := hscaleApprox
          _ ≤ 1 / 2 := herror
      have hdetPositive : 0 < ((geom.determination sign r).scale r z).re :=
        by
          have href := geom.reference_positive sign r r z.re hroom.1
          have hnumerator : 0 < (A.test i).path.scale r z.re := Real.exp_pos _
          have hdenominator : 0 <
              (1 + (A.test i).path.referenceLog r z.re) ^ geom.bufferPower :=
            pow_pos (by linarith) _
          exact (div_pos hnumerator hdenominator).trans_le
            (geom.retained_buffer sign r r z le_rfl hroom)
      have hproxyLower : -(1 / 2) ≤ (M.scale i r z).re := by
        have h := (abs_le.mp hscaleReal).1
        linarith
      have hdetUpper : ((geom.determination sign r).scale r z).re ≤
          (M.scale i r z).re + 1 / 2 := by
        have h := (abs_le.mp hscaleReal).1
        linarith
      have hreadyPiece : G.bounds.threshold.Ready (A.test i).path z.re := hreadyG
      have hwinPiece : (A.test i).InWindow G.bounds.threshold z.re := ⟨hanchor, hreadyPiece⟩
      have hpiece := coupled_piece_growth G Q i sign r hq1.le hroom
        (le_of_lt (htopr.trans hgoodSide)) (by intro _; linarith [htopr, hcollarr]) hwinPiece
      have hpieceNear := coupled_value_near_band G i sign r hq1.le hcoupled hroom
        hcommon (by intro _; linarith [htopr, hcollarr]) hwinPiece
      have hfull : fullCoupledValue G i z = (G.packet i sign).value z :=
        fullCoupledValue_eqOn Q i sign hcoupled
      have hLbound : Real.log (1 +
          ‖(G.packet i sign).value z - ((G.packet i sign).piece r hq1.le).jet [] z‖) ≤ L := by
        apply Real.log_le_log (by positivity) _
        linarith [hpieceNear]
      have hnearBound : logPlusNorm (fullCoupledValue G i z) ≤
          logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) + L := by
        rw [hfull]
        have heq : ((G.packet i sign).piece r hq1.le).jet [] z +
            ((G.packet i sign).value z - ((G.packet i sign).piece r hq1.le).jet [] z) =
              (G.packet i sign).value z := by ring
        rw [← heq]
        exact (logPlusNorm_add_le _ _).trans (by linarith [hLbound])
      have hC'nonneg' : 0 ≤ C' := hC'nonneg
      have hcbC' : G.bounds.constant ≤ C' := hCbC'
      have hexc : 0 ≤ (A.test i).path.enteringExceptional r :=
        enteringExceptional_nonneg (A.test i).path r
      have hscale_piece : logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) ≤
          C' * ((geom.determination sign r).scale r z).re +
            G.bounds.constant * (A.test i).path.enteringExceptional r := hpiece.1
      have hpieceBound : logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) ≤
          C' * ((M.scale i r z).re + 1 / 2) +
            G.bounds.constant * (A.test i).path.enteringExceptional r := by
        calc
          logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) ≤
              C' * ((geom.determination sign r).scale r z).re +
                G.bounds.constant * (A.test i).path.enteringExceptional r := hscale_piece
          _ ≤ C' * ((M.scale i r z).re + 1 / 2) +
                G.bounds.constant * (A.test i).path.enteringExceptional r :=
            add_le_add
              (mul_le_mul_of_nonneg_left hdetUpper hC'nonneg') le_rfl
      have hmainUpper : logPlusNorm (fullCoupledValue G i z) ≤
          C' * ((M.scale i r z).re + 1 / 2) +
            G.bounds.constant * (A.test i).path.enteringExceptional r + L := by
        exact hnearBound.trans (by linarith [hpieceBound])
      have hxmain : 1 / 2 ≤ (M.scale i r z).re + 1 +
          (A.test i).path.enteringExceptional r := by
        linarith [hproxyLower, hexc]
      have hmainCoeff : C' * ((M.scale i r z).re + 1 / 2) +
          G.bounds.constant * (A.test i).path.enteringExceptional r + L ≤
          C' * ((M.scale i r z).re + 1 + (A.test i).path.enteringExceptional r) + L := by
        have hscaleStep : C' * ((M.scale i r z).re + 1 / 2) ≤
            C' * ((M.scale i r z).re + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hC'nonneg'
        have hexceptionStep : G.bounds.constant * (A.test i).path.enteringExceptional r ≤
            C' * (A.test i).path.enteringExceptional r :=
          mul_le_mul_of_nonneg_right hcbC' hexc
        have hadd := add_le_add hscaleStep hexceptionStep
        calc
          (C' * ((M.scale i r z).re + 1 / 2) +
              G.bounds.constant * (A.test i).path.enteringExceptional r) + L
            ≤ (C' * ((M.scale i r z).re + 1) +
                C' * (A.test i).path.enteringExceptional r) + L := add_le_add hadd le_rfl
          _ = C' * ((M.scale i r z).re + 1 +
                (A.test i).path.enteringExceptional r) + L := by ring
      have hmain : logPlusNorm (fullCoupledValue G i z) ≤
          K * (M.scale i r z).re + K *
            (1 + (A.test i).path.enteringExceptional r) := by
        have habsorb := absorb_log_constant hL hxmain hreserve
        calc
          logPlusNorm (fullCoupledValue G i z) ≤
              C' * ((M.scale i r z).re + 1 +
                (A.test i).path.enteringExceptional r) + L := hmainUpper.trans hmainCoeff
          _ ≤ K * ((M.scale i r z).re + 1 +
                (A.test i).path.enteringExceptional r) := habsorb
          _ = K * (M.scale i r z).re + K *
                (1 + (A.test i).path.enteringExceptional r) := by ring
      have hsafeMain (hsafeCol : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re) :
          logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i r z).re + K := by
        have hpieceSafe := hpiece.2 hsafeCol
        have hpieceSafeBound : logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) ≤
            C' * ((M.scale i r z).re + 1 / 2) := by
          calc
            logPlusNorm (((G.packet i sign).piece r hq1.le).jet [] z) ≤
                C' * ((geom.determination sign r).scale r z).re := hpieceSafe
            _ ≤ C' * ((M.scale i r z).re + 1 / 2) :=
              mul_le_mul_of_nonneg_left hdetUpper hC'nonneg'
        have hsafeUpper : logPlusNorm (fullCoupledValue G i z) ≤
            C' * ((M.scale i r z).re + 1 / 2) + L :=
          hnearBound.trans (by linarith [hpieceSafeBound])
        have hxsafe : 1 / 2 ≤ (M.scale i r z).re + 1 := by linarith [hproxyLower]
        have habsorb := absorb_log_constant hL hxsafe hreserve
        calc
          logPlusNorm (fullCoupledValue G i z) ≤
              C' * ((M.scale i r z).re + 1) + L := by
                have harg : (M.scale i r z).re + 1 / 2 ≤
                    (M.scale i r z).re + 1 := by linarith
                have hmul := mul_le_mul_of_nonneg_left harg hC'nonneg'
                exact hsafeUpper.trans (add_le_add hmul le_rfl)
          _ ≤ K * ((M.scale i r z).re + 1) := habsorb
          _ = K * (M.scale i r z).re + K := by ring
      exact ⟨hmain, hsafeMain⟩
  refine ⟨K, s, Hz, hK, hs,
    (show max 1 (max sg ss) ≤ max 1 (max S_g S_s) from max_le_max le_rfl (max_le_max hsgle hssle)),
    gate_append (gate_append hHexpressions hHg) hHs, ?_, ?_⟩
  · intro i z hz hzstart hzr
    exact (hclaims i z hz hzstart hzr).1
  · intro i u hu hur hsafeCol z hz hzre
    have hzstart : (A.test i).workingAnchor - R.backstep + s ≤ z.re := by
      rw [hzre]
      exact hu
    have hsafeCol' : SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re :=
      hzre.symm ▸ hsafeCol
    exact (hclaims i z hz hzstart (by rw [hzre]; exact hur)).2 hsafeCol'

/-- The prior growth at the next inner level (`innerPriorGrowth_within_next` without the bounds of the widths). -/
theorem innerPriorGrowth_next (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (hq1 : innerNext p q hq < p)
    (hgrowth : InnerLevelGrowth G (Q.inner_proxies hp) q hq)
    (hsafe : InnerLevelSafe G (Q.inner_proxies hp) q hq) :
    InnerPriorGrowth G (Q.inner_proxies hp) (innerNext p q hq) := by
  obtain ⟨S_g, hg⟩ := hgrowth.within
  obtain ⟨S_s, hs⟩ := hsafe.within
  exact (innerPriorGrowth_within_next G Q hp q hq hq1 hg hs).prior

end Hilbert16.Separation
