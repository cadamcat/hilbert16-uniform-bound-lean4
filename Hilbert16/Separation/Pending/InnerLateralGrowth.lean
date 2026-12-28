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
import Hilbert16.Separation.Pending.OuterCoupledGrowth
/-!
On the good contour of an inner band `q` the coupled function is the band
`q + 1` formula up to the join error, so its growth is that of the child,
measured by the proxy `Ẑ_{q+1}`. Source: 03-separation.tex:452–458.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private theorem logPlusNorm_add_le (x y : ℂ) :
    logPlusNorm (x + y) ≤ logPlusNorm x + Real.log (1 + ‖y‖) := by
  let a := max 1 ‖x‖
  have ha : 1 ≤ a := le_max_left _ _
  have hb : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hnorm : ‖x + y‖ ≤ a * (1 + ‖y‖) := by
    calc
      ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
      _ ≤ a + a * ‖y‖ := by
        exact add_le_add (le_max_right _ _)
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (norm_nonneg y))
      _ = a * (1 + ‖y‖) := by ring
  have hmax : max 1 ‖x + y‖ ≤ a * (1 + ‖y‖) := by
    apply max_le
    · calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ a * (1 + ‖y‖) :=
          mul_le_mul ha hb (by norm_num) (by positivity)
    · exact hnorm
  have hlog := Real.log_le_log (by positivity : 0 < max 1 ‖x + y‖) hmax
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  simpa [logPlusNorm, a] using hlog

private theorem inner_lateral_geometry {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p q : Fin m) (hq : q < p)
    (sign : Bool) {z : ℂ} (hstart : geometry.commonStart < z.re)
    (hheight : signedHeight sign z = (geometry.room sign q).good z.re) :
    0 ≤ signedHeight sign z ∧
      signedHeight sign z < (geometry.room sign q).good z.re +
        (geometry.room sign q).collarWidth z.re ∧
      z ∈ coupledDomain geometry sign p ∧
      z ∈ (geometry.room sign (innerNext p q hq)).domain ∧
      signedHeight sign z <
        (geometry.room sign (innerNext p q hq)).good z.re +
          (geometry.room sign (innerNext p q hq)).collarWidth z.re ∧
      z ∈ innerProxyDomain geometry q := by
  let r := innerNext p q hq
  have hroomStart (j : Fin m) : (geometry.room sign j).start < z.re := by
    rw [geometry.common_start]
    exact hstart
  have hwidthq : 0 < (geometry.room sign q).collarWidth z.re :=
    (geometry.room sign q).collar_positive z.re (hroomStart q)
  have hgoodq : 0 < (geometry.room sign q).good z.re :=
    ((geometry.room sign q).collar_small z.re (hroomStart q)).1
  have hroomq : z ∈ (geometry.room sign q).domain := by
    change (geometry.room sign q).start < z.re ∧
      (geometry.room sign q).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (geometry.room sign q).upper z.re
    refine ⟨hroomStart q, ?_, ?_⟩
    · rw [hheight]
      have ho := (geometry.room sign q).ordered z.re (hroomStart q)
      linarith
    · rw [hheight]
      have ho := (geometry.room sign q).ordered z.re (hroomStart q)
      have hw := (geometry.room sign q).side_positive z.re (hroomStart q)
      linarith
  have hcollarq : z ∈ (geometry.room sign q).collar := by
    change z ∈ (geometry.room sign q).domain ∧
      |signedHeight sign z - (geometry.room sign q).good z.re| <
        (geometry.room sign q).collarWidth z.re
    refine ⟨hroomq, ?_⟩
    rw [hheight]
    simpa using hwidthq
  have hrpos : 0 < r.val := by
    dsimp [r, innerNext]
    omega
  have hpred : (⟨r.val - 1, by omega⟩ : Fin m) = q := by
    apply Fin.ext
    change q.val + 1 - 1 = q.val
    omega
  have hroomr : z ∈ (geometry.room sign r).domain := by
    have h := geometry.entering_overlap sign r hrpos hcollarq
    simpa only [hpred] using h
  have hwidthq' : 0 < (geometry.room sign q).sideWidth z.re :=
    (geometry.room sign q).side_positive z.re (hroomStart q)
  have hwidthr : 0 < (geometry.room sign r).collarWidth z.re :=
    (geometry.room sign r).collar_positive z.re (hroomStart r)
  have hnest : (geometry.room sign q).side z.re +
      (geometry.room sign q).sideWidth z.re <
        (geometry.room sign r).good z.re - (geometry.room sign r).collarWidth z.re := by
    apply geometry.contours_nested sign q (by omega)
    exact hstart
  have htopr : signedHeight sign z < (geometry.room sign r).good z.re +
      (geometry.room sign r).collarWidth z.re := by
    rw [hheight]
    have ho := (geometry.room sign q).ordered z.re (hroomStart q)
    linarith
  have hheightOther : signedHeight (!sign) z = - signedHeight sign z := by
    cases sign <;> simp [signedHeight, lateralSign]
  have hsidePositive : ∀ t : Bool, 0 < (geometry.room t q).side z.re := by
    intro t
    have hst : (geometry.room t q).start < z.re := by
      rw [geometry.common_start]
      exact hstart
    have hsmall := ((geometry.room t q).collar_small z.re hst).1
    have hw := (geometry.room t q).collar_positive z.re hst
    have ho := (geometry.room t q).ordered z.re hst
    have hsw := (geometry.room t q).side_positive z.re hst
    linarith
  have hproxy : z ∈ innerProxyDomain geometry q := by
    change geometry.commonStart < z.re ∧
      ∀ t, signedHeight t z < (geometry.room t q).side z.re
    refine ⟨hstart, ?_⟩
    intro t
    by_cases ht : t = sign
    · subst t
      rw [hheight]
      have ho := (geometry.room sign q).ordered z.re (hroomStart q)
      have hsw := (geometry.room sign q).side_positive z.re (hroomStart q)
      linarith
    · have htn : t = !sign := by cases sign <;> cases t <;> simp_all
      rw [htn, hheightOther]
      linarith [hgoodq, hsidePositive (!sign)]
  have hgoodqtop : signedHeight sign z < (geometry.room sign q).good z.re +
      (geometry.room sign q).collarWidth z.re := by
    rw [hheight]
    linarith
  have hcoupled : z ∈ coupledDomain geometry sign p := by
    change ∃ j : Fin m, j ≤ p ∧ z ∈ (geometry.room sign j).domain ∧
      (if j < p then signedHeight sign z < (geometry.room sign j).good z.re +
        (geometry.room sign j).collarWidth z.re else
        signedHeight sign z < (geometry.room sign p).side z.re)
    refine ⟨q, le_of_lt hq, hroomq, ?_⟩
    simp only [if_pos hq]
    exact hgoodqtop
  have hnonneg : 0 ≤ signedHeight sign z := by rw [hheight]; exact hgoodq.le
  exact ⟨hnonneg, hgoodqtop, hcoupled, hroomr, htopr, hproxy⟩

private theorem inner_lateral_proxy_nonneg
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ (s : ℝ) (Hl : RateThreshold m), 1 ≤ s ∧ s ≤ 1 ∧
      (∀ e ∈ Hl.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧ ∀ i sign z,
      (A.test i).geometry.commonStart + s ≤ z.re → Hl.Ready (A.test i).path z.re →
      ((Q.inner_proxies hp).far.threshold.Ready (A.test i).path z.re ∧
        (Q.inner_proxies hp).error.value z.re ≤ 1 ∧
        (signedHeight sign z = ((A.test i).geometry.room sign q).good z.re →
          0 ≤ ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re)) := by
  let M := Q.inner_proxies hp
  let r := innerNext p q hq
  obtain ⟨uErr, huErr⟩ := eventually_atTop.mp
    (M.error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨uExp, huExp⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop (Q.bufferPower + 1)).eventually
      (eventually_ge_atTop ((2 : ℝ) ^ Q.bufferPower + 1)))
  let T := max 1 uExp
  have hm : 0 < m := by have := p.isLt; omega
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast (P : FreePath F) : P.smallestNode = last := by
    apply Fin.ext
    have h := P.smallest_last
    dsimp [last]
    omega
  let H : RateThreshold m := ⟨[(RateExpression.logarithm r, T),
    (RateExpression.logarithm last, Real.exp uErr)]⟩
  have hHexpressions : ∀ e ∈ H.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    have heq : e = (RateExpression.logarithm r, T) ∨
        e = (RateExpression.logarithm last, Real.exp uErr) := by
      simpa [H] using he
    rcases heq with heq | heq
    · obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons r
      exact ⟨t, ht, by rw [heq, hte]⟩
    · obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons last
      exact ⟨t, ht, by rw [heq, hte]⟩
  -- the far threshold of the proxies and the two levels, read at the point
  refine ⟨1, ⟨M.far.threshold.comparisons ++ H.comparisons⟩, le_rfl, le_rfl,
    gate_append M.far.expressions hHexpressions, ?_⟩
  intro i sign z hstart hreadyHl
  let geom := (A.test i).geometry
  have hcommon : geom.commonStart < z.re := by linarith [hstart]
  have hpathStart : (A.test i).path.start < z.re :=
    lt_of_le_of_lt geom.path_start hcommon
  have hreadyFar : M.far.threshold.Ready (A.test i).path z.re := (ready_append.mp hreadyHl).1
  have hreadyLog : H.Ready (A.test i).path z.re := (ready_append.mp hreadyHl).2
  have hlog : T ≤ (A.test i).path.referenceLog r z.re := by
    have h := hreadyLog (RateExpression.logarithm r, T) (by simp [H])
    simpa [RateExpression.eval] using h
  have hlogErr : Real.exp uErr ≤ (A.test i).path.referenceLog last z.re := by
    have h := hreadyLog (RateExpression.logarithm last, Real.exp uErr) (by simp [H])
    simpa [RateExpression.eval] using h
  have hsmallest : Real.exp uErr ≤
      (A.test i).path.referenceLog (A.test i).path.smallestNode z.re := by
    rw [hlast (A.test i).path]
    exact hlogErr
  rw [(A.test i).path.smallest_log z.re hpathStart] at hsmallest
  have herrPosition : uErr ≤ z.re := (Real.exp_le_exp).mp hsmallest
  have herr : M.error.value z.re ≤ 1 := le_of_lt (huErr z.re herrPosition)
  refine ⟨hreadyFar, herr, ?_⟩
  intro hheight
  have hfloor : uExp ≤ (A.test i).path.referenceLog r z.re :=
    le_trans (le_max_right 1 uExp) hlog
  have hfge1 : 1 ≤ (A.test i).path.referenceLog r z.re :=
    le_trans (le_max_left 1 uExp) hlog
  have hfpos : 0 < (A.test i).path.referenceLog r z.re := by
    exact zero_lt_one.trans_le hfge1
  have hexpAt := huExp ((A.test i).path.referenceLog r z.re) hfloor
  have hratioPow : (2 : ℝ) ^ Q.bufferPower ≤
      Real.exp ((A.test i).path.referenceLog r z.re) /
        (A.test i).path.referenceLog r z.re ^ (Q.bufferPower + 1) := by
    linarith
  have hexpLower : (2 : ℝ) ^ Q.bufferPower *
      (A.test i).path.referenceLog r z.re ^ (Q.bufferPower + 1) ≤
        Real.exp ((A.test i).path.referenceLog r z.re) :=
    (le_div_iff₀ (pow_pos hfpos _)).mp hratioPow
  have hfpower : (A.test i).path.referenceLog r z.re ^ Q.bufferPower ≤
      (A.test i).path.referenceLog r z.re ^ (Q.bufferPower + 1) := by
    rw [pow_succ]
    calc
      _ = (A.test i).path.referenceLog r z.re ^ Q.bufferPower * 1 := by ring
      _ ≤ (A.test i).path.referenceLog r z.re ^ Q.bufferPower *
          (A.test i).path.referenceLog r z.re :=
        mul_le_mul_of_nonneg_left hfge1 (pow_nonneg hfpos.le _)
  have hpoly : (1 + (A.test i).path.referenceLog r z.re) ^ Q.bufferPower ≤
      Real.exp ((A.test i).path.referenceLog r z.re) := by
    have hsmall : (1 + (A.test i).path.referenceLog r z.re) ^ Q.bufferPower ≤
        (2 : ℝ) ^ Q.bufferPower *
          (A.test i).path.referenceLog r z.re ^ Q.bufferPower := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [hfge1]) _
    calc
      _ ≤ (2 : ℝ) ^ Q.bufferPower *
          (A.test i).path.referenceLog r z.re ^ Q.bufferPower := hsmall
      _ ≤ (2 : ℝ) ^ Q.bufferPower *
          (A.test i).path.referenceLog r z.re ^ (Q.bufferPower + 1) :=
        mul_le_mul_of_nonneg_left hfpower (by positivity)
      _ ≤ Real.exp ((A.test i).path.referenceLog r z.re) := hexpLower
  have hdenom : (1 + (A.test i).path.referenceLog r z.re) ^
      (A.test i).geometry.bufferPower ≤
        (1 + (A.test i).path.referenceLog r z.re) ^ Q.bufferPower :=
    pow_le_pow_right₀ (by linarith [hfge1]) (Q.buffer_bound i)
  have hpolyGeom : (1 + (A.test i).path.referenceLog r z.re) ^
      (A.test i).geometry.bufferPower ≤
        Real.exp ((A.test i).path.referenceLog r z.re) := hdenom.trans hpoly
  have hratio : 1 ≤ (A.test i).path.scale r z.re /
      (1 + (A.test i).path.referenceLog r z.re) ^ (A.test i).geometry.bufferPower := by
    rw [FreePath.scale]
    exact (le_div_iff₀ (pow_pos (by linarith [hfge1]) _)).2 (by simpa using hpolyGeom)
  have hgeom := inner_lateral_geometry geom p q hq sign
    hcommon hheight
  rcases hgeom with ⟨hheightNonneg, hqtop, hcoupled, hroomr, htopr, hproxy⟩
  have happrox := M.scale_approximation i q r sign r z hq
    (Or.inr (by simp [r, innerNext])) (by simp [r, innerNext])
    hproxy hheightNonneg hqtop hroomr htopr hreadyFar
  have hbuffer := geom.retained_buffer sign r r z le_rfl hroomr
  have hdetermination : 1 ≤ ((geom.determination sign r).scale r z).re := by
    exact hratio.trans hbuffer
  have habs : |(M.scale i r z - (geom.determination sign r).scale r z).re| ≤ 1 := by
    exact (Complex.abs_re_le_norm _).trans (happrox.trans herr)
  have hrealLower : -1 ≤ (M.scale i r z - (geom.determination sign r).scale r z).re :=
    (abs_le.mp habs).1
  rw [Complex.sub_re] at hrealLower
  change 0 ≤ (M.scale i r z).re
  linarith

/- Proof sketch. Let `M := Q.inner_proxies hp`, `r := innerNext p q hq`. Take `s`
from `Q.forward_ready hp` for `M.far.threshold` (expressions `M.far.expressions`),
so `M.far` and (by `packet_ready`) `G.bounds.threshold` are ready past `s`, and
also past the point where `M.error.value ≤ 1` (`tends_zero`). Let `K :=
2 * (G.bounds.constant + ∑ l, |ell l|) + G.bounds.constant + G.commonBound + 2`.
At `z` with `signedHeight sign z = good_q`: `0 < good_q` (`collar_small`), so
`z ∈ (room sign q).collar ⊆ (room sign r).domain` (`entering_overlap`), its
height is below `side_r` (`ordered`, `contours_nested`) and `z ∈ coupledDomain
sign p` (clause `q < p`). `fullCoupledValue_eqOn`, `coupled_value_near_band` at
`r` and `coupled_piece_growth` at `r` give `log⁺|G z| ≤ K' Re Z_{r,r} + K' D_q +
log (1 + commonBound)` (`enteringExceptional r = exceptional q` by unfolding).
Finally `Re Z_{r,r} z ≤ Re (M.scale i r z) + 1` by `M.scale_approximation`
(`l = q + 1`, `j = r`, `j.val ≤ q.val + 1`, height `< good_q + collar_q`). -/
/-- Growth on the good contour of an inner band past a backstep from the window start, at the points where
one threshold over the family's expressions is ready.
Source: 03-separation.tex:91–112,452–458. -/
theorem inner_lateral_growth_within (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ (K s : ℝ) (Hl : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ 1 ∧
      (∀ e ∈ Hl.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧ ∀ i sign z,
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → Hl.Ready (A.test i).path z.re →
      signedHeight sign z = ((A.test i).geometry.room sign q).good z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re +
          K * (1 + (A.test i).path.exceptional q) := by
  let M := Q.inner_proxies hp
  let r := innerNext p q hq
  let A₀ := G.bounds.constant + ∑ l, |ell l|
  let K := 2 * A₀ + G.bounds.constant + G.commonBound + 2
  obtain ⟨s, Hl, hsone, hsle, hHl, hsdata⟩ := inner_lateral_proxy_nonneg G Q hp q hq
  have hs0 : 0 ≤ s := by linarith
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    exact add_nonneg G.bounds.constant_positive.le
      (Finset.sum_nonneg fun l _ => abs_nonneg (ell l))
  have hKpos : 0 < K := by
    dsimp [K]
    linarith [hA₀, G.bounds.constant_positive, G.commonBound_positive]
  have hA₀K : A₀ ≤ K := by
    dsimp [K]
    linarith [hA₀, G.bounds.constant_positive.le, G.commonBound_positive.le]
  have hGK : G.bounds.constant ≤ K := by
    dsimp [K]
    linarith [hA₀, G.commonBound_positive.le]
  have hA₀CK : A₀ + G.commonBound ≤ K := by
    dsimp [K]
    linarith [hA₀, G.bounds.constant_positive.le]
  refine ⟨K, s, Hl, hKpos, hs0, hsle, hHl, ?_⟩
  intro i sign z hwstart hreadyHl hheight
  have hstart : (A.test i).geometry.commonStart + s ≤ z.re := by
    linarith [(A.test i).geometry_backstep]
  have hanchor : (A.test i).workingAnchor - R.backstep ≤ z.re := by linarith
  have hcommon : (A.test i).geometry.commonStart < z.re := by
    have hone : (A.test i).geometry.commonStart + 1 ≤ z.re := by
      calc
        (A.test i).geometry.commonStart + 1 ≤
            (A.test i).geometry.commonStart + s := by linarith [hsone]
        _ ≤ z.re := hstart
    linarith
  rcases hsdata i sign z hstart hreadyHl with ⟨hfar, herr, hproxyFn⟩
  have hproxy : 0 ≤ (M.scale i r z).re := hproxyFn hheight
  have hgeometry := inner_lateral_geometry (A.test i).geometry p q hq sign hcommon hheight
  rcases hgeometry with ⟨hheightNonneg, hqtop, hcoupled, hroomr, htopr, hproxyDomain⟩
  have hready : (A.test i).InWindow G.bounds.threshold z.re :=
    ⟨hanchor, M.far.packet_ready i z.re hfar⟩
  have hroomStartR : ((A.test i).geometry.room sign r).start < z.re := by
    rw [(A.test i).geometry.common_start sign r]
    exact hcommon
  have hside : signedHeight sign z ≤ ((A.test i).geometry.room sign r).side z.re := by
    have ho := ((A.test i).geometry.room sign r).ordered z.re hroomStartR
    have hsw := ((A.test i).geometry.room sign r).side_positive z.re hroomStartR
    linarith
  have hrp : r ≤ p := by
    change r.val ≤ p.val
    dsimp [r, innerNext]
    omega
  have hstop : r < p → signedHeight sign z <
      ((A.test i).geometry.room sign r).good z.re +
        ((A.test i).geometry.room sign r).collarWidth z.re := fun _ => htopr
  have hnear := coupled_value_near_band G i sign r hrp hcoupled hroomr hcommon hstop hready
  let bandValue := ((G.packet i sign).piece r hrp).jet [] z
  have hclose : ‖fullCoupledValue G i z - bandValue‖ ≤ G.commonBound := by
    rw [fullCoupledValue_eqOn Q i sign hcoupled]
    exact hnear
  have hlogerror : Real.log (1 + ‖fullCoupledValue G i z - bandValue‖) ≤ G.commonBound := by
    have hlog := Real.log_le_sub_one_of_pos
      (show 0 < 1 + ‖fullCoupledValue G i z - bandValue‖ by positivity)
    have hnorm := hclose
    linarith
  have hvalue : logPlusNorm (fullCoupledValue G i z) ≤
      logPlusNorm bandValue + G.commonBound := by
    calc
      logPlusNorm (fullCoupledValue G i z) =
          logPlusNorm (bandValue + (fullCoupledValue G i z - bandValue)) := by
        congr 1 <;> ring
      _ ≤ logPlusNorm bandValue +
          Real.log (1 + ‖fullCoupledValue G i z - bandValue‖) := logPlusNorm_add_le _ _
      _ ≤ logPlusNorm bandValue + G.commonBound := by linarith [hlogerror]
  have hpiece := coupled_piece_growth G Q i sign r hrp hroomr hside hstop hready
  have happrox := M.scale_approximation i q r sign r z hq
    (Or.inr (by simp [r, innerNext])) (by simp [r, innerNext])
    hproxyDomain
    hheightNonneg hqtop hroomr htopr hfar
  have habs : |(M.scale i r z -
      ((A.test i).geometry.determination sign r).scale r z).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (happrox.trans herr)
  have hscale : (((A.test i).geometry.determination sign r).scale r z).re ≤
      (M.scale i r z).re + 1 := by
    have hlow := (abs_le.mp habs).1
    rw [Complex.sub_re] at hlow
    linarith
  have hrpositive : 0 < r.val := by dsimp [r, innerNext]; omega
  have hexceptional : (A.test i).path.enteringExceptional r =
      (A.test i).path.exceptional q := by
    unfold FreePath.enteringExceptional
    simp only [dif_pos hrpositive]
    have hpred : (⟨r.val - 1, by omega⟩ : Fin m) = q := by
      apply Fin.ext
      change q.val + 1 - 1 = q.val
      omega
    exact congrArg (A.test i).path.exceptional hpred
  have hexceptionalNonneg : 0 ≤ (A.test i).path.exceptional q := by
    rw [← hexceptional]
    exact enteringExceptional_nonneg (A.test i).path r
  have hraw : logPlusNorm bandValue ≤
      A₀ * (M.scale i r z).re + A₀ +
        G.bounds.constant * (A.test i).path.exceptional q := by
    calc
      logPlusNorm bandValue ≤ A₀ *
          (((A.test i).geometry.determination sign r).scale r z).re +
            G.bounds.constant * (A.test i).path.enteringExceptional r := hpiece.1
      _ ≤ A₀ * ((M.scale i r z).re + 1) +
            G.bounds.constant * (A.test i).path.exceptional q := by
        rw [hexceptional]
        exact add_le_add (mul_le_mul_of_nonneg_left hscale hA₀) le_rfl
      _ = A₀ * (M.scale i r z).re + A₀ +
            G.bounds.constant * (A.test i).path.exceptional q := by ring
  have hbase : logPlusNorm (fullCoupledValue G i z) ≤
      A₀ * (M.scale i r z).re + A₀ +
        G.bounds.constant * (A.test i).path.exceptional q + G.commonBound :=
    hvalue.trans (by linarith [hraw])
  have hmain : logPlusNorm (fullCoupledValue G i z) ≤
      K * (M.scale i r z).re + K *
        (1 + (A.test i).path.exceptional q) := by
    have hD := hexceptionalNonneg
    have hmulScale : A₀ * (M.scale i r z).re ≤ K * (M.scale i r z).re :=
      mul_le_mul_of_nonneg_right hA₀K hproxy
    have hmulD : G.bounds.constant * (A.test i).path.exceptional q ≤
        K * (A.test i).path.exceptional q := mul_le_mul_of_nonneg_right hGK hD
    calc
      logPlusNorm (fullCoupledValue G i z) ≤
          A₀ * (M.scale i r z).re + A₀ +
            G.bounds.constant * (A.test i).path.exceptional q + G.commonBound := hbase
      _ ≤ K * (M.scale i r z).re + K +
            K * (A.test i).path.exceptional q := by
        linarith [hmulScale, hmulD, hA₀CK]
      _ = K * (M.scale i r z).re + K *
            (1 + (A.test i).path.exceptional q) := by ring
  simpa [r] using hmain

/-- `inner_lateral_growth_within` without the bound of its width. -/
theorem inner_lateral_growth (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ (K s : ℝ) (Hl : RateThreshold m), 0 < K ∧ 0 ≤ s ∧
      (∀ e ∈ Hl.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧ ∀ i sign z,
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → Hl.Ready (A.test i).path z.re →
      signedHeight sign z = ((A.test i).geometry.room sign q).good z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re +
          K * (1 + (A.test i).path.exceptional q) := by
  obtain ⟨K, s, Hl, hK, hs, -, hHl, h⟩ := inner_lateral_growth_within G Q hp q hq
  exact ⟨K, s, Hl, hK, hs, hHl, h⟩

end Hilbert16.Separation
