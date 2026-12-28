import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoupledPieceGrowth
import Hilbert16.Separation.Pending.CoupledPieceJet
import Hilbert16.Separation.Pending.CoupledValueNearBand
import Hilbert16.Separation.Pending.InnerLateralGrowth
/-!
On the good contour of an inner band `q`, inside the logarithmic window around
a safe column whose exceptional constant is large, the coupled function grows
at most like the next proxy `Ẑ_{q+1}`, without the exceptional term.
Source: 03-separation.tex:149–172, 452–458, 483–494.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

-- Proof sketch. Copy `inner_lateral_growth` (InnerLateralGrowth.lean:302) with r = innerNext p q hq,
-- including its private lemmas `inner_lateral_geometry` and `inner_lateral_proxy_nonneg` (restate
-- them privately here). Replace its use of `coupled_piece_growth … |>.1` (bound with the
-- exceptional term) by `coupled_piece_entering G Q i sign r hrp hr0 hsafe hentering' hcollarq hroomr
-- hready hwindow'`, where `hcollarq` is the collar membership of z in room q
-- (`inner_lateral_geometry`), `⟨r.val - 1, _⟩ = q`, and `enteringExceptional r = exceptional q`
-- (as `hexceptional` in that proof) turns `hentering`/`hwindow` into the forms needed. The rest
-- (`coupled_value_near_band`, proxy approximation of Re scale_r) is unchanged; the constant term
-- `K` collects the join error `log (1 + commonBound)` and the proxy error.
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
      z ∈ (geometry.room sign q).collar ∧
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
  exact ⟨hnonneg, hgoodqtop, hcoupled, hcollarq, hroomr, htopr, hproxy⟩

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
  rcases hgeom with ⟨hheightNonneg, hqtop, hcoupled, _, hroomr, htopr, hproxy⟩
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

private lemma logPlusNorm_mul_exp_le (a w : ℂ) :
    logPlusNorm (a * Complex.exp w) ≤ logPlusNorm a + max 0 w.re := by
  let M : ℝ := max 1 ‖a‖
  let t : ℝ := max 0 w.re
  have hM : 0 < M := by dsimp [M]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hnorm : ‖a * Complex.exp w‖ ≤ M * Real.exp t := by
    rw [norm_mul, Complex.norm_exp]
    calc
      ‖a‖ * Real.exp w.re ≤ M * Real.exp w.re :=
        mul_le_mul_of_nonneg_right (le_max_right 1 ‖a‖) (Real.exp_pos _).le
      _ ≤ M * Real.exp t :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_right 0 w.re)) hM.le
  have hmax : max 1 ‖a * Complex.exp w‖ ≤ M * Real.exp t := by
    apply max_le
    · calc
        1 ≤ M := le_max_left 1 ‖a‖
        _ = M * 1 := by ring
        _ ≤ M * Real.exp t :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr ht) hM.le
    · exact hnorm
  calc
    logPlusNorm (a * Complex.exp w) = Real.log (max 1 ‖a * Complex.exp w‖) := rfl
    _ ≤ Real.log (M * Real.exp t) := Real.log_le_log (by positivity) hmax
    _ = Real.log M + t := by
      rw [Real.log_mul hM.ne' (Real.exp_pos t).ne', Real.log_exp]
    _ = logPlusNorm a + max 0 w.re := by simp [M, t, logPlusNorm]

private theorem inner_lateral_piece_entering (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) (j : Fin m) (hj : j ≤ p)
    (hj0 : 0 < j.val) {u : ℝ} {z : ℂ}
    (hsafe : SafeColumn (E i) G.bounds.threshold G.bounds.constant u)
    (hentering : (A.test i).path.scale j u /
        Real.rpow ((A.test i).path.referenceLog j u)
          ((A.test i).geometry.sidePower + 3) <
      (A.test i).path.enteringExceptional j)
    (hcollar : z ∈ ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (hroom : z ∈ ((A.test i).geometry.room sign j).domain)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re)
    (hwindow : |(A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
        (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
      R.collarWindowConstant * Real.log (2 + (A.test i).path.enteringExceptional j)) :
    logPlusNorm (((G.packet i sign).piece j hj).jet [] z) ≤
      (G.bounds.constant + ∑ l, |ell l|) *
        (((A.test i).geometry.determination sign j).scale j z).re := by
  let geom := (A.test i).geometry
  let raw := ((E i).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z
  let scale (l : Fin m) := (geom.determination sign j).scale l z
  let coeff (l : Fin m) := if j ≤ l ∧ l < p then ell l else 0
  let w : ℂ := ∑ l : Fin m, (coeff l : ℂ) * scale l
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  have hcommon : geom.commonStart < z.re := by
    have h := hroom.1
    rw [geom.common_start sign j] at h
    exact h
  have hprevStart : (geom.room sign prev).start < z.re := by
    rw [geom.common_start sign prev]
    exact hcommon
  have hprevVal : prev.val = j.val - 1 := by simp [prev]
  have hprevNextBound : prev.val + 1 < m := by
    rw [hprevVal]
    omega
  have hprevSucc : (⟨prev.val + 1, hprevNextBound⟩ : Fin m) = j := by
    apply Fin.ext
    change prev.val + 1 = j.val
    omega
  have hnest := geom.contours_nested sign prev hprevNextBound z.re hcommon
  rw [hprevSucc] at hnest
  have horderedPrev := (geom.room sign prev).ordered z.re hprevStart
  have horderedJ := (geom.room sign j).ordered z.re (by
    rw [geom.common_start sign j]
    exact hcommon)
  have hside : signedHeight sign z ≤ (geom.room sign j).side z.re := by
    change z ∈ (geom.room sign prev).domain ∧
      |signedHeight sign z - (geom.room sign prev).good z.re| <
        (geom.room sign prev).collarWidth z.re at hcollar
    have hcollarHeight : signedHeight sign z <
        (geom.room sign prev).good z.re + (geom.room sign prev).collarWidth z.re := by
      have h := (abs_lt.mp hcollar.2).2
      linarith
    have hwidthPrev := (geom.room sign prev).side_positive z.re hprevStart
    have hwidthJ := (geom.room sign j).side_positive z.re (by
      rw [geom.common_start sign j]
      exact hcommon)
    have hcollarWidthJ := (geom.room sign j).collar_positive z.re (by
      rw [geom.common_start sign j]
      exact hcommon)
    linarith
  have htopj : j < p → signedHeight sign z <
      (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re := by
    intro _
    change z ∈ (geom.room sign prev).domain ∧
      |signedHeight sign z - (geom.room sign prev).good z.re| <
        (geom.room sign prev).collarWidth z.re at hcollar
    have hcollarHeight : signedHeight sign z <
        (geom.room sign prev).good z.re + (geom.room sign prev).collarWidth z.re := by
      have h := (abs_lt.mp hcollar.2).2
      linarith
    have hwidthPrev := (geom.room sign prev).side_positive z.re hprevStart
    have hcollarWidthJ := (geom.room sign j).collar_positive z.re (by
      rw [geom.common_start sign j]
      exact hcommon)
    linarith [horderedPrev.2.1]
  have hbelow : z ∈ (geom.room sign j).belowSide := ⟨hroom, hside⟩
  have hjet := coupled_formula_jet_nil (E i) sign j p ell
    ((G.packet i sign).piece j hj) Set.inter_subset_left
    ⟨hroom, (G.packet i sign).piece_domain j hj z ⟨hbelow, hwin⟩ htopj⟩
  have hformula : ((G.packet i sign).piece j hj).jet [] z = raw * Complex.exp w := by
    simpa [raw, w, coeff, scale, coupledFormula] using hjet
  have hscale_nonneg : ∀ l : Fin m, j ≤ l → 0 ≤ (scale l).re := by
    intro l hjl
    have hbuffer := geom.retained_buffer sign j l z hjl hroom
    have href := geom.reference_positive sign j l z.re hroom.1
    have hden : 0 < (1 + (A.test i).path.referenceLog l z.re) ^ geom.bufferPower := by
      have hbase : 0 < 1 + (A.test i).path.referenceLog l z.re := by linarith
      positivity
    have hlower : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geom.bufferPower := by
      exact div_nonneg (Real.exp_pos _).le hden.le
    linarith
  have hscale_j : 0 ≤ (scale j).re := hscale_nonneg j le_rfl
  have hweight : 2 ≤ geom.sideWeight := by
    have habs : 0 ≤ ∑ l : Fin m, |ell l| := Finset.sum_nonneg fun l _ => abs_nonneg _
    have hdom := (G.packet i sign).normalization_dominance
    linarith
  have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·), (scale l).re := by
    apply Finset.sum_nonneg
    intro l hl
    have hjl : j ≤ l := le_of_lt (Finset.mem_filter.mp hl).2
    exact hscale_nonneg l hjl
  have hinward := geom.inward_buffer sign j z hroom hside
  have hfloor_nonneg : 0 ≤ (A.test i).path.scale j z.re /
      (geom.constant * Real.rpow ((A.test i).path.referenceLog j z.re)
        (geom.sidePower + 1)) := by
    have href := geom.reference_positive sign j j z.re hroom.1
    have hbase : 0 < (A.test i).path.referenceLog j z.re := by linarith
    have hrpow : 0 < Real.rpow ((A.test i).path.referenceLog j z.re)
        (geom.sidePower + 1) := Real.rpow_pos_of_pos hbase _
    have hden : 0 < geom.constant * Real.rpow ((A.test i).path.referenceLog j z.re)
        (geom.sidePower + 1) := mul_pos geom.constant_positive hrpow
    exact div_nonneg (Real.exp_pos _).le hden.le
  have hinward_sum : geom.sideWeight *
      (∑ l ∈ Finset.univ.filter (j < ·), (scale l).re) ≤ (scale j).re := by
    change geom.sideWeight * (∑ l ∈ Finset.univ.filter (j < ·), (scale l).re) +
      (A.test i).path.scale j z.re /
        (geom.constant * Real.rpow ((A.test i).path.referenceLog j z.re)
          (geom.sidePower + 1)) ≤ (scale j).re at hinward
    linarith
  have hscale_le : ∀ l : Fin m, j ≤ l → (scale l).re ≤ (scale j).re := by
    intro l hjl
    by_cases heq : l = j
    · subst l
      exact le_rfl
    · have hjlt : j < l := by omega
      have hmem : l ∈ Finset.univ.filter (j < ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩
      have hterm : (scale l).re ≤ ∑ q ∈ Finset.univ.filter (j < ·), (scale q).re :=
        Finset.single_le_sum
          (f := fun q => (scale q).re)
          (fun q hq => hscale_nonneg q (le_of_lt (Finset.mem_filter.mp hq).2)) hmem
      have hsum_mul :
          (∑ q ∈ Finset.univ.filter (j < ·), (scale q).re) ≤
            geom.sideWeight * (∑ q ∈ Finset.univ.filter (j < ·), (scale q).re) := by
        have hweight' : 1 ≤ geom.sideWeight := by linarith
        exact (le_mul_of_one_le_left hsum_nonneg hweight')
      exact hterm.trans (hsum_mul.trans hinward_sum)
  have hterm_bound : ∀ l : Fin m,
      coeff l * (scale l).re ≤ |ell l| * (scale j).re := by
    intro l
    by_cases hc : j ≤ l ∧ l < p
    · have hscale_nonneg' := hscale_nonneg l hc.1
      have hscale_le' := hscale_le l hc.1
      have hcoeff : coeff l = ell l := by simp [coeff, hc]
      rw [hcoeff]
      calc
        ell l * (scale l).re ≤ |ell l| * (scale l).re :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hscale_nonneg'
        _ ≤ |ell l| * (scale j).re :=
          mul_le_mul_of_nonneg_left hscale_le' (abs_nonneg _)
    · have hright : 0 ≤ |ell l| * (scale j).re :=
        mul_nonneg (abs_nonneg _) hscale_j
      simp [coeff, hc]
      exact hright
  have hreal : w.re = ∑ l : Fin m, coeff l * (scale l).re := by
    simp [w, Complex.mul_re, coeff, scale]
  have hsum_coeff :
      (∑ l : Fin m, coeff l * (scale l).re) ≤
        (∑ l : Fin m, |ell l|) * (scale j).re := by
    calc
      (∑ l : Fin m, coeff l * (scale l).re) ≤
          ∑ l : Fin m, |ell l| * (scale j).re :=
        Finset.sum_le_sum fun l _ => hterm_bound l
      _ = (∑ l : Fin m, |ell l|) * (scale j).re := by rw [Finset.sum_mul]
  have hmax : max 0 w.re ≤ (∑ l : Fin m, |ell l|) * (scale j).re := by
    apply max_le
    · exact mul_nonneg (Finset.sum_nonneg fun l _ => abs_nonneg _) hscale_j
    · rw [hreal]
      exact hsum_coeff
  have hraw := hsafe.entering sign j hj0 (prefixCoefficients ell j) hentering [] Q.zeroth z
    hcollar hroom hwin (Or.inl ⟨j, _, rfl, Q.raw_labels sign j hj, hbelow⟩) hwindow
  change logPlusNorm raw ≤ _ at hraw
  rw [hformula]
  calc
    logPlusNorm (raw * Complex.exp w) ≤ logPlusNorm raw + max 0 w.re :=
      logPlusNorm_mul_exp_le raw w
    _ ≤ G.bounds.constant * (scale j).re +
        (∑ l : Fin m, |ell l|) * (scale j).re := add_le_add hraw hmax
    _ = (G.bounds.constant + ∑ l : Fin m, |ell l|) * (scale j).re := by ring

theorem inner_lateral_safe_within (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ (K s : ℝ) (Hl : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ 1 ∧
      (∀ e ∈ Hl.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧ ∀ i u sign z,
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → Hl.Ready (A.test i).path z.re →
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u →
      (A.test i).path.scale (innerNext p q hq) u /
          Real.rpow ((A.test i).path.referenceLog (innerNext p q hq) u)
            ((A.test i).geometry.sidePower + 3) < (A.test i).path.exceptional q →
      |(A.test i).path.referenceLog q z.re - (A.test i).path.referenceLog q u| ≤
        R.collarWindowConstant * Real.log (2 + (A.test i).path.exceptional q) →
      signedHeight sign z = ((A.test i).geometry.room sign q).good z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re + K := by
  let M := Q.inner_proxies hp
  let r := innerNext p q hq
  let A₀ := G.bounds.constant + ∑ l, |ell l|
  let K := 2 * A₀ + G.commonBound + 2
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
    linarith [hA₀, G.commonBound_positive.le]
  have hA₀C : A₀ + G.commonBound ≤ K := by
    dsimp [K]
    linarith [hA₀, G.commonBound_positive.le]
  refine ⟨K, s, Hl, hKpos, hs0, hsle, hHl, ?_⟩
  intro i u sign z hwstart hreadyHl hsafe hentering hwindow hheight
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
  rcases hgeometry with
    ⟨hheightNonneg, hqtop, hcoupled, hcollarq, hroomr, htopr, hproxyDomain⟩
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
  have happrox := M.scale_approximation i q r sign r z hq
    (Or.inr (by simp [r, innerNext])) (by simp [r, innerNext])
    hproxyDomain hheightNonneg hqtop hroomr htopr hfar
  have habs : |(M.scale i r z -
      ((A.test i).geometry.determination sign r).scale r z).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (happrox.trans herr)
  have hscale : (((A.test i).geometry.determination sign r).scale r z).re ≤
      (M.scale i r z).re + 1 := by
    have hlow := (abs_le.mp habs).1
    rw [Complex.sub_re] at hlow
    linarith
  have hrpositive : 0 < r.val := by dsimp [r, innerNext]; omega
  have hpred : (⟨r.val - 1, by omega⟩ : Fin m) = q := by
    apply Fin.ext
    change q.val + 1 - 1 = q.val
    omega
  have hexceptional : (A.test i).path.enteringExceptional r =
      (A.test i).path.exceptional q := by
    unfold FreePath.enteringExceptional
    simp only [dif_pos hrpositive]
    exact congrArg (A.test i).path.exceptional hpred
  have hentering' :
      (A.test i).path.scale r u /
          Real.rpow ((A.test i).path.referenceLog r u)
            ((A.test i).geometry.sidePower + 3) <
        (A.test i).path.enteringExceptional r := by
    rw [hexceptional]
    simpa [r] using hentering
  have hwindow' :
      |(A.test i).path.referenceLog ⟨r.val - 1, by omega⟩ z.re -
          (A.test i).path.referenceLog ⟨r.val - 1, by omega⟩ u| ≤
        R.collarWindowConstant * Real.log (2 + (A.test i).path.enteringExceptional r) := by
    rw [hexceptional]
    simpa only [hpred] using hwindow
  have hpiece := inner_lateral_piece_entering G Q i sign r hrp hrpositive hsafe
    hentering' hcollarq hroomr hready hwindow'
  have hraw : logPlusNorm bandValue ≤
      A₀ * (((A.test i).geometry.determination sign r).scale r z).re :=
    hpiece
  have hrawProxy : logPlusNorm bandValue ≤ A₀ * (M.scale i r z).re + A₀ := by
    calc
      logPlusNorm bandValue ≤
          A₀ * (((A.test i).geometry.determination sign r).scale r z).re := hraw
      _ ≤ A₀ * ((M.scale i r z).re + 1) :=
        mul_le_mul_of_nonneg_left hscale hA₀
      _ = A₀ * (M.scale i r z).re + A₀ := by ring
  have hbase : logPlusNorm (fullCoupledValue G i z) ≤
      A₀ * (M.scale i r z).re + (A₀ + G.commonBound) := by
    have := hvalue
    linarith [hrawProxy]
  have hmulScale : A₀ * (M.scale i r z).re ≤ K * (M.scale i r z).re :=
    mul_le_mul_of_nonneg_right hA₀K hproxy
  calc
    logPlusNorm (fullCoupledValue G i z) ≤
        A₀ * (M.scale i r z).re + (A₀ + G.commonBound) := hbase
    _ ≤ K * (M.scale i r z).re + K := add_le_add hmulScale hA₀C
    _ = K * ((Q.inner_proxies hp).scale i r z).re + K := by rfl
    _ = K * ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re + K := by
      simp [r]

/-- `inner_lateral_safe_within` without the bound of its width. -/
theorem inner_lateral_safe (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ (K s : ℝ) (Hl : RateThreshold m), 0 < K ∧ 0 ≤ s ∧
      (∀ e ∈ Hl.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧ ∀ i u sign z,
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → Hl.Ready (A.test i).path z.re →
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u →
      (A.test i).path.scale (innerNext p q hq) u /
          Real.rpow ((A.test i).path.referenceLog (innerNext p q hq) u)
            ((A.test i).geometry.sidePower + 3) < (A.test i).path.exceptional q →
      |(A.test i).path.referenceLog q z.re - (A.test i).path.referenceLog q u| ≤
        R.collarWindowConstant * Real.log (2 + (A.test i).path.exceptional q) →
      signedHeight sign z = ((A.test i).geometry.room sign q).good z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re + K := by
  obtain ⟨K, s, Hl, hK, hs, -, hHl, h⟩ := inner_lateral_safe_within G Q hp q hq
  exact ⟨K, s, Hl, hK, hs, hHl, h⟩

end Hilbert16.Separation
