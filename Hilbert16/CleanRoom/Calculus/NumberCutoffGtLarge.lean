import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralComparisons
import Hilbert16.CleanRoom.Calculus.NumberCutoffGtLargePoint
import Hilbert16.CleanRoom.Calculus.NumberGapWindows
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.BoundedJoinRatios
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffGtEngine
import Hilbert16.Separation.CutoffGtLarge
import Hilbert16.Separation.CutoffGtRegimes
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LargeSlopeBackshift
import Hilbert16.Separation.LargeSlopeLeading
import Hilbert16.Separation.OuterLeadingRatios
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.SourceEscape
import Hilbert16.Separation.SourceGaps
import Hilbert16.Separation.SourceWindows
/-! # The large-slope cutoff ratio beyond the outer index with a relative gap speed which is a number

The ratio of a cutoff source whose leading child lies beyond the outer index to a central target of large slope
(`exists_large_slope_ratio_cutoff_gt_of_window`) reads the constant of the members' geometries in its exponent only
through two backward Grönwall losses of the outer gap: at the source (`e^{-C D}`) and at the angular backshift of the
leading child (`e^{-C D₂}`, `leading_scale_mul_ge_gap`). Where the relative gap speed is at most a number `Ns` times
the next rate past a level `L₀`, both losses read `Ns` in place of `C`
(`leading_scale_mul_ge_gap_of_levels`, `large_regime_cutoff_cost_of_levels`,
`exists_large_slope_ratio_cutoff_gt_of_window_of_speed`); the threshold lifts the target past the level.
Source: `02-flags.tex:380–497`; `03-separation.tex:544–548, 640–760`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The backshift bound where the relative gap speed is at most a number `Ns` times the next rate past a level `L₀`,
the target lying past that level: the leading scale times the angular factor `q` dominates the fraction `e^{-Ns D₂}`
of the target gap, up to `C₀`. -/
theorem leading_scale_mul_ge_gap_of_levels (i : ι) (horder : 2 ≤ (A.test i).geometry.jetOrder)
    (hp : 0 < p.val) {r σ : Fin m} (hpσ : p < σ) (hr : r ∉ Set.range F.freeNode)
    (hrq : r ≤ previousLevel p hp) (hbefore : ∀ l, l < σ → F.coefficient r l = 0)
    {C0 ua u D2 q : ℝ} (hC : (A.test i).geometry.constant ≤ C0) (hC0 : A.commonBound ≤ C0)
    (hua : (A.test i).geometry.commonStart < ua)
    (hposa : ∀ (j : Fin m) (hj : j.val + 1 < m),
      0 < (A.test i).path.referenceLog j ua - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ ua)
    (hu : (A.test i).geometry.commonStart + 1 ≤ u)
    (hJ1 : 1 ≤ (A.test i).path.referenceLog p u - (A.test i).path.referenceLog σ u)
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hdq : ((A.test i).path.rate p u - (A.test i).path.rate σ u) / (A.test i).path.rate p u ≤ q)
    (hD2 : 0 ≤ D2)
    (hdrop : (A.test i).path.referenceLog p ua - D2 ≤ (A.test i).path.referenceLog p u + Real.log q)
    (hfD2 : (A.test i).geometry.constant * D2 + 1 ≤ (A.test i).path.referenceLog p u + Real.log q)
    (hshort : 2 * (-Real.log q) / (A.test i).path.rate p u < 1)
    (hsmallp : (A.test i).geometry.constant ^ 2 *
      (1 + Real.log ((A.test i).path.referenceLog p u)) ^ (A.test i).geometry.polylogPower *
        (2 * (-Real.log q) / (A.test i).path.rate p u) ≤ 1 / 2)
    (hsmallJ : (A.test i).geometry.constant ^ 2 *
      (1 + Real.log ((A.test i).path.referenceLog p u - (A.test i).path.referenceLog σ u)) ^
        (A.test i).geometry.polylogPower * (2 * (-Real.log q) / (A.test i).path.rate p u) ≤ 1 / 2)
    (Ns L₀ : ℝ) (hNs : 0 ≤ Ns) (hspeed : ∀ (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        Ns * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (hLf : L₀ + D2 ≤ (A.test i).path.referenceLog p ua)
    (hLg : L₀ ≤ precedingGap (A.test i).path p hp ua * Real.exp (-(C0 * D2))) :
    precedingGap (A.test i).path p hp ua * Real.exp (-(Ns * D2)) - C0 ≤
      Real.exp 5 * (∑ l, |F.coefficient r l|) *
        (Real.exp ((A.test i).path.referenceLog σ u) * q) := by
  set P := (A.test i).path with hP
  set geometry := (A.test i).geometry with hgeometry
  have hgC := geometry.constant_positive
  have hcu : geometry.commonStart < u := by linarith
  set L := -Real.log q with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; linarith [Real.log_nonpos hq0.le hq1]
  have hΛ := rate_pos_of_commonStart_lt geometry p hcu
  have hwin : geometry.commonStart < u - 2 * L / P.rate p u := by linarith
  obtain ⟨u', hu'1, hu'2, hval, hJ⟩ := exists_backshift_point geometry horder hpσ hL0 hcu hwin hJ1
    hsmallp hsmallJ
  have hcu' : geometry.commonStart < u' := hwin.trans_le hu'1
  -- the target gap persists at the lowered position
  have hval' : P.referenceLog p u' = P.referenceLog p u + Real.log q := by rw [hval, hLdef]; ring
  have hLg' : L₀ ≤ (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua) *
      Real.exp (-(geometry.constant * D2)) := by
    have hlt : previousLevel p hp < p := by change p.val - 1 < p.val; omega
    have hg0 : 0 ≤ P.referenceLog (previousLevel p hp) ua - P.referenceLog p ua := by
      have := antitone_referenceLog_of_adjacent P ua (fun j hj => by linarith [hposa j hj]) hlt.le
      linarith
    have hexpC0 : Real.exp (-(C0 * D2)) ≤ Real.exp (-(geometry.constant * D2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : L₀ ≤ (P.referenceLog (previousLevel p hp) ua - P.referenceLog p ua) *
        Real.exp (-(C0 * D2)) := hLg
    have h2 := mul_le_mul_of_nonneg_left hexpC0 hg0
    show L₀ ≤ (P.referenceLog (previousLevel p hp) ua - P.referenceLog p ua) *
      Real.exp (-(geometry.constant * D2))
    linarith
  obtain ⟨_, hposz', hgz'⟩ := source_window_of_levels geometry Ns L₀ hNs hp hD2 hua hcu' hposa
    (by rw [hval']; linarith) (by rw [hval']; exact hfD2) hspeed hLf hLg'
  have horder' := antitone_referenceLog_of_adjacent P u' (fun j hj => by linarith [hposz' j hj])
  -- the gap to the leading child grows by at most five
  have hσpu : P.referenceLog σ u' ≤ P.referenceLog p u' := horder' hpσ.le
  have hJdiff := hJ (by linarith)
  have hd : 0 < (P.rate p u - P.rate σ u) / P.rate p u := by
    have := geometry.real_rate_order true p p σ u (by rw [geometry.common_start]; exact hcu) hpσ
    exact div_pos (by linarith) hΛ
  have hLd := neg_log_mul_le_one hd hdq
  rw [← hLdef] at hLd
  have hJ5 : (P.referenceLog p u - P.referenceLog σ u) - (P.referenceLog p u' - P.referenceLog σ u') ≤
      5 := by linarith
  have hσshift : P.referenceLog σ u' - 5 ≤ P.referenceLog σ u + Real.log q := by
    linarith [hJ5, hval']
  have hexpq : Real.exp (P.referenceLog σ u') ≤
      Real.exp 5 * (Real.exp (P.referenceLog σ u) * q) := by
    have h := Real.exp_le_exp.mpr hσshift
    rw [Real.exp_add, Real.exp_log hq0, Real.exp_sub] at h
    rw [div_le_iff₀ (Real.exp_pos _)] at h
    linarith
  -- the cutoff node dominates the target gap and is a multiple of the leading scale
  have hdep := referenceLog_dependent_le_outer_scale (A := A) (p := σ) i hcu' hr hbefore
    (fun l hl => horder' hl)
  have hrq' : P.referenceLog (previousLevel p hp) u' ≤ P.referenceLog r u' := horder' hrq
  have hfp0 : 0 ≤ P.referenceLog p u' := by
    rw [hval']; linarith [mul_nonneg hgC.le hD2]
  have hgap_u' : precedingGap P p hp u' ≤ P.referenceLog r u' := by
    unfold precedingGap; linarith
  have hga0 : 0 ≤ precedingGap P p hp ua := by
    have hlt : previousLevel p hp < p := by change p.val - 1 < p.val; omega
    have := antitone_referenceLog_of_adjacent P ua (fun j hj => by linarith [hposa j hj]) hlt.le
    unfold precedingGap; linarith
  have hgz : precedingGap P p hp ua * Real.exp (-(Ns * D2)) ≤ precedingGap P p hp u' := hgz'
  have hS : 0 ≤ ∑ l, |F.coefficient r l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hscale : (∑ l, |F.coefficient r l|) * P.scale σ u' ≤
      (∑ l, |F.coefficient r l|) * (Real.exp 5 * (Real.exp (P.referenceLog σ u) * q)) :=
    mul_le_mul_of_nonneg_left hexpq hS
  have : (∑ l, |F.coefficient r l|) * (Real.exp 5 * (Real.exp (P.referenceLog σ u) * q)) =
      Real.exp 5 * (∑ l, |F.coefficient r l|) * (Real.exp (P.referenceLog σ u) * q) := by ring
  linarith

set_option maxHeartbeats 16000000 in
/-- The large regime of a later leading child where the relative gap speed is at most a number `Ns` times the next
rate past a level `L₀`: its buffer pays the outer scale and the losses, and its cosine, through the angular backshift,
pays a fixed multiple of the target gap, the backshift losing `e^{-Ns D₂}`. Source: `03-separation.tex:718–760`. -/
theorem large_regime_cutoff_cost_of_levels {G : CoupledFamily A E p ell} (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) {i : ι} (hp : 0 < p.val) {a z : ℂ} {sourceSign : Bool}
    {q : Fin (G.packet i sourceSign).sourceCount} {r child : Fin m}
    (hr : r ∉ Set.range F.freeNode) (hrq : r ≤ previousLevel p hp)
    (hjp : (G.packet i sourceSign).sourceBand q ≤ p) (hchildp : p < child)
    (hpositive : 0 < F.coefficient r child) (hchildbefore : ∀ l, l < child → F.coefficient r l = 0)
    {ρ compc D2 κ2 Smax Cp α β K3 K5 Tw Tls c acoefL KL cS g0 : ℝ}
    (hρ : 0 < ρ) (hcompc : 0 < compc) (hD20 : 0 ≤ D2)
    (Ns L₀ : ℝ) (hNs : 0 ≤ Ns) (hspeed : ∀ (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        Ns * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (hLf2 : L₀ + D2 ≤ (A.test i).path.referenceLog p a.re)
    (hLg2 : L₀ ≤ precedingGap (A.test i).path p hp a.re * Real.exp (-(A.commonBound * D2)))
    (hκ2 : κ2 = Real.exp (-(Ns * D2)))
    (hSrS : ∑ l, |F.coefficient r l| ≤ Smax) (hSmax1 : 1 ≤ Smax)
    (hCp : Cp = (R.taylorOrder + 2 : ℝ) * A.commonBound)
    (hα : α = acoefL * κ2 / (24 * Real.exp 1 * Real.exp 5 * Smax))
    (hβ : β = acoefL * A.commonBound / (24 * Real.exp 1 * Real.exp 5 * Smax))
    (hαpos : 0 < α) (hcα : c ≤ α / 2) (hacoefL : 0 < acoefL)
    (hK5 : K5 = Real.log (1 + A.commonBound ^ 2) + Q.polylogPower + 1)
    (hTw : ∀ x : ℝ, Tw ≤ x →
      4 * K5 * A.commonBound * (1 + A.commonBound ^ 2) * (1 + Real.log x) ^ (Q.polylogPower + 1) ≤ x)
    (hTls : ∀ t f : ℝ, Tls ≤ t → 0 ≤ f →
      cS * t ^ 2 ≤ Real.exp f * (1 + f) ^ (2 * Q.polylogPower + 2) →
      1 * t * (1 + Real.log t) ^ 0 + (Q.bufferPower : ℝ) * f + K3 ≤
        acoefL * Real.exp f / (4 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)))
    (hK3 : Real.log B.comparison - Real.log G.sourcePrecision + 1 +
        (Q.bufferPower : ℝ) * Real.log KL ≤ K3)
    (hacommon : (A.test i).geometry.commonStart < a.re)
    (hposa : ∀ (j : Fin m) (hj : j.val + 1 < m),
      0 < (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ a.re)
    (hzcommon : (A.test i).geometry.commonStart < z.re)
    (hmz : (A.test i).geometry.commonStart + 1 ≤ z.re)
    (hxa : (A.test i).path.scale p a.re / compc ≤ B.x i a) (hx : ρ * B.x i a ≤ B.x i z)
    (hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re)
    (hxbig : 2 * (2 + |B.sideWeight| * (m : ℝ)) ≤ B.x i z)
    (hbar : B.x i z ≤ Real.exp ((A.test i).path.referenceLog p z.re + 1) *
        Real.cos ((((A.test i).geometry.determination sourceSign
          ((G.packet i sourceSign).sourceBand q)).logarithm p z).im) +
      (2 + |B.sideWeight| * (m : ℝ)))
    (hcosp : 0 ≤ Real.cos ((((A.test i).geometry.determination sourceSign
          ((G.packet i sourceSign).sourceBand q)).logarithm p z).im))
    (hcost : Real.exp (Real.log G.sourcePrecision +
            ((acoefL * (A.test i).path.scale child z.re /
                (2 * (A.commonBound + 1) *
                  (1 + (A.test i).path.referenceLog child z.re) ^ (Q.bufferPower + 5)) -
                (R.taylorOrder + 2 : ℝ) * A.commonBound) +
              (acoefL / 12 * Real.exp ((A.test i).path.referenceLog child z.re - 1) *
                  min 1 (Real.cos ((((A.test i).geometry.determination sourceSign
                    ((G.packet i sourceSign).sourceBand q)).logarithm p z).im) +
                    ((A.test i).path.rate p z.re - (A.test i).path.rate child z.re) /
                      (A.test i).path.rate p z.re) -
                (R.taylorOrder + 2 : ℝ) * A.commonBound)) / 2 - 1 -
            (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log KL)) ≤
          ((G.packet i sourceSign).source q).cost z)
    (hJ1 : 1 ≤ (A.test i).path.referenceLog p z.re - (A.test i).path.referenceLog child z.re)
    (hfσ0 : 0 ≤ (A.test i).path.referenceLog child z.re)
    (hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤ D2)
    (hlogD2 : |Real.log (2 * Real.exp 1 * compc / ρ)| ≤ D2)
    (ht0 : A.commonBound * D2 + D2 + 1 ≤ (A.test i).path.referenceLog p a.re)
    (htTw : Tw ≤ (A.test i).path.referenceLog p z.re)
    (htTls : Tls ≤ (A.test i).path.referenceLog p z.re)
    (hg0 : 2 * (β + Cp) / α + A.commonBound / κ2 ≤ g0)
    (hg0eq : g0 = precedingGap (A.test i).path p hp a.re)
    (hregime : cS * (A.test i).path.referenceLog p z.re ^ 2 <
      Real.exp ((A.test i).path.referenceLog child z.re) *
        (1 + (A.test i).path.referenceLog child z.re) ^ (2 * Q.polylogPower + 2)) :
    Real.exp (c * g0) * B.x i z ≤ ((G.packet i sourceSign).source q).cost z := by
  have hC0 := A.commonBound_positive
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  have hPg := Q.polylog_bound i
  have hcompB := B.comparison_positive
  have hκ2pos : 0 < κ2 := by rw [hκ2]; exact Real.exp_pos _
  set E0 := 2 + |B.sideWeight| * (m : ℝ) with hE0eq
  set t0 := (A.test i).path.referenceLog p a.re with ht0def
  set t := (A.test i).path.referenceLog p z.re with htdef
  set j := (G.packet i sourceSign).sourceBand q with hjdef
  set η := Real.cos ((((A.test i).geometry.determination sourceSign j).logarithm p z).im) with hη
  set fσ := (A.test i).path.referenceLog child z.re with hfσ
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  have hg00 : 0 ≤ g0 := by
    have : 0 ≤ 2 * (β + Cp) / α := by positivity
    have : 0 ≤ A.commonBound / κ2 := by positivity
    linarith
  have hroomz : ∀ s l, ((A.test i).geometry.room s l).start < z.re := by
    intro s l; rw [(A.test i).geometry.common_start]; exact hzcommon
  have hΛp : 0 < (A.test i).path.rate p z.re := rate_pos_of_commonStart_lt _ p hzcommon
  have hordσ := (A.test i).geometry.real_rate_order sourceSign j p child z.re (hroomz _ _) hchildp
  set dd := ((A.test i).path.rate p z.re - (A.test i).path.rate child z.re) /
    (A.test i).path.rate p z.re with hdd
  have hdd0 : 0 < dd := div_pos (by linarith) hΛp
  have hdd1 : dd ≤ 1 := by
    rw [hdd, div_le_one hΛp]
    linarith [rate_pos_of_commonStart_lt (A.test i).geometry child hzcommon]
  -- the outer cosine at the source
  have hxa' : Real.exp t0 / compc ≤ B.x i a := hxa
  have hxz2 : ρ * (Real.exp t0 / compc) ≤ B.x i z := by
    have := mul_le_mul_of_nonneg_left hxa' hρ.le
    linarith
  have hηlow : ρ * Real.exp t0 / (2 * compc) ≤ Real.exp (t + 1) * η := by
    have h1 : ρ * Real.exp t0 / (2 * compc) = ρ * (Real.exp t0 / compc) / 2 := by
      field_simp
    rw [h1]
    linarith
  have hη0 : 0 < η := by
    have h : 0 < Real.exp (t + 1) * η := lt_of_lt_of_le (by positivity) hηlow
    exact pos_of_mul_pos_right h (Real.exp_pos _).le
  set qv := min 1 (η + dd) with hqv
  have hqv0 : 0 < qv := lt_min one_pos (by linarith)
  have hqv1 : qv ≤ 1 := min_le_left _ _
  have hqvd : dd ≤ qv := le_min hdd1 (by linarith)
  -- the lowered outer logarithm stays within a bounded drop of the target
  have hdropq : t0 - D2 ≤ t + Real.log qv := by
    by_cases h1 : 1 ≤ η + dd
    · rw [hqv, min_eq_left h1, Real.log_one]; linarith
    · rw [hqv, min_eq_right (le_of_not_ge h1)]
      have hlogη : t0 - t - Real.log (2 * Real.exp 1 * compc / ρ) ≤ Real.log η := by
        rw [Real.le_log_iff_exp_le hη0]
        have hexp : Real.exp (t0 - t - Real.log (2 * Real.exp 1 * compc / ρ)) =
            ρ * Real.exp t0 / (2 * compc) / Real.exp (t + 1) := by
          rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity), Real.exp_add]
          field_simp
        rw [hexp, div_le_iff₀ (Real.exp_pos _)]
        linarith
      have hlogle : Real.log η ≤ Real.log (η + dd) := Real.log_le_log hη0 (by linarith)
      have := le_abs_self (Real.log (2 * Real.exp 1 * compc / ρ))
      linarith
  -- the backshift window is short
  have hgapspeed : 1 / A.commonBound ≤
      (A.test i).path.rate p z.re - (A.test i).path.rate child z.re := by
    have h := ((A.test i).geometry.real_gap_bounds sourceSign j p child z.re (hroomz _ _) hchildp).1
    have h1 : 1 / A.commonBound ≤ 1 / (A.test i).geometry.constant :=
      one_div_le_one_div_of_le hgC hgconst
    have h2 : 1 / (A.test i).geometry.constant ≤ (t - fσ) / (A.test i).geometry.constant :=
      div_le_div_of_nonneg_right hJ1 hgC.le
    linarith
  have hratepoly := rate_le_poly (A.test i).geometry hgconst hPg p hzcommon
  have ht1 : 1 ≤ t := by linarith
  have hlogt := Real.log_nonneg ht1
  have hΛplow : t / A.commonBound ≤ (A.test i).path.rate p z.re :=
    (div_le_div_of_nonneg_left (by linarith) hgC hgconst).trans
      ((A.test i).geometry.real_rate_bounds sourceSign j p z.re (hroomz _ _)).1
  have hLle : -Real.log qv ≤ K5 * (1 + Real.log t) := by
    have hdlow : 1 / (A.commonBound * (A.test i).path.rate p z.re) ≤ qv := by
      refine le_trans ?_ hqvd
      rw [hdd, div_le_div_iff₀ (by positivity) hΛp]
      have := mul_le_mul_of_nonneg_left hgapspeed hC0.le
      rw [mul_one_div_cancel hC0.ne'] at this
      nlinarith
    have hlog1 : -Real.log qv ≤ Real.log (A.commonBound * (A.test i).path.rate p z.re) := by
      have := Real.log_le_log (by positivity) hdlow
      rw [one_div, Real.log_inv] at this
      linarith
    have hlog2 : Real.log (A.commonBound * (A.test i).path.rate p z.re) ≤
        Real.log (1 + A.commonBound ^ 2) + (Q.polylogPower + 1 : ℝ) * Real.log (1 + t) := by
      have h1 : A.commonBound * (A.test i).path.rate p z.re ≤
          (1 + A.commonBound ^ 2) * (1 + t) ^ (Q.polylogPower + 1) := by
        have := mul_le_mul_of_nonneg_left hratepoly hC0.le
        have h2 : A.commonBound * (A.commonBound * (1 + t) ^ (Q.polylogPower + 1)) ≤
            (1 + A.commonBound ^ 2) * (1 + t) ^ (Q.polylogPower + 1) := by
          have : 0 ≤ (1 + t) ^ (Q.polylogPower + 1) := by positivity
          nlinarith
        linarith
      have h3 := Real.log_le_log (by positivity) h1
      have h4 : Real.log ((1 + A.commonBound ^ 2) * (1 + t) ^ (Q.polylogPower + 1)) =
          Real.log (1 + A.commonBound ^ 2) + (Q.polylogPower + 1 : ℝ) * Real.log (1 + t) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        ring
      linarith
    have hlog3 : Real.log (1 + t) ≤ 1 + Real.log t := by
      have h1 : Real.log (1 + t) ≤ Real.log (2 * t) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
      linarith
    rw [hK5]
    have hP0 : (0 : ℝ) ≤ Q.polylogPower + 1 := by positivity
    have h5 := mul_le_mul_of_nonneg_left hlog3 hP0
    have hlogC := Real.log_nonneg (show (1 : ℝ) ≤ 1 + A.commonBound ^ 2 by nlinarith)
    have h6 : Real.log (1 + A.commonBound ^ 2) ≤ Real.log (1 + A.commonBound ^ 2) * (1 + Real.log t) :=
      le_mul_of_one_le_right hlogC (by linarith)
    have h7 : (Real.log (1 + A.commonBound ^ 2) + Q.polylogPower + 1) * (1 + Real.log t) =
        Real.log (1 + A.commonBound ^ 2) * (1 + Real.log t) +
          (Q.polylogPower + 1 : ℝ) * (1 + Real.log t) := by ring
    linarith
  have hLq0 : 0 ≤ -Real.log qv := by linarith [Real.log_nonpos hqv0.le hqv1]
  have hTwt := hTw t htTw
  have hpoly1 : 1 + Real.log t ≤ (1 + Real.log t) ^ (Q.polylogPower + 1) :=
    le_self_pow₀ (by linarith) (by omega)
  have hK51 : 0 ≤ K5 := by
    rw [hK5]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + A.commonBound ^ 2 by nlinarith)
    positivity
  have hwinlen : 2 * (-Real.log qv) / (A.test i).path.rate p z.re ≤
      2 * K5 * A.commonBound * (1 + Real.log t) / t := by
    rw [div_le_div_iff₀ hΛp (by linarith)]
    have h1 : t ≤ A.commonBound * (A.test i).path.rate p z.re := by
      rw [div_le_iff₀ hC0] at hΛplow; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 2 * (-Real.log qv))
    have h3 := mul_le_mul_of_nonneg_left hLle (by positivity :
      (0:ℝ) ≤ 2 * A.commonBound * (A.test i).path.rate p z.re)
    nlinarith
  have hbig : 4 * K5 * A.commonBound * (1 + A.commonBound ^ 2) * (1 + Real.log t) ≤ t := by
    have := mul_le_mul_of_nonneg_left hpoly1
      (by positivity : (0:ℝ) ≤ 4 * K5 * A.commonBound * (1 + A.commonBound ^ 2))
    linarith
  have hshort : 2 * (-Real.log qv) / (A.test i).path.rate p z.re < 1 := by
    refine lt_of_le_of_lt hwinlen ?_
    rw [div_lt_one (by linarith)]
    have h1 : 2 * K5 * A.commonBound * (1 + Real.log t) ≤
        4 * K5 * A.commonBound * (1 + A.commonBound ^ 2) * (1 + Real.log t) / 2 := by
      have : 0 ≤ K5 * A.commonBound * (1 + Real.log t) := by positivity
      nlinarith
    linarith
  have hsmallgen : ∀ y : ℝ, 1 ≤ y → y ≤ t → (A.test i).geometry.constant ^ 2 *
      (1 + Real.log y) ^ (A.test i).geometry.polylogPower *
        (2 * (-Real.log qv) / (A.test i).path.rate p z.re) ≤ 1 / 2 := by
    intro y hy1 hyt
    have hlogy := Real.log_nonneg hy1
    have hlogyt : Real.log y ≤ Real.log t := Real.log_le_log (by linarith) hyt
    have hpow : (1 + Real.log y) ^ (A.test i).geometry.polylogPower ≤
        (1 + Real.log t) ^ Q.polylogPower :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hPg)
    have hC2 : (A.test i).geometry.constant ^ 2 ≤ A.commonBound ^ 2 :=
      pow_le_pow_left₀ hgC.le hgconst 2
    have hwin0 : 0 ≤ 2 * (-Real.log qv) / (A.test i).path.rate p z.re := by positivity
    calc (A.test i).geometry.constant ^ 2 * (1 + Real.log y) ^ (A.test i).geometry.polylogPower *
          (2 * (-Real.log qv) / (A.test i).path.rate p z.re) ≤
        A.commonBound ^ 2 * (1 + Real.log t) ^ Q.polylogPower *
          (2 * K5 * A.commonBound * (1 + Real.log t) / t) :=
          mul_le_mul (mul_le_mul hC2 hpow (by positivity) (by positivity)) hwinlen hwin0
            (by positivity)
      _ = 2 * K5 * A.commonBound ^ 3 * (1 + Real.log t) ^ (Q.polylogPower + 1) / t := by
          rw [pow_succ]; field_simp; ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]
          have h3 : A.commonBound ^ 3 ≤ A.commonBound * (1 + A.commonBound ^ 2) := by nlinarith
          have h4 : 2 * K5 * A.commonBound ^ 3 * (1 + Real.log t) ^ (Q.polylogPower + 1) ≤
              2 * K5 * (A.commonBound * (1 + A.commonBound ^ 2)) *
                (1 + Real.log t) ^ (Q.polylogPower + 1) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
              (by positivity)
          linarith
  have hfD2 : (A.test i).geometry.constant * D2 + 1 ≤ t + Real.log qv := by
    have h3 : (A.test i).geometry.constant * D2 ≤ A.commonBound * D2 :=
      mul_le_mul_of_nonneg_right hgconst hD20
    linarith
  have hback := leading_scale_mul_ge_gap_of_levels i (Q.second_order i) hp hchildp hr hrq hchildbefore
    hgconst le_rfl hacommon hposa hmz hJ1 hqv0 hqv1 hqvd hD20 hdropq hfD2 hshort
    (hsmallgen t ht1 le_rfl) (hsmallgen (t - fσ) hJ1 (by linarith)) Ns L₀ hNs hspeed hLf2 hLg2
  rw [← hκ2, ← hg0eq] at hback
  -- the leading cosine term pays a fixed multiple of the target gap
  have hgκ2 : A.commonBound ≤ g0 * κ2 := by
    have hTg' : A.commonBound / κ2 ≤ g0 := by
      have : 0 ≤ 2 * (β + Cp) / α := by positivity
      linarith
    rw [div_le_iff₀ hκ2pos] at hTg'
    linarith
  have hscaleq : (g0 * κ2 - A.commonBound) / (Real.exp 5 * Smax) ≤ Real.exp fσ * qv := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : Real.exp 5 * (∑ l, |F.coefficient r l|) * (Real.exp fσ * qv) ≤
        Real.exp 5 * Smax * (Real.exp fσ * qv) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSrS (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le hqv0.le)
    linarith
  have hL2 : c * g0 + Cp / 2 ≤ (acoefL / 12 * Real.exp (fσ - 1) * qv - Cp) / 2 := by
    have hexp1 : Real.exp (fσ - 1) = Real.exp fσ / Real.exp 1 := Real.exp_sub _ _
    have h1 : acoefL / 12 * Real.exp (fσ - 1) * qv =
        acoefL / (12 * Real.exp 1) * (Real.exp fσ * qv) := by rw [hexp1]; field_simp
    have h2 := mul_le_mul_of_nonneg_left hscaleq
      (by positivity : (0:ℝ) ≤ acoefL / (12 * Real.exp 1))
    have h3 : acoefL / (12 * Real.exp 1) * ((g0 * κ2 - A.commonBound) / (Real.exp 5 * Smax)) =
        2 * (α * g0 - β) := by
      rw [hα, hβ]; field_simp; ring
    have hTg2 : 2 * (β + Cp) / α ≤ g0 := by
      have : 0 ≤ A.commonBound / κ2 := by positivity
      linarith
    rw [div_le_iff₀ hαpos] at hTg2
    have hcg : c * g0 ≤ α / 2 * g0 := mul_le_mul_of_nonneg_right hcα hg00
    linarith
  -- the buffer term pays the outer scale and the losses
  have hscal := hTls t fσ htTls hfσ0 hregime.le
  simp only [pow_zero, mul_one, one_mul] at hscal
  have hL1 : t + (Q.bufferPower : ℝ) * fσ + K3 + Cp / 2 ≤
      (acoefL * (A.test i).path.scale child z.re /
        (2 * (A.commonBound + 1) * (1 + fσ) ^ (Q.bufferPower + 5)) - Cp) / 2 + Cp := by
    have heq : (acoefL * (A.test i).path.scale child z.re /
        (2 * (A.commonBound + 1) * (1 + fσ) ^ (Q.bufferPower + 5)) - Cp) / 2 + Cp =
        acoefL * Real.exp fσ / (4 * (A.commonBound + 1) * (1 + fσ) ^ (Q.bufferPower + 5)) +
          Cp / 2 := by
      simp only [FreePath.scale]; field_simp; ring
    rw [heq]
    linarith
  -- assemble
  rw [← hCp] at hcost
  have hexpo : c * g0 + t + Real.log B.comparison ≤ Real.log G.sourcePrecision +
      ((acoefL * (A.test i).path.scale child z.re /
          (2 * (A.commonBound + 1) * (1 + fσ) ^ (Q.bufferPower + 5)) - Cp) +
        (acoefL / 12 * Real.exp (fσ - 1) * qv - Cp)) / 2 - 1 -
      (Q.bufferPower : ℝ) * (fσ + Real.log KL) := by
    linarith
  calc Real.exp (c * g0) * B.x i z ≤ Real.exp (c * g0) * (B.comparison * Real.exp t) :=
        mul_le_mul_of_nonneg_left hxz (Real.exp_pos _).le
    _ = Real.exp (c * g0 + t + Real.log B.comparison) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hcompB]; ring
    _ ≤ _ := (Real.exp_le_exp.mpr hexpo).trans hcost

/-- The exponent of the large-slope ratio of cutoffs beyond the outer index: the smaller of `e^{-N D}/4` and
`acoef e^{-N D₂} / (48 e⁶ Smax)`, with `D` the logarithm of the central comparison times the barrier comparison over `ρ`
and `D₂ = D + |log (2 e c / ρ)|`, `c` the central comparison. -/
noncomputable def largeCutoffGtFactor (N comparison ρ acoef Smax : ℝ) : ℝ :=
  min (Real.exp (-(N * max 0 (Real.log (proxyCentralComparison comparison * comparison / ρ)))) / 4)
    (acoef * Real.exp (-(N * (max 0 (Real.log (proxyCentralComparison comparison * comparison / ρ)) +
      |Real.log (2 * Real.exp 1 * proxyCentralComparison comparison / ρ)|))) /
        (24 * Real.exp 1 * Real.exp 5 * Smax) / 2)

set_option maxHeartbeats 32000000 in
/-- Large-slope ratio for cutoff sources whose leading child lies beyond the outer index, where the relative gap speed
of the members is at most a number `Ns` times the next rate past a level `L₀`: the exponent is the smaller of
`e^{-Ns D}/4` and a multiple of `e^{-Ns D₂}` by numbers of the signature; the constants of the members enter only the
threshold. Source: `02-flags.tex:380–497`; `03-separation.tex:544–548, 640–760`. -/
theorem exists_large_slope_ratio_cutoff_gt_of_window_of_speed (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) (Ns L₀ : ℝ) (hNs : 0 ≤ Ns)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        Ns * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child) :
    ∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, M = 1 ∧ 0 < M ∧
      ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          M ≤ precedingSlope (A.test i).path p hp a.re →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            (A.test i).geometry.commonStart + 1 ≤ z.re →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → p < child →
            Real.exp (largeCutoffGtFactor Ns B.comparison ρ acoef (∑ r, ∑ l, |F.coefficient r l| + 1) *
              precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  by_cases hp0 : p.val = 0
  · intro ρ _
    refine ⟨1, rfl, one_pos, far, fun _ _ h => h, ?_⟩
    intro i hp
    exact absurd hp (by omega)
  have htaylor : 1 ≤ R.taylorOrder := le_trans (by norm_num) (Q.taylor_order (Nat.pos_of_ne_zero hp0))
  obtain ⟨δ, Te, Lmin, Smin, Kc, cS, acoefE, KE, hδ, hTe1, hL1, hS1, hKc, hcS, _, _, hengine⟩ :=
    exists_cutoff_gt_engine Q B htaylor
  obtain ⟨δL, TL, LminL, SminL, KL, hδL, hTL1, hLL6, hSL1, hKL, hlarge⟩ :=
    exists_cutoff_gt_large_point_of_coefficient Q B acoef hacoefpos hacoeff
  intro ρ hρ
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  have hcompB := B.comparison_positive
  obtain ⟨farc, _, hcentral⟩ := exists_proxy_central_comparisons_explicit B
  set compc : ℝ := proxyCentralComparison B.comparison with hcompcdef
  have hcompc : 0 < compc := proxyCentralComparison_pos B.comparison_positive
  -- constants
  obtain ⟨E0, hE0eq⟩ : ∃ x : ℝ, x = 2 + |B.sideWeight| * (m : ℝ) := ⟨_, rfl⟩
  have hE0 : 0 < E0 := by rw [hE0eq]; positivity
  obtain ⟨D, hDeq⟩ : ∃ x : ℝ, x = max 0 (Real.log (compc * B.comparison / ρ)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDeq]; exact le_max_left _ _
  obtain ⟨D2, hD2eq⟩ : ∃ x : ℝ, x = D + |Real.log (2 * Real.exp 1 * compc / ρ)| := ⟨_, rfl⟩
  have hDD2 : D ≤ D2 := by rw [hD2eq]; linarith [abs_nonneg (Real.log (2 * Real.exp 1 * compc / ρ))]
  have hD20 : 0 ≤ D2 := hD0.trans hDD2
  obtain ⟨κ, hκeq⟩ : ∃ x : ℝ, x = Real.exp (-(Ns * D)) := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκeq]; exact Real.exp_pos _
  obtain ⟨κ2, hκ2eq⟩ : ∃ x : ℝ, x = Real.exp (-(Ns * D2)) := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁eq⟩ : ∃ x : ℝ, x = max 0 L₀ / Real.exp (-(A.commonBound * D2)) := ⟨_, rfl⟩
  have hL₁0 : 0 ≤ L₁ := by rw [hL₁eq]; exact div_nonneg (le_max_left _ _) (Real.exp_pos _).le
  have hL₀0 : 0 ≤ max 0 L₀ := le_max_left _ _
  have hL₁mul : L₁ * Real.exp (-(A.commonBound * D2)) = max 0 L₀ := by
    rw [hL₁eq]; exact div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hκ2pos : 0 < κ2 := by rw [hκ2eq]; exact Real.exp_pos _
  obtain ⟨Smax, hSmaxeq⟩ : ∃ x : ℝ, x = ∑ r, ∑ l, |F.coefficient r l| + 1 := ⟨_, rfl⟩
  have hSmax1 : 1 ≤ Smax := by
    rw [hSmaxeq]
    have : 0 ≤ ∑ r, ∑ l, |F.coefficient r l| :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
    linarith
  obtain ⟨Cp, hCpeq⟩ : ∃ x : ℝ, x = (R.taylorOrder + 2 : ℝ) * A.commonBound := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by rw [hCpeq]; positivity
  obtain ⟨α, hαeq⟩ : ∃ x : ℝ, x =
      acoef * κ2 / (24 * Real.exp 1 * Real.exp 5 * Smax) := ⟨_, rfl⟩
  have hαpos : 0 < α := by rw [hαeq]; positivity
  obtain ⟨β, hβeq⟩ : ∃ x : ℝ, x =
      acoef * A.commonBound / (24 * Real.exp 1 * Real.exp 5 * Smax) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβeq]; positivity
  obtain ⟨c, hceq⟩ : ∃ x : ℝ, x = min (κ / 4) (α / 2) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hceq]; exact lt_min (by positivity) (by positivity)
  have hcκ : c ≤ κ / 4 := by rw [hceq]; exact min_le_left _ _
  have hcα : c ≤ α / 2 := by rw [hceq]; exact min_le_right _ _
  -- thresholds
  obtain ⟨K', hK'1, hK'⟩ := exists_mul_polylog_le_exp_half_uniform Q.polylogPower
  obtain ⟨TJ, hTJeq⟩ : ∃ x : ℝ, x =
      4 * |Real.log (Kc * (1 + A.commonBound * K') / G.sourcePrecision)| + 1 := ⟨_, rfl⟩
  have hTJ1 : 1 ≤ TJ := by rw [hTJeq]; linarith [abs_nonneg (Real.log (Kc * (1 + A.commonBound * K') / G.sourcePrecision))]
  obtain ⟨Tg, hTgeq⟩ : ∃ x : ℝ, x = 2 * (β + Cp) / α + A.commonBound / κ2 + 1 := ⟨_, rfl⟩
  obtain ⟨K3, hK3eq⟩ : ∃ x : ℝ, x = |Real.log B.comparison| + |Real.log G.sourcePrecision| + 1 +
      (Q.bufferPower : ℝ) * |Real.log KL| := ⟨_, rfl⟩
  obtain ⟨Tls, hTls1, hTls⟩ := exists_large_regime_scalar acoef (4 * (A.commonBound + 1)) cS 1
    (Q.bufferPower : ℝ) K3 (Q.bufferPower + 5) 0 Q.polylogPower hacoefpos (by positivity) hcS
    zero_le_one
  obtain ⟨K5, hK5eq⟩ : ∃ x : ℝ, x = Real.log (1 + A.commonBound ^ 2) + Q.polylogPower + 1 := ⟨_, rfl⟩
  have hK51 : 1 ≤ K5 := by
    rw [hK5eq]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + A.commonBound ^ 2 by nlinarith)
    have : (0 : ℝ) ≤ Q.polylogPower := Nat.cast_nonneg _
    linarith
  obtain ⟨Tw, hTw1, hTw⟩ := exists_polylog_le_self
    (4 * K5 * A.commonBound * (1 + A.commonBound ^ 2)) (Q.polylogPower + 1) (by positivity)
  obtain ⟨Tgap, hTgapeq⟩ : ∃ x : ℝ, x = max Te TL := ⟨_, rfl⟩
  have hTgap1 : 1 ≤ Tgap := by rw [hTgapeq]; exact hTe1.trans (le_max_left _ _)
  set N : ℕ := Q.polylogPower + 2 with hN
  obtain ⟨Wz, hWzeq⟩ : ∃ x : ℝ, x =
      2 * ((N : ℝ) - 1) * A.commonBound ^ 2 * D * (1 + Real.log Tgap) ^ (N - 1) := ⟨_, rfl⟩
  have hWz0 : 0 ≤ Wz := by
    rw [hWzeq]
    have : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      linarith
    have := Real.log_nonneg hTgap1
    positivity
  -- floors
  obtain ⟨Ud, hUd⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually
      (gt_mem_nhds (show (0:ℝ) < min (min δ δL) (1 / 2) by positivity)))
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨Uf, hUfeq⟩ : ∃ x : ℝ, x = max (max Ud Ub)
      (Real.log (Lmin + Smin + LminL + SminL)) := ⟨_, rfl⟩
  obtain ⟨floor, hfloorBase, hfloor⟩ :=
    exists_coupled_threshold_real_floor (combineCoupledFarThreshold far farc) (Uf + 3)
  obtain ⟨level, hleveleq⟩ : ∃ x : ℝ, x =
      (D2 + A.commonBound * D2 + 1) + (Wz + D + 1) + (Tls + Tw + 6 + D) +
        |Real.log (2 * E0 * compc / ρ)| + Real.exp (2 * (1 + Real.log Tgap)) +
        TJ / κ + Tg + (L₁ + max 0 L₀) := ⟨_, rfl⟩
  have hTgpos : 0 ≤ Tg := by
    rw [hTgeq]
    have : 0 ≤ 2 * (β + Cp) / α := by positivity
    have : 0 ≤ A.commonBound / κ2 := by positivity
    linarith
  have hTJκ : 0 ≤ TJ / κ := by positivity
  have hexpg : 0 ≤ Real.exp (2 * (1 + Real.log Tgap)) := (Real.exp_pos _).le
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨1, rfl, one_pos, H, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  have hcfac : largeCutoffGtFactor Ns B.comparison ρ acoef (∑ r, ∑ l, |F.coefficient r l| + 1) = c := by
    rw [hceq, hαeq, hκ2eq, hκeq, hD2eq, hDeq, hSmaxeq]; rfl
  rw [hcfac]
  intro i hp a hacentral hready _ sourceSign q z hz hmz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech child hpositive hchildbefore hchildp
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  have hPg := Q.polylog_bound i
  -- the target
  obtain ⟨asign, hasign⟩ := hacentral.1
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset asign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : Uf + 3 < a.re := hfloor i a.re hastart.le hrFloor
  have hxa := (hcentral i a hacentral hrBase.2).1
  have hfpa : level ≤ (A.test i).path.referenceLog p a.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hgapa : ∀ (j l : Fin m), j < l →
      level ≤ (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog l a.re := by
    intro j l hjl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j l hjl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  have hlevel1 : 1 ≤ level := by
    rw [hleveleq]
    have := abs_nonneg (Real.log (2 * E0 * compc / ρ))
    have := mul_nonneg hC0.le hD20
    linarith
  have hposa : ∀ (j : Fin m) (hj : j.val + 1 < m),
      0 < (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ a.re :=
    fun j hj => lt_of_lt_of_le (by linarith) (hgapa j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega))
  -- the source and the drop of the outer logarithm
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤ D := by
    have h0 : ρ * ((A.test i).path.scale p a.re / compc) ≤
        B.comparison * (A.test i).path.scale p z.re := by
      have := mul_le_mul_of_nonneg_left hxa hρ.le
      linarith
    have h1 : ρ * (A.test i).path.scale p a.re ≤
        compc * (B.comparison * (A.test i).path.scale p z.re) := by
      have := mul_le_mul_of_nonneg_left h0 hcompc.le
      calc ρ * (A.test i).path.scale p a.re =
          compc * (ρ * ((A.test i).path.scale p a.re / compc)) := by field_simp
        _ ≤ _ := this
    have h2 : Real.exp ((A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re) ≤
        compc * B.comparison / ρ := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) hρ]
      simp only [FreePath.scale] at h1
      linarith
    rw [hDeq]
    exact ((Real.le_log_iff_exp_le (by positivity)).mpr h2).trans (le_max_right _ _)
  set t0 := (A.test i).path.referenceLog p a.re with ht0def
  set t := (A.test i).path.referenceLog p z.re with htdef
  have htlev : level - D ≤ t := by linarith
  have hC0D2 : 0 ≤ A.commonBound * D2 := mul_nonneg hC0.le hD20
  have hC0D : A.commonBound * D ≤ A.commonBound * D2 := mul_le_mul_of_nonneg_left hDD2 hC0.le
  have hwindowfp : (A.test i).geometry.constant * D + 1 ≤ t := by
    have h3 : (A.test i).geometry.constant * D ≤ A.commonBound * D :=
      mul_le_mul_of_nonneg_right hgconst hD0
    rw [hleveleq] at htlev
    have := abs_nonneg (Real.log (2 * E0 * compc / ρ))
    linarith
  -- the target past the level of the speed number
  have hlevL : L₁ + max 0 L₀ + D2 ≤ level := by
    rw [hleveleq]
    have := abs_nonneg (Real.log (2 * E0 * compc / ρ))
    have := mul_nonneg hC0.le hD20
    linarith
  have hqlt : (⟨p.val - 1, by omega⟩ : Fin m) < p := by change p.val - 1 < p.val; omega
  have hgaL : L₁ ≤ (A.test i).path.referenceLog ⟨p.val - 1, by omega⟩ a.re -
      (A.test i).path.referenceLog p a.re := by
    have := hgapa ⟨p.val - 1, by omega⟩ p hqlt
    linarith
  have hLf2 : L₀ + D2 ≤ (A.test i).path.referenceLog p a.re := by linarith [le_max_right 0 L₀]
  have hLf : L₀ + D ≤ (A.test i).path.referenceLog p a.re := by linarith
  have hLg2 : L₀ ≤ precedingGap (A.test i).path p hp a.re * Real.exp (-(A.commonBound * D2)) := by
    have h2 := mul_le_mul_of_nonneg_right hgaL (Real.exp_pos (-(A.commonBound * D2))).le
    have h3 : precedingGap (A.test i).path p hp a.re = (A.test i).path.referenceLog ⟨p.val - 1, by omega⟩ a.re -
        (A.test i).path.referenceLog p a.re := rfl
    rw [h3]
    linarith [le_max_right 0 L₀]
  have hLg : L₀ ≤ ((A.test i).path.referenceLog ⟨p.val - 1, by omega⟩ a.re -
      (A.test i).path.referenceLog p a.re) * Real.exp (-((A.test i).geometry.constant * D)) := by
    have hC' : Real.exp (-(A.commonBound * D2)) ≤ Real.exp (-((A.test i).geometry.constant * D)) := by
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_right hgconst hD0
      linarith
    have h2 : L₁ * Real.exp (-(A.commonBound * D2)) ≤ ((A.test i).path.referenceLog ⟨p.val - 1, by omega⟩ a.re -
        (A.test i).path.referenceLog p a.re) * Real.exp (-((A.test i).geometry.constant * D)) :=
      mul_le_mul hgaL hC' (Real.exp_pos _).le (by linarith)
    linarith [le_max_right 0 L₀]
  obtain ⟨hzwin, hposz, hgz⟩ := source_window_of_levels (A.test i).geometry Ns L₀ hNs hp hD0 hacommon
    hzcommon hposa hdrop hwindowfp (hspeed i) hLf hLg
  -- point controls at the source
  have hzU : Uf + 2 < z.re := by linarith
  have hUdz : Ud ≤ z.re - 1 := by
    have : Ud ≤ Uf := by rw [hUfeq]; exact (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have herrNear' : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ min (min δ δL) (1 / 2) := fun v hv hcv =>
    (A.geometry_error_bound i v ((A.test i).cut_lt_of_commonStart_lt hcv).le).trans (hUd v (hUdz.trans hv.1)).le
  have herrNear : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ min δ (1 / 2) := fun v hv hcv =>
    (herrNear' v hv hcv).trans (min_le_min_right _ (min_le_left _ _))
  have herrzL : (A.test i).geometry.error.value z.re ≤ min δL (1 / 2) :=
    (herrNear' z.re ⟨by linarith, by linarith⟩ hzcommon).trans (min_le_min_right _ (min_le_right _ _))
  have herrBz : B.error.value z.re ≤ 1 := by
    have : Ub ≤ Uf := by rw [hUfeq]; exact (le_max_right _ _).trans (le_max_left _ _)
    exact (hUb z.re (by linarith)).le
  have hzpath : (A.test i).path.start < z.re := (A.test i).geometry.path_start.trans_lt hzcommon
  have hexpz : Lmin + Smin + LminL + SminL ≤ Real.exp z.re := by
    have hLS : 0 < Lmin + Smin + LminL + SminL := by linarith
    have h1 : Real.log (Lmin + Smin + LminL + SminL) ≤ z.re := by
      have : Real.log (Lmin + Smin + LminL + SminL) ≤ Uf := by rw [hUfeq]; exact le_max_right _ _
      linarith
    calc Lmin + Smin + LminL + SminL = Real.exp (Real.log (Lmin + Smin + LminL + SminL)) :=
          (Real.exp_log hLS).symm
      _ ≤ Real.exp z.re := Real.exp_le_exp.mpr h1
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by linarith [hposz j hj])
  have hlogz0 : ∀ l, Real.exp z.re ≤ (A.test i).path.referenceLog l z.re := by
    intro l
    have hsm : l ≤ (A.test i).path.smallestNode := by
      have := (A.test i).path.smallest_last
      change l.val ≤ (A.test i).path.smallestNode.val; omega
    have h1 := horderz hsm
    have h2 := (A.test i).path.smallest_log z.re hzpath
    simp only at h1
    linarith
  have hlogz : ∀ l, Lmin ≤ (A.test i).path.referenceLog l z.re := fun l => by
    linarith [hlogz0 l]
  have hlogzL : ∀ l, LminL ≤ (A.test i).path.referenceLog l z.re := fun l => by
    linarith [hlogz0 l]
  have hspeedz : ∀ l, Smin ≤ (A.test i).path.rate l z.re := fun l => by
    have := path_rate_ge_exp_of_common_start (A.test i).geometry l hzcommon
    linarith
  have hspeedzL : ∀ l, SminL ≤ (A.test i).path.rate l z.re := fun l => by
    have := path_rate_ge_exp_of_common_start (A.test i).geometry l hzcommon
    linarith
  have hz0 : 0 < z.re := by
    have h0 : 0 < Real.log (Lmin + Smin + LminL + SminL) := Real.log_pos (by linarith)
    have : Real.log (Lmin + Smin + LminL + SminL) ≤ Uf := by rw [hUfeq]; exact le_max_right _ _
    linarith
  have hstartMargin : (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re := by
    have h2 : Real.exp (-z.re) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  -- the gaps at the source stay above the engine levels
  have hgapz : ∀ c l : Fin m, c < l →
      Tgap ≤ (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re := by
    intro c' l hcl
    apply source_gap_ge_of_drop (A.test i).geometry hcl (N := N) (hPg.trans (by omega)) (by omega)
      hTgap1 hgconst hD0 hacommon hzcommon hdrop
    · rw [← hWzeq]
      rw [hleveleq] at htlev
      have := abs_nonneg (Real.log (2 * E0 * compc / ρ))
      linarith
    · have := hgapa c' l hcl
      rw [hleveleq] at this
      have := abs_nonneg (Real.log (2 * E0 * compc / ρ))
      have := mul_nonneg hC0.le hD20
      linarith
  have hgapzTe : ∀ c l : Fin m, c < l →
      Te ≤ (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re :=
    fun c' l hcl => (by rw [hTgapeq]; exact le_max_left _ _ : Te ≤ Tgap).trans (hgapz c' l hcl)
  have hgapzTL : ∀ c l : Fin m, c < l →
      TL ≤ (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re :=
    fun c' l hcl => (by rw [hTgapeq]; exact le_max_right _ _ : TL ≤ Tgap).trans (hgapz c' l hcl)
  -- the target gap and the source gap
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  have hg0level : level ≤ g0 := hgapa qq p hqqp
  have hg0Tg : Tg ≤ g0 := by
    rw [hleveleq] at hg0level
    have := abs_nonneg (Real.log (2 * E0 * compc / ρ))
    have := mul_nonneg hC0.le hD20
    linarith
  have hg0TJ : TJ / κ ≤ g0 := by
    rw [hleveleq] at hg0level
    have := abs_nonneg (Real.log (2 * E0 * compc / ρ))
    have := mul_nonneg hC0.le hD20
    linarith
  have hg00 : 0 ≤ g0 := by linarith
  have hgzκ : κ * g0 ≤ (A.test i).path.referenceLog qq z.re - t := by
    have h2 : g0 * Real.exp (-(Ns * D)) ≤ (A.test i).path.referenceLog qq z.re - t := hgz
    rw [← hκeq] at h2
    linarith
  -- the barrier at the source is large
  have hxbig : 2 * (2 + |B.sideWeight| * (m : ℝ)) ≤ B.x i z := by
    rw [← hE0eq]
    have ht0 : Real.log (2 * E0 * compc / ρ) ≤ t0 := by
      rw [hleveleq] at hfpa
      have := le_abs_self (Real.log (2 * E0 * compc / ρ))
      have := mul_nonneg hC0.le hD20
      linarith
    have hexp : 2 * E0 * compc / ρ ≤ Real.exp t0 := by
      calc 2 * E0 * compc / ρ = Real.exp (Real.log (2 * E0 * compc / ρ)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp t0 := Real.exp_le_exp.mpr ht0
    have hxa' : Real.exp t0 / compc ≤ B.x i a := hxa
    have h1 : 2 * E0 ≤ ρ * (Real.exp t0 / compc) := by
      rw [div_le_iff₀ hρ] at hexp
      rw [mul_div_assoc', le_div_iff₀ hcompc]
      linarith
    have := mul_le_mul_of_nonneg_left hxa' hρ.le
    linarith
  -- the engine
  set Φ := Real.exp (c * g0) with hΦdef
  have hΦ0 : 0 ≤ Φ := (Real.exp_pos _).le
  refine hengine i sourceSign q rule r hrj hr hbefore cosineNode hlater hmech child hpositive
    hchildbefore hchildp z hz hnz hstartMargin herrNear herrBz hlogz hspeedz hgapzTe Φ hΦ0 hxbig ?_ ?_
  · -- every earlier index pays a diverging gap
    intro t' htp
    have htq : t' ≤ qq := by change t'.val ≤ p.val - 1; have : t'.val < p.val := htp; omega
    set J := (A.test i).path.referenceLog t' z.re - t with hJ
    have hJκ : κ * g0 ≤ J := by have := horderz htq; simp only at this; linarith
    have hJTJ : TJ ≤ J := by
      have := mul_le_mul_of_nonneg_left hg0TJ hκpos.le
      rw [mul_div_cancel₀ _ hκpos.ne'] at this
      linarith
    have hJ1 : 1 ≤ J := hTJ1.trans hJTJ
    have hroomt : ((A.test i).geometry.room sourceSign t').start < z.re := by
      rw [(A.test i).geometry.common_start]; exact hzcommon
    have hspeedJ := ((A.test i).geometry.real_gap_bounds sourceSign t' t' p z.re hroomt htp).2
    have hlogJ := Real.log_nonneg hJ1
    have hpolyJ : (1 + Real.log J) ^ (A.test i).geometry.polylogPower ≤
        (1 + Real.log J) ^ Q.polylogPower := pow_le_pow_right₀ (by linarith) hPg
    have hKJ := hK' Q.polylogPower le_rfl J (by linarith)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log J)] at hKJ
    have hJ' : (A.test i).path.rate t' z.re - (A.test i).path.rate p z.re ≤
        A.commonBound * (K' * Real.exp (J / 2)) := by
      calc (A.test i).path.rate t' z.re - (A.test i).path.rate p z.re ≤
          (A.test i).geometry.constant * J * (1 + Real.log J) ^ (A.test i).geometry.polylogPower :=
            hspeedJ
        _ ≤ A.commonBound * (J * (1 + Real.log J) ^ Q.polylogPower) := by
            rw [mul_assoc]
            exact mul_le_mul hgconst (mul_le_mul_of_nonneg_left hpolyJ (by linarith))
              (by positivity) hC0.le
        _ ≤ A.commonBound * (K' * Real.exp (J / 2)) := mul_le_mul_of_nonneg_left hKJ hC0.le
    have hexpJ2 : 1 ≤ Real.exp (J / 2) := Real.one_le_exp (by linarith)
    have hsum : 1 + ((A.test i).path.rate t' z.re - (A.test i).path.rate p z.re) ≤
        (1 + A.commonBound * K') * Real.exp (J / 2) := by nlinarith
    have hΦJ : Φ ≤ Real.exp (J / 4) := by
      rw [hΦdef]; apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hcκ hg00
      linarith
    have hlogc : Real.log (Kc * (1 + A.commonBound * K') / G.sourcePrecision) ≤ J / 4 := by
      have := le_abs_self (Real.log (Kc * (1 + A.commonBound * K') / G.sourcePrecision))
      rw [hTJeq] at hJTJ
      linarith
    have hKcJ : Kc * (1 + A.commonBound * K') ≤ G.sourcePrecision * Real.exp (J / 4) := by
      have h := Real.exp_le_exp.mpr hlogc
      rw [Real.exp_log (by positivity), div_le_iff₀ hσ] at h
      linarith
    calc Φ * Kc * (1 + ((A.test i).path.rate t' z.re - (A.test i).path.rate p z.re)) ≤
        Real.exp (J / 4) * Kc * ((1 + A.commonBound * K') * Real.exp (J / 2)) := by
          have hord := (A.test i).geometry.real_rate_order sourceSign t' t' p z.re hroomt htp
          apply mul_le_mul (mul_le_mul_of_nonneg_right hΦJ hKc.le) hsum (by linarith)
            (by positivity)
      _ = Kc * (1 + A.commonBound * K') * (Real.exp (J / 4) * Real.exp (J / 2)) := by ring
      _ ≤ G.sourcePrecision * Real.exp (J / 4) * (Real.exp (J / 4) * Real.exp (J / 2)) :=
          mul_le_mul_of_nonneg_right hKcJ (by positivity)
      _ = G.sourcePrecision * Real.exp J := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
  · -- a large leading child pays the target gap through its cosine
    intro hregime
    right
    obtain ⟨hbar, hcosp, hcost⟩ := hlarge i sourceSign q rule r hrj hr hbefore cosineNode hlater
      hmech child hpositive hchildbefore hchildp z hz hnz herrzL herrBz hlogzL hspeedzL hgapzTL
    have hrq : r ≤ previousLevel p hp := by
      have h1 : r.val < ((G.packet i sourceSign).sourceBand q).val := hrj
      have h2 : ((G.packet i sourceSign).sourceBand q).val ≤ p.val :=
        (G.packet i sourceSign).sourceBand_le q
      change r.val ≤ p.val - 1; omega
    have hSrS : ∑ l, |F.coefficient r l| ≤ Smax := by
      rw [hSmaxeq]
      have := Finset.single_le_sum (f := fun r' => ∑ l, |F.coefficient r' l|)
        (fun r' _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ r)
      linarith
    have hJ1 : 1 ≤ t - (A.test i).path.referenceLog child z.re := by
      have := hgapz p child hchildp
      linarith
    have hfσ0 : 0 ≤ (A.test i).path.referenceLog child z.re := by linarith [hlogzL child]
    have hlevD : (A.test i).path.referenceLog p a.re - t ≤ D2 := by linarith
    have hlogD2 : |Real.log (2 * Real.exp 1 * compc / ρ)| ≤ D2 := by rw [hD2eq]; linarith
    have ht0 : A.commonBound * D2 + D2 + 1 ≤ t0 := by
      rw [hleveleq] at hfpa
      have := abs_nonneg (Real.log (2 * E0 * compc / ρ))
      linarith
    have htTw : Tw ≤ t := by
      rw [hleveleq] at htlev
      have := abs_nonneg (Real.log (2 * E0 * compc / ρ))
      linarith
    have htTls : Tls ≤ t := by
      rw [hleveleq] at htlev
      have := abs_nonneg (Real.log (2 * E0 * compc / ρ))
      linarith
    have hg0' : 2 * (β + Cp) / α + A.commonBound / κ2 ≤ g0 := by
      rw [hTgeq] at hg0Tg; linarith
    have hK3' : Real.log B.comparison - Real.log G.sourcePrecision + 1 +
        (Q.bufferPower : ℝ) * Real.log KL ≤ K3 := by
      rw [hK3eq]
      have := le_abs_self (Real.log B.comparison)
      have := neg_abs_le (Real.log G.sourcePrecision)
      have := mul_le_mul_of_nonneg_left (le_abs_self (Real.log KL))
        (Nat.cast_nonneg Q.bufferPower : (0 : ℝ) ≤ Q.bufferPower)
      linarith
    exact large_regime_cutoff_cost_of_levels Q B hp hr hrq ((G.packet i sourceSign).sourceBand_le q) hchildp
      hpositive hchildbefore hρ hcompc hD20 Ns L₀ hNs (hspeed i) hLf2 hLg2 hκ2eq hSrS hSmax1 hCpeq hαeq hβeq hαpos hcα hacoefpos
      hK5eq hTw hTls hK3' hacommon hposa hzcommon hmz hxa hx hxz hxbig hbar hcosp hcost hJ1 hfσ0
      hlevD hlogD2 ht0 htTw htTls hg0' hg0 hregime

#print axioms leading_scale_mul_ge_gap_of_levels
#print axioms large_regime_cutoff_cost_of_levels
#print axioms exists_large_slope_ratio_cutoff_gt_of_window_of_speed

end Hilbert16.CleanRoom
