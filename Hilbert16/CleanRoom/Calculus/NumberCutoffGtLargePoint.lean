import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffGtCosines
import Hilbert16.Separation.CutoffGtLargePoint
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
import Hilbert16.Separation.LargeSlopeCosines
import Hilbert16.Separation.LargeSlopeLog
import Hilbert16.Separation.OuterLeadingCutoffs
import Hilbert16.Separation.OuterLeadingRatios
import Hilbert16.Separation.PointCutoffLog
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
import Hilbert16.Separation.SourceWindows
/-! # The large point of a cutoff beyond the outer index, for a given coefficient bound

The pointwise constants of cutoff sources whose leading child lies beyond the outer index, in the regime of a large
leading child (`exists_cutoff_gt_large_point`), with the common lower bound of the positive coefficients of the
signature given in advance (`exists_cutoff_gt_large_point_of_coefficient`): a number of the signature, chosen before
the family. Source: `03-separation.tex:676–688, 718–760`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Constants and the pointwise barrier and cost bounds for cutoff sources whose leading child lies beyond the outer
index, for a given common lower bound `acoef` of the positive coefficients of the signature. -/
theorem exists_cutoff_gt_large_point_of_coefficient (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child) :
    ∃ (δ T Lmin Smin K : ℝ), 0 < δ ∧ 1 ≤ T ∧ 6 ≤ Lmin ∧ 1 ≤ Smin ∧ 1 < K ∧
      ∀ (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) (rule : C.Cutoff) (r : Fin m)
        (hrj : r < (G.packet i sign).sourceBand q) (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ σ : Fin m, 0 < F.coefficient r σ → (∀ l, l < σ → F.coefficient r l = 0) → p < σ →
        ∀ z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
        ((G.packet i sign).source q).value z ≠ 0 →
        (A.test i).geometry.error.value z.re ≤ min δ (1 / 2) →
        B.error.value z.re ≤ 1 →
        (∀ l, Lmin ≤ (A.test i).path.referenceLog l z.re) →
        (∀ l, Smin ≤ (A.test i).path.rate l z.re) →
        (∀ c l : Fin m, c < l →
          T ≤ (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re) →
        B.x i z ≤ Real.exp ((A.test i).path.referenceLog p z.re + 1) *
            Real.cos ((((A.test i).geometry.determination sign
              ((G.packet i sign).sourceBand q)).logarithm p z).im) +
          (2 + |B.sideWeight| * (m : ℝ)) ∧
        0 ≤ Real.cos ((((A.test i).geometry.determination sign
              ((G.packet i sign).sourceBand q)).logarithm p z).im) ∧
        Real.exp (Real.log G.sourcePrecision +
            ((acoef * (A.test i).path.scale σ z.re /
                (2 * (A.commonBound + 1) *
                  (1 + (A.test i).path.referenceLog σ z.re) ^ (Q.bufferPower + 5)) -
                (R.taylorOrder + 2 : ℝ) * A.commonBound) +
              (acoef / 12 * Real.exp ((A.test i).path.referenceLog σ z.re - 1) *
                  min 1 (Real.cos ((((A.test i).geometry.determination sign
                    ((G.packet i sign).sourceBand q)).logarithm p z).im) +
                    ((A.test i).path.rate p z.re - (A.test i).path.rate σ z.re) /
                      (A.test i).path.rate p z.re) -
                (R.taylorOrder + 2 : ℝ) * A.commonBound)) / 2 - 1 -
            (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog σ z.re + Real.log K)) ≤
          ((G.packet i sign).source q).cost z := by
  have hC0 := A.commonBound_positive
  obtain ⟨δ, T₀, hδ, hT₀1, hcoeff, htail⟩ := exists_point_cutoff_log_constants Q
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  obtain ⟨Dadj, hDadj, hadj⟩ := exists_adjacent_later_scale_unit G
  obtain ⟨Tj, hTj1, hjoin⟩ := exists_joinCost_ge_affine (F := F) A.commonBound Q.polylogPower hC0
    G.bounds.joinPrecision_positive Dadj |Real.log G.bounds.constant|
  refine ⟨δ, T₀, max 6 Tj, A.commonBound + 1, K, hδ, hT₀1, le_max_left _ _,
    by linarith, hK, ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmech σ hσpos hσbefore hpσ z hz hnz
    herrz herrB hlog hspeed hgaps
  set j := (G.packet i sign).sourceBand q with hjdef
  have hjp : j ≤ p := (G.packet i sign).sourceBand_le q
  have hjσ : j < σ := lt_of_le_of_lt hjp hpσ
  have hzo := (B.narrowing i).coupled_subset sign hz
  have hband := (G.packet i sign).source_in_band q hnz
  have hzc : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  have herr2 : (A.test i).geometry.error.value z.re ≤ 1 / 2 := herrz.trans (min_le_right _ _)
  have herr1 : (A.test i).geometry.error.value z.re ≤ 1 := herr2.trans (by norm_num)
  have horderz : Antitone (fun t => (A.test i).path.referenceLog t z.re) :=
    antitone_referenceLog_of_adjacent (A.test i).path z.re (fun t ht => by
      have := hgaps t ⟨t.val + 1, ht⟩ (by change t.val < t.val + 1; omega)
      linarith)
  -- the height is at most one
  have him : |z.im| ≤ 1 := by
    have hw := (A.test i).geometry.angular_width sign j z hband
    have hΛpos : 0 < (A.test i).path.rate j z.re := by linarith [hspeed j]
    calc |z.im| ≤ (A.test i).geometry.constant / (A.test i).path.rate j z.re := hw
      _ ≤ 1 := by rw [div_le_one hΛpos]; linarith [hspeed j]
  -- the adjacent band scales at the outer index agree up to one unit
  have hΔ : ∀ (j' : Fin m) (hj' : j' < p),
      z ∈ ((A.test i).geometry.room sign j').collar →
      ‖((A.test i).geometry.determination sign
          ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj') p.isLt⟩).scale p z -
        ((A.test i).geometry.determination sign j').scale p z‖ ≤ 1 := by
    intro j' hj' hcol
    have hft : (A.test i).path.referenceLog p z.re ≤ (A.test i).path.referenceLog j' z.re :=
      horderz hj'.le
    have hjc := hjoin (A.test i).geometry hgconst (Q.polylog_bound i) j' z.re hzc
      ((le_max_right _ _).trans (hlog j'))
    exact hadj i sign j' hj' p le_rfl z hcol ((B.far).packet_ready i z.re (B.ready i z ⟨sign, hz⟩))
      horderz herr1 (by nlinarith [mul_le_mul_of_nonneg_left hft hDadj.le])
  have hstop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re + ((A.test i).geometry.room sign j).collarWidth z.re :=
    fun hjp' => Q.source_owned i sign q z hjp' hzo hnz
  have hfp6 : 6 ≤ (A.test i).path.referenceLog p z.re := (le_max_left _ _).trans (hlog p)
  have hbar := proxy_barrier_le_outer_cos B hjp hz hband hstop herr1 herrB hfp6 hΔ
  -- the outer cosine is nonnegative and the leading cosine exceeds it
  have hnonroot : 0 < j.val := by have := r.isLt; change r.val < j.val at hrj; omega
  have hvpos := (signedHeight_positive_of_nonroot (A.test i).geometry hnonroot hband).le
  have hv : atHeight sign z.re (signedHeight sign z) ∈ ((A.test i).geometry.room sign j).domain := by
    rwa [atHeight_signedHeight]
  have hcosrel := cos_later_ge_min_rate_gap (A.test i).geometry hv hjp hpσ hvpos herr2
  rw [cos_signedPhase, cos_signedPhase, atHeight_signedHeight] at hcosrel
  have hcosp : 0 ≤ Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im) := by
    have h := cos_signedPhase_pos (A.test i).geometry hv hjp
    rw [cos_signedPhase, atHeight_signedHeight] at h
    exact h.le
  refine ⟨hbar, hcosp, ?_⟩
  -- the two lower bounds of the cutoff logarithm
  have hside := (activeSource_below_own_side Q hzo hnz).le
  have hcrude := point_cutoff_log_lower Q hδ hcoeff htail hband hside him herrz
    (fun l hl => hgaps σ l hl) hr hrj hjσ.le hσpos hσbefore
  have hf := (A.test i).geometry.reference_positive sign j σ z.re hband.1
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + (A.test i).path.referenceLog σ z.re) ^
      (Q.bufferPower + 5) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have hcrude' : acoef * (A.test i).path.scale σ z.re /
        (2 * (A.commonBound + 1) * (1 + (A.test i).path.referenceLog σ z.re) ^ (Q.bufferPower + 5)) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
    refine le_trans (sub_le_sub_right ?_ _) hcrude
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hacoeff r σ hσpos)
      (Real.exp_pos _).le) hden.le
  have hrefined := point_cutoff_log_lower_cos Q hδ hcoeff htail hband hside him herrz
    (fun l hl => hgaps σ l hl) hr hrj hjσ hσpos hσbefore
  have hmin0 : 0 ≤ min 1 (Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im) +
      ((A.test i).path.rate p z.re - (A.test i).path.rate σ z.re) / (A.test i).path.rate p z.re) := by
    have hΛp : 0 < (A.test i).path.rate p z.re := by linarith [hspeed p]
    have hord := (A.test i).geometry.real_rate_order sign j p σ z.re hband.1 hpσ
    have hd : 0 ≤ ((A.test i).path.rate p z.re - (A.test i).path.rate σ z.re) /
        (A.test i).path.rate p z.re := div_nonneg (by linarith) hΛp.le
    exact le_min zero_le_one (by linarith)
  have hrefined' : acoef / 12 * Real.exp ((A.test i).path.referenceLog σ z.re - 1) *
        min 1 (Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im) +
          ((A.test i).path.rate p z.re - (A.test i).path.rate σ z.re) /
            (A.test i).path.rate p z.re) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
    refine le_trans (sub_le_sub_right ?_ _) hrefined
    have hexp := Real.exp_pos ((A.test i).path.referenceLog σ z.re - 1)
    have hcoef : acoef ≤ F.coefficient r σ := hacoeff r σ hσpos
    calc acoef / 12 * Real.exp ((A.test i).path.referenceLog σ z.re - 1) *
          min 1 (Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im) +
            ((A.test i).path.rate p z.re - (A.test i).path.rate σ z.re) /
              (A.test i).path.rate p z.re) =
        acoef / 2 * (Real.exp ((A.test i).path.referenceLog σ z.re - 1) *
          (min 1 (Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im) +
            ((A.test i).path.rate p z.re - (A.test i).path.rate σ z.re) /
              (A.test i).path.rate p z.re) / 6)) := by ring
      _ ≤ F.coefficient r σ / 2 * (Real.exp ((A.test i).path.referenceLog σ z.re - 1) *
          Real.cos ((((A.test i).geometry.determination sign j).logarithm σ z).im)) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hcosrel hexp.le)
          (mul_nonneg hexp.le (by positivity)) (by linarith)
  have hready := (B.far).packet_ready i z.re (B.ready i z ⟨sign, hz⟩)
  exact point_cutoff_cost_ge_of_log Q hK hsec hmech hσbefore hzo hready hnz herrz horderz
    (by linarith)

#print axioms exists_cutoff_gt_large_point_of_coefficient

end Hilbert16.CleanRoom
