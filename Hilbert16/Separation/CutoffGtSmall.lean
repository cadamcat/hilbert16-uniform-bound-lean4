import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffGtCosines
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
import Hilbert16.Separation.PointTaylor
/-!
Cutoff sources whose leading child lies beyond the outer index, in the regime
where the dependent real logarithm is its reference up to a bounded error.
Dividing the cost by the barrier leaves the exponential of a gap to an
earlier index over one plus its rate gap: the earlier index is the preceding
one, or an inner secondary cosine node.
Source: §3, lines 640–668.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The constant in the gap condition for cutoff sources in the small
regime, given the owning cosine margin `c₀`. -/
noncomputable def cutoffGtSmallConstant (c₀ : ℝ) : ℝ :=
  2 * Real.exp 2 * (1 + 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2)))

theorem cutoffGtSmallConstant_pos {c₀ : ℝ} (hc₀ : 0 < c₀) : 0 < cutoffGtSmallConstant c₀ := by
  unfold cutoffGtSmallConstant
  have : 0 < min (c₀ / 8) (1 / 2) := lt_min (by positivity) (by norm_num)
  positivity

/-- Core comparison for a cutoff source in the small regime. Any factor
satisfying the gap condition at every earlier index multiplies the barrier
below the cost, once the barrier exceeds its bounded proxy errors.
Source: 03-separation.tex:640–668. -/
theorem cutoff_gt_small_core (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {rule : C.Cutoff} {r : Fin m}
    {hrj : r < (G.packet i sign).sourceBand q} {hr : r ∉ Set.range F.freeNode}
    {hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0}
    {cosineNode : Option (Fin m)}
    {hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l}
    (hmech : ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater)
    {z : ℂ} (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hnz : ((G.packet i sign).source q).value z ≠ 0)
    (herr : (A.test i).geometry.error.value z.re ≤ 1 / 2)
    (herrB : B.error.value z.re ≤ 1) (hfp : 6 ≤ (A.test i).path.referenceLog p z.re)
    (horder : Antitone (fun t => (A.test i).path.referenceLog t z.re))
    (hrate1 : ∀ l, 1 ≤ (A.test i).path.rate l z.re)
    (hΔ : ∀ (j' : Fin m) (hj' : j' < p),
      z ∈ ((A.test i).geometry.room sign j').collar →
      ‖((A.test i).geometry.determination sign
          ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj') p.isLt⟩).scale p z -
        ((A.test i).geometry.determination sign j').scale p z‖ ≤ 1)
    (hreal : (A.test i).path.referenceLog r z.re - 1 ≤
      (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hown : ∀ l, cosineNode = some l → l < p →
      c₀ / (A.test i).path.rate ((G.packet i sign).sourceBand q) z.re ≤
        Real.cos ((((A.test i).geometry.determination sign
          ((G.packet i sign).sourceBand q)).logarithm ((G.packet i sign).sourceBand q) z).im))
    (hxbig : 2 * (2 + |B.sideWeight| * (m : ℝ)) ≤ B.x i z)
    {Φ : ℝ} (hΦ0 : 0 ≤ Φ)
    (hΦ : ∀ t : Fin m, t < p → Φ * cutoffGtSmallConstant c₀ *
      (1 + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
        G.sourcePrecision * Real.exp ((A.test i).path.referenceLog t z.re -
          (A.test i).path.referenceLog p z.re)) :
    Φ * B.x i z ≤ ((G.packet i sign).source q).cost z := by
  set j := (G.packet i sign).sourceBand q with hjdef
  have hjp : j ≤ p := (G.packet i sign).sourceBand_le q
  have hj0 : 0 < j.val := by have : r.val < j.val := hrj; omega
  have hrp : r < p := lt_of_lt_of_le hrj hjp
  have hp0 : 0 < p.val := by have : r.val < p.val := hrp; omega
  have hzo := (B.narrowing i).coupled_subset sign hz
  have hband := (G.packet i sign).source_in_band q hnz
  have hheight := (signedHeight_positive_of_nonroot (A.test i).geometry hj0 hband).le
  have hstop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re + ((A.test i).geometry.room sign j).collarWidth z.re :=
    fun h => Q.source_owned i sign q z h hzo hnz
  have hσ := G.sourcePrecision_positive
  have herr1 : (A.test i).geometry.error.value z.re ≤ 1 := herr.trans (by norm_num)
  have herrlt : (A.test i).geometry.error.value z.re < 1 := lt_of_le_of_lt herr (by norm_num)
  have hE0pos : 0 < 2 + |B.sideWeight| * (m : ℝ) := by positivity
  have hxη := proxy_barrier_le_outer_cos B hjp hz hband hstop herr1 herrB hfp hΔ
  have hx2 : B.x i z ≤ 2 * Real.exp ((A.test i).path.referenceLog p z.re + 1) *
      Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im) := by linarith
  have hηnn : 0 ≤ Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im) := by
    have hx0 : 0 < B.x i z := lt_of_lt_of_le (by positivity) hxbig
    have h1 := lt_of_lt_of_le hx0 hx2
    have h2 : 0 < 2 * Real.exp ((A.test i).path.referenceLog p z.re + 1) := by positivity
    exact (pos_of_mul_pos_right h1 h2.le).le
  have hK := cutoffGtSmallConstant_pos hc₀
  have hc₁pos : 0 < min (c₀ / 8) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hKdef : cutoffGtSmallConstant c₀ =
      2 * Real.exp 2 * (1 + 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2))) := rfl
  have hC₁ : 0 ≤ 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2)) := by positivity
  -- the cost and its baseline
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    ((B.far).packet_ready i z.re (B.ready i z ⟨sign, hz⟩)) hnz
  rw [hmech] at hcost
  have hcostLower := G.source_cost i sign q
  have hbaseExp : Real.exp ((A.test i).path.referenceLog r z.re - 1) ≤ Real.exp
      ((((A.test i).geometry.determination sign j).logarithm r z).re) := Real.exp_le_exp.mpr hreal
  have hJ'0 (t : Fin m) (ht : t < p) :
      0 ≤ (A.test i).path.rate t z.re - (A.test i).path.rate p z.re := by
    have := (A.test i).geometry.real_rate_order sign j t p z.re hband.1 ht
    linarith
  -- the gap condition at an index `t` with `r ≤ t` pays any factor up to `1 + C₁ J'_t`
  have hstep : ∀ t : Fin m, t < p → r ≤ t → ∀ X : ℝ, 0 ≤ X →
      X ≤ 1 + 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2)) *
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) →
      Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) * X ≤
        G.sourcePrecision * Real.exp ((A.test i).path.referenceLog r z.re - 1) := by
    intro t ht hrt X hX0 hX
    have hΦt := hΦ t ht
    have hJ := hJ'0 t ht
    have hfac : X ≤ (1 + 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2))) *
        (1 + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) := by nlinarith
    have hexp : Real.exp ((A.test i).path.referenceLog p z.re + 1) =
        Real.exp 2 * Real.exp ((A.test i).path.referenceLog p z.re - 1) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) * X ≤
        Φ * cutoffGtSmallConstant c₀ *
          (1 + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) *
          Real.exp ((A.test i).path.referenceLog p z.re - 1) := by
      rw [hexp, hKdef]
      have hE := Real.exp_pos ((A.test i).path.referenceLog p z.re - 1)
      have hE2 := Real.exp_pos 2
      have := mul_le_mul_of_nonneg_left hfac
        (show 0 ≤ Φ * (2 * Real.exp 2) * Real.exp ((A.test i).path.referenceLog p z.re - 1) by
          positivity)
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right hΦt
      (Real.exp_pos ((A.test i).path.referenceLog p z.re - 1)).le
    have h3 : G.sourcePrecision * Real.exp ((A.test i).path.referenceLog t z.re -
        (A.test i).path.referenceLog p z.re) * Real.exp ((A.test i).path.referenceLog p z.re - 1) =
        G.sourcePrecision * Real.exp ((A.test i).path.referenceLog t z.re - 1) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    have h4 : G.sourcePrecision * Real.exp ((A.test i).path.referenceLog t z.re - 1) ≤
        G.sourcePrecision * Real.exp ((A.test i).path.referenceLog r z.re - 1) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [horder hrt])) hσ.le
    linarith
  -- the preceding index as fallback
  set qq := previousLevel p hp0 with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  have hrqq : r ≤ qq := by change r.val ≤ p.val - 1; have : r.val < p.val := hrp; omega
  have hone : Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) ≤
      G.sourcePrecision * Real.exp ((A.test i).path.referenceLog r z.re - 1) := by
    have := hstep qq hqqp hrqq 1 zero_le_one (by
      have := hJ'0 qq hqqp
      have : 0 ≤ 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2)) *
          ((A.test i).path.rate qq z.re - (A.test i).path.rate p z.re) := by positivity
      linarith)
    simpa only [mul_one] using this
  have hσbase : G.sourcePrecision * Real.exp ((A.test i).path.referenceLog r z.re - 1) ≤
      ((G.packet i sign).source q).costLower *
        Real.exp ((((A.test i).geometry.determination sign j).logarithm r z).re) :=
    mul_le_mul hcostLower hbaseExp (Real.exp_pos _).le (by linarith)
  cases hnode : cosineNode with
  | none =>
    subst hnode
    change ((G.packet i sign).source q).costLower *
      Real.exp ((((A.test i).geometry.determination sign j).logarithm r z).re) ≤ _ at hcost
    have hη1 := Real.cos_le_one ((((A.test i).geometry.determination sign j).logarithm p z).im)
    have hstep1 : Φ * B.x i z ≤ Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hx2 hΦ0
      have h2 : Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1) *
          Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im)) ≤
          Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hη1
      linarith
    linarith
  | some l =>
    subst hnode
    have hjl := hlater l rfl
    change ((G.packet i sign).source q).costLower *
      (Real.exp ((((A.test i).geometry.determination sign j).logarithm r z).re) *
        Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im)) ≤ _ at hcost
    rcases le_or_gt p l with hpl | hlp
    · -- a later secondary node: its cosine is at least the outer one
      have hκη := cos_later_ge_cos_earlier (A.test i).geometry hband hjp hpl hheight herrlt
      have hκnn := hηnn.trans hκη
      calc Φ * B.x i z ≤ Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im)) :=
            mul_le_mul_of_nonneg_left hx2 hΦ0
        _ = Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im) := by ring
        _ ≤ G.sourcePrecision * Real.exp ((A.test i).path.referenceLog r z.re - 1) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
            mul_le_mul hone hκη hηnn (by positivity)
        _ ≤ ((G.packet i sign).source q).costLower *
            Real.exp ((((A.test i).geometry.determination sign j).logarithm r z).re) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
            mul_le_mul_of_nonneg_right hσbase hκnn
        _ ≤ _ := by rw [mul_assoc]; exact hcost
    · -- an inner secondary node: compare with the outer cosine through the rate gap
      have hlmargin : min (c₀ / 8) (1 / 2) / (A.test i).path.rate l z.re ≤
          Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
        retained_cosine_ge_reciprocal_rate_of_owning_bound (A.test i).geometry hband hjl
          hheight herr hc₀ (hrate1 l) (hown l rfl hlp)
      have hηκ := cos_later_le_cos_earlier_mul (A.test i).geometry hband hjl hlp hheight herr
        hc₁pos hlmargin
      have hκnn : 0 ≤ Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
        (div_nonneg hc₁pos.le (zero_le_one.trans (hrate1 l))).trans hlmargin
      have hrl : r ≤ l := hrj.le.trans hjl
      have hJl := hJ'0 l hlp
      have hX0 : 0 ≤ 1 + 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2)) *
          ((A.test i).path.rate l z.re - (A.test i).path.rate p z.re) := by positivity
      have hmain := hstep l hlp hrl _ hX0 le_rfl
      calc Φ * B.x i z ≤ Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im)) :=
            mul_le_mul_of_nonneg_left hx2 hΦ0
        _ ≤ Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1) *
            (Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) *
              (1 + 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2)) *
                ((A.test i).path.rate l z.re - (A.test i).path.rate p z.re)))) := by
            apply mul_le_mul_of_nonneg_left _ hΦ0
            exact mul_le_mul_of_nonneg_left hηκ (by positivity)
        _ = Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) *
            (1 + 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2)) *
              ((A.test i).path.rate l z.re - (A.test i).path.rate p z.re)) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) := by ring
        _ ≤ G.sourcePrecision * Real.exp ((A.test i).path.referenceLog r z.re - 1) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
            mul_le_mul_of_nonneg_right hmain hκnn
        _ ≤ ((G.packet i sign).source q).costLower *
            Real.exp ((((A.test i).geometry.determination sign j).logarithm r z).re) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
            mul_le_mul_of_nonneg_right hσbase hκnn
        _ ≤ _ := by rw [mul_assoc]; exact hcost

end Hilbert16.Separation

#print axioms Hilbert16.Separation.cutoff_gt_small_core
