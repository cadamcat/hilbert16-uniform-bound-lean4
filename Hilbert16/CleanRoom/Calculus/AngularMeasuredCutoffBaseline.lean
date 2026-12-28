import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberCutoffGtEngine
import Hilbert16.Separation.CutoffGtCosines
import Hilbert16.Separation.CutoffGtSmall
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
/-! # The small-reference cutoff baseline

The gap and cosine comparisons pay the underlying cutoff baseline.
The precision and the leading cost multiplier can then be read from
the actual term. Source: 03-separation.tex:640–668.
-/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The cutoff baseline expands into its exponential and its optional cosine. -/
theorem cutoff_baseline_eq_option (T : PacketTest F n b R) (sign : Bool) {j : Fin m}
    (rule : C.Cutoff) (r : Fin m) (hrj : r < j) (hr : r ∉ Set.range F.freeNode)
    (hbefore : ∀ l, l < j → F.coefficient r l = 0) (node : Option (Fin m))
    (hlater : ∀ l, node = some l → j ≤ l) (z : ℂ) :
    (SourceMechanism.cutoff rule r hrj hr hbefore node hlater).baseline sign T z =
      node.elim (Real.exp ((T.geometry.determination sign j).logarithm r z).re)
        (fun l => Real.exp ((T.geometry.determination sign j).logarithm r z).re *
          Real.cos ((T.geometry.determination sign j).logarithm l z).im) := by
  cases node <;> rfl

/-- A rate gap pays the outer cosine and a logarithmic gap pays an
inner secondary cosine. Both allow the source multiplier to be any
positive number, even when the desired comparison rate is fixed. -/
theorem cutoff_gt_small_scaleBounds_of_spare (f speed : Fin m → ℝ)
    {r p : Fin m} (hrp : r < p) {c₀ Φ d σ : ℝ}
    (hc₀ : 0 < c₀) (Φ0 : 0 ≤ Φ)
    (rates : ∀ t < p, 0 ≤ speed t - speed p)
    (gaps : ∀ t < p, Φ * cutoffGtSmallConstant c₀ * (1 + (speed t - speed p)) ≤
      d * Real.exp (f t - f p))
    (outerSpare : d ≤ σ * (1 + (speed r - speed p)))
    (innerSpare : ∀ l, r < l → l < p → d ≤ σ * Real.exp (f r - f l)) :
    Φ * (2 * Real.exp (f p + 1)) ≤ σ * Real.exp (f r - 1) ∧
      ∀ l, r < l → l < p →
        Φ * (2 * Real.exp (f p + 1)) *
          (1 + 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2)) * (speed l - speed p)) ≤
            σ * Real.exp (f r - 1) := by
  let K := 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2))
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have Knew : cutoffGtSmallConstant c₀ = 2 * Real.exp 2 * (1 + K) := rfl
  have exponent : Real.exp (f p + 1) = Real.exp 2 * Real.exp (f p - 1) := by
    rw [← Real.exp_add]; congr 1 <;> ring
  have pay (t : Fin m) (ht : t < p) :
      Φ * (2 * Real.exp (f p + 1)) * ((1 + K) * (1 + (speed t - speed p))) ≤
        d * Real.exp (f t - 1) := by
    have product := mul_le_mul_of_nonneg_right (gaps t ht) (Real.exp_pos (f p - 1)).le
    rw [Knew, mul_assoc d, ← Real.exp_add] at product
    rw [show f t - f p + (f p - 1) = f t - 1 by ring] at product
    rw [exponent]
    convert product using 1 <;> ring
  constructor
  · have speed0 := rates r hrp
    have positive : 0 < 1 + (speed r - speed p) := by linarith
    have scaled : Φ * (2 * Real.exp (f p + 1)) * (1 + (speed r - speed p)) ≤
        d * Real.exp (f r - 1) :=
      calc
        _ ≤ (Φ * (2 * Real.exp (f p + 1)) * (1 + (speed r - speed p))) * (1 + K) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        _ ≤ _ := by convert pay r hrp using 1 <;> ring
    apply le_of_mul_le_mul_right _ positive
    calc
      _ ≤ d * Real.exp (f r - 1) := scaled
      _ ≤ (σ * (1 + (speed r - speed p))) * Real.exp (f r - 1) :=
        mul_le_mul_of_nonneg_right outerSpare (Real.exp_pos _).le
      _ = _ := by ring
  · intro l hrl hl
    have fit : 1 + K * (speed l - speed p) ≤ (1 + K) * (1 + (speed l - speed p)) := by
      nlinarith [rates l hl]
    change Φ * (2 * Real.exp (f p + 1)) * (1 + K * (speed l - speed p)) ≤ _
    calc
      _ ≤ d * Real.exp (f l - 1) :=
        (mul_le_mul_of_nonneg_left fit (by positivity : 0 ≤ Φ * (2 * Real.exp (f p + 1)))).trans (pay l hl)
      _ ≤ (σ * Real.exp (f r - f l)) * Real.exp (f l - 1) :=
        mul_le_mul_of_nonneg_right (innerSpare l hrl hl) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 1 <;> ring

set_option maxHeartbeats 6000000 in
/-- Separate the outer cosine and the earlier secondary cosine when
converting numerical rate and gap bounds to the cutoff baseline. -/
theorem cutoff_gt_small_baseline_of_scales (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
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
    {Φ σ : ℝ} (hΦ0 : 0 ≤ Φ) (hσ : 0 ≤ σ)
    (outer : Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) ≤
      σ * Real.exp ((A.test i).path.referenceLog r z.re - 1))
    (inner : ∀ l, cosineNode = some l → l < p →
      Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) *
        (1 + 3 * Real.pi / (2 * min (c₀ / 8) (1 / 2)) *
          ((A.test i).path.rate l z.re - (A.test i).path.rate p z.re)) ≤
        σ * Real.exp ((A.test i).path.referenceLog r z.re - 1)) :
    Φ * B.x i z ≤ σ *
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
  set j := (G.packet i sign).sourceBand q with hjdef
  have hjp : j ≤ p := (G.packet i sign).sourceBand_le q
  have hj0 : 0 < j.val := by have : r.val < j.val := hrj; omega
  have hzo := (B.narrowing i).coupled_subset sign hz
  have hband := (G.packet i sign).source_in_band q hnz
  have hheight := (signedHeight_positive_of_nonroot (A.test i).geometry hj0 hband).le
  have hstop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re + ((A.test i).geometry.room sign j).collarWidth z.re :=
    fun h => Q.source_owned i sign q z h hzo hnz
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
  have hc₁pos : 0 < min (c₀ / 8) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hbaseExp : Real.exp ((A.test i).path.referenceLog r z.re - 1) ≤ Real.exp
      ((((A.test i).geometry.determination sign j).logarithm r z).re) := Real.exp_le_exp.mpr hreal
  have hσbase : σ * Real.exp ((A.test i).path.referenceLog r z.re - 1) ≤
      σ *
        Real.exp ((((A.test i).geometry.determination sign j).logarithm r z).re) :=
    mul_le_mul_of_nonneg_left hbaseExp hσ
  rw [cutoff_baseline_eq_option]
  cases hnode : cosineNode with
  | none =>
    subst hnode
    change Φ * B.x i z ≤ σ *
      Real.exp ((((A.test i).geometry.determination sign j).logarithm r z).re)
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
    change Φ * B.x i z ≤ σ *
      (Real.exp ((((A.test i).geometry.determination sign j).logarithm r z).re) *
        Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im))
    rcases le_or_gt p l with hpl | hlp
    · -- a later secondary node: its cosine is at least the outer one
      have hκη := cos_later_ge_cos_earlier (A.test i).geometry hband hjp hpl hheight herrlt
      have hκnn := hηnn.trans hκη
      calc Φ * B.x i z ≤ Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im)) :=
            mul_le_mul_of_nonneg_left hx2 hΦ0
        _ = Φ * (2 * Real.exp ((A.test i).path.referenceLog p z.re + 1)) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im) := by ring
        _ ≤ σ * Real.exp ((A.test i).path.referenceLog r z.re - 1) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
            mul_le_mul outer hκη hηnn (by positivity)
        _ ≤ σ *
            Real.exp ((((A.test i).geometry.determination sign j).logarithm r z).re) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
            mul_le_mul_of_nonneg_right hσbase hκnn
        _ = _ := mul_assoc _ _ _
    · -- an inner secondary node: compare with the outer cosine through the rate gap
      have hlmargin : min (c₀ / 8) (1 / 2) / (A.test i).path.rate l z.re ≤
          Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
        retained_cosine_ge_reciprocal_rate_of_owning_bound (A.test i).geometry hband hjl
          hheight herr hc₀ (hrate1 l) (hown l rfl hlp)
      have hηκ := cos_later_le_cos_earlier_mul (A.test i).geometry hband hjl hlp hheight herr
        hc₁pos hlmargin
      have hκnn : 0 ≤ Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
        (div_nonneg hc₁pos.le (zero_le_one.trans (hrate1 l))).trans hlmargin
      have hmain := inner l rfl hlp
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
        _ ≤ σ * Real.exp ((A.test i).path.referenceLog r z.re - 1) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
            mul_le_mul_of_nonneg_right hmain hκnn
        _ ≤ σ *
            Real.exp ((((A.test i).geometry.determination sign j).logarithm r z).re) *
            Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
            mul_le_mul_of_nonneg_right hσbase hκnn
        _ = _ := mul_assoc _ _ _

set_option maxHeartbeats 6000000 in
/-- The gap comparison gives the geometric cutoff baseline. -/
theorem cutoff_gt_small_baseline (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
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
    {Φ σ : ℝ} (hΦ0 : 0 ≤ Φ) (hσ : 0 ≤ σ)
    (hΦ : ∀ t : Fin m, t < p → Φ * cutoffGtSmallConstant c₀ *
      (1 + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
        σ * Real.exp ((A.test i).path.referenceLog t z.re -
          (A.test i).path.referenceLog p z.re)) :
    Φ * B.x i z ≤ σ *
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
  let P := (A.test i).path
  have started := (G.packet i sign).source_in_band q hnz
  let j := (G.packet i sign).sourceBand q
  have hrp := hrj.trans_le ((G.packet i sign).sourceBand_le q)
  have nonneg (t : Fin m) (ht : t < p) : 0 ≤ P.rate t z.re - P.rate p z.re :=
    sub_nonneg.mpr ((A.test i).geometry.real_rate_order sign j t p z.re started.1 ht).le
  obtain ⟨outer, inner⟩ := cutoff_gt_small_scaleBounds_of_spare (fun t => P.referenceLog t z.re)
    (fun t => P.rate t z.re) hrp hc₀ hΦ0 nonneg hΦ
    (le_mul_of_one_le_right hσ (by linarith [nonneg r hrp])) (fun l hrl _ =>
      le_mul_of_one_le_right hσ (Real.one_le_exp (sub_nonneg.mpr (horder hrl.le))))
  exact cutoff_gt_small_baseline_of_scales Q B hmech hz hnz herr herrB hfp hrate1 hΔ hreal hc₀ hown hxbig hΦ0 hσ
    outer (fun l here hp => inner l (hrj.trans_le (hlater l here)) hp)

#print axioms cutoff_gt_small_scaleBounds_of_spare
#print axioms cutoff_gt_small_baseline_of_scales
#print axioms cutoff_gt_small_baseline

end Hilbert16.CleanRoom
