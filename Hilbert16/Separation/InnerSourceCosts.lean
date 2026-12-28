import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BelowGoodRatio
import Hilbert16.Separation.BelowGoodTail
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.CutoffLog
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
/-!
# Source costs for the inner-proxy inputs

The join-cost, cutoff-logarithm, secondary-cosine and cutoff-cost estimates of
the coupled sources, and the source decomposition of a current background,
stated for the inner-proxy inputs of a coupling instead of its quantitative
control. Each `foo_inputs` is the estimate `foo` with the inputs `I` in place
of the control: the proofs read only fields that the inputs share with the
control, under the same names. A new coupling has these inputs before its own
inner proxies exist.
Source: 03-separation.tex:174–205, 379–411.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A common positive cost factor retains the half-exponential of every
actual join reference logarithm on one permitted threshold. -/
theorem exists_joinCost_reference_threshold_inputs (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) {c : ℝ} (hc : 0 < c) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp ((A.test i).path.referenceLog j u / 2) ≤ c * (A.test i).path.joinCost j u := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    A.commonBound c I.polylogPower A.commonBound_positive hc
  let far := enlargeCoupledFarThreshold I.far T
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i j u hready hstart
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
  have hfT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog j u at hfT
  have hroom := far.room_ready i u hstart hready true j
  have hrate := ((A.test i).geometry.real_rate_bounds true j j u hroom).2
  have hfpos : 0 < (A.test i).path.referenceLog j u := zero_lt_one.trans_le (hT1.trans hfT)
  have hlog := Real.log_nonneg (hT1.trans hfT)
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log ((A.test i).path.referenceLog j u) by linarith)
    (I.polylog_bound i)
  have hrate' : (A.test i).path.rate j u ≤ A.commonBound * (A.test i).path.referenceLog j u *
      (1 + Real.log ((A.test i).path.referenceLog j u)) ^ I.polylogPower := by
    calc
      _ ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower := hrate
      _ ≤ A.commonBound * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (A.geometry_bound i) hfpos.le) (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hfpos.le)
  exact hT _ _ hfT ((A.test i).geometry.rates_positive true j u hroom) hrate'

/-- An inward point in an original band retains the leading side buffer
in its dependent logarithm, independently of any source enumeration. -/
theorem dependent_log_ge_owning_buffer_inputs (I : InnerProxyInputs G)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hside : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re)
    (him : |z.im| ≤ 1) (hr : r ∉ Set.range F.freeNode) (hrj : r < j)
    (hpositive : 0 < F.coefficient r j)
    (hbefore : ∀ l, l < j → F.coefficient r l = 0) :
    F.coefficient r j *
        ((A.test i).path.scale j z.re /
          ((A.test i).geometry.constant * Real.rpow
            ((A.test i).path.referenceLog j z.re)
            ((A.test i).geometry.sidePower + 1))) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  classical
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hjl : j ≤ l) : 0 ≤ x l := by
    have hbuf := geometry.retained_buffer sign j l z hjl hz
    have hf := geometry.reference_positive sign j l z.re hz.1
    have hnonneg : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geometry.bufferPower :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact hnonneg.trans hbuf
  have hweight := I.leading_buffer i r j hr hrj hpositive hbefore
  have hlater (l : Fin m) (_hjl : j < l) :
      -(F.coefficient r j * geometry.sideWeight) ≤ F.coefficient r l := by
    have hsum : |F.coefficient r l| ≤ ∑ t, |F.coefficient r t| :=
      Finset.single_le_sum (fun t _ => abs_nonneg (F.coefficient r t)) (Finset.mem_univ l)
    have htotal : 0 ≤ ∑ t, |F.coefficient r t| := Finset.sum_nonneg fun t _ => abs_nonneg _
    have hneg := neg_abs_le (F.coefficient r l)
    dsimp only [geometry] at *
    nlinarith
  have hsum := affine_sum_ge_inward_buffer (F.coefficient r) x j hpositive.le hbefore
    (fun l hl => hx l hl.le) hlater (geometry.inward_buffer sign j z hz hside)
  have hbackground := controlled_background_norm_le A (r := r) hz him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz hr]
  change _ ≤ ∑ l, F.coefficient r l * x l +
    ((geometry.determination sign j).background z r).re
  linarith

/-- Fixed positive contour parameters have a positive common lower bound,
independent of every member of the controlled family. -/
theorem exists_common_epsilon_lower_inputs (I : InnerProxyInputs G) :
    ∃ e : ℝ, 0 < e ∧ ∀ i j, e ≤ (A.test i).geometry.epsilon j := by
  classical
  let S := ∑ j, (I.epsilon j)⁻¹
  have hterm (j : Fin m) : (I.epsilon j)⁻¹ ≤ S :=
    Finset.single_le_sum (fun l _ => (inv_pos.mpr (I.epsilon_positive l)).le) (Finset.mem_univ j)
  have hS : 0 < S := (inv_pos.mpr (I.epsilon_positive p)).trans_le (hterm p)
  refine ⟨S⁻¹, inv_pos.mpr hS, ?_⟩
  intro i j
  rw [I.epsilon_fixed]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (I.epsilon_positive j)) (hterm j)

/-- Every prescribed later real-part tail tolerance holds below good on
one permitted common threshold, retaining the error and height controls. -/
theorem exists_belowGood_tail_threshold_inputs (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        ∀ sign j (z : ℂ), z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) ∧
      ∀ i sign (j child l : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain → far.threshold.Ready (A.test i).path z.re →
        j ≤ child → child < l → 0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re := by
  obtain ⟨e, he, hepsilon⟩ := exists_common_epsilon_lower_inputs I
  let K := 2 * A.commonBound / e
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) A.commonBound_positive.le) he.le
  obtain ⟨T, hT1, hT⟩ := exists_exp_gap_polynomial_small
    A.commonBound K I.polylogPower A.commonBound_positive hK hδ
  obtain ⟨base, hbase, hcontrol⟩ := exists_coupled_threshold_error_and_height I.far
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let far := enlargeCoupledFarThreshold base T
  refine ⟨far, (fun i u h => hbase i u (raiseComparisonThreshold_ready_base h)),
    (fun i u h hstart => hcontrol i u (raiseComparisonThreshold_ready_base h) hstart), ?_⟩
  intro i sign j child l z hz hready hjchild hchildl hheight hgood
  let P := (A.test i).path
  let geometry := (A.test i).geometry
  let g := P.referenceLog child z.re - P.referenceLog l z.re
  let r := P.rate child z.re - P.rate l z.re
  obtain ⟨t, ht, hexpr⟩ := A.gap_comparisons child l hchildl
  have hgap := raiseComparisonThreshold_level hready ht
  rw [hexpr] at hgap
  change T ≤ P.referenceLog child z.re + -1 * P.referenceLog l z.re at hgap
  have hg : T ≤ g := by dsimp only [g]; linarith
  have hg1 : 1 ≤ g := hT1.trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog := Real.log_nonneg hg1
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith) (I.polylog_bound i)
  have hrate := (geometry.real_gap_bounds sign j child l z.re hz.1 hchildl).2
  have hrate' : r ≤ A.commonBound * g * (1 + Real.log g) ^ I.polylogPower := by
    calc
      _ ≤ geometry.constant * g * (1 + Real.log g) ^ geometry.polylogPower := hrate
      _ ≤ A.commonBound * g * (1 + Real.log g) ^ geometry.polylogPower :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.geometry_bound i) hg0)
          (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hg0)
  have hscalar := hT g r hg hrate'
  have hr : 0 ≤ r := sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have heps : e ≤ geometry.epsilon j := hepsilon i j
  have hfactor : 2 * geometry.constant / geometry.epsilon j ≤ K := by
    calc
      _ ≤ 2 * A.commonBound / geometry.epsilon j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num))
          (geometry.epsilon_positive j).le
      _ ≤ K := div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) A.commonBound_positive.le) he heps
  obtain ⟨herror, _⟩ := hcontrol i z.re (raiseComparisonThreshold_ready_base hready)
    ((A.test i).geometry.commonStart_lt_of_mem_room hz)
  have herror1 : geometry.error.value z.re < 1 := lt_of_le_of_lt herror (by norm_num)
  have hraw := realPart_le_mul_gap_factor_of_below geometry hz hjchild hchildl hheight hgood herror1
  have hcost : Real.exp (-g + 2 * geometry.error.value z.re) *
      (1 + (2 * geometry.constant / geometry.epsilon j) * r) ≤ δ := by
    calc
      _ ≤ Real.exp (-g + 2) * (1 + K * r) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hr))
          (add_nonneg zero_le_one (mul_nonneg
            (div_nonneg (mul_nonneg (by norm_num) geometry.constant_positive.le)
              (geometry.epsilon_positive j).le) hr)) (Real.exp_pos _).le
      _ ≤ δ := hscalar
  have hretained := geometry.retained_buffer sign j child z hjchild hz
  have hf := geometry.reference_positive sign j child z.re hz.1
  have hx : 0 ≤ ((geometry.determination sign j).scale child z).re :=
    (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans hretained
  exact hraw.trans (mul_le_mul_of_nonneg_right hcost hx)

/-- One common permitted threshold bounds every dependent cutoff logarithm
at inward points of an original band, without a source-support premise. -/
theorem exists_inward_cutoff_log_threshold_inputs (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        ∀ sign j (z : ℂ), z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) ∧
      ∀ i sign (j r child : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
        far.threshold.Ready (A.test i).path z.re → r ∉ Set.range F.freeNode →
        r < j → j ≤ child →
        0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
        (F.coefficient r child * (A.test i).path.scale child z.re) /
            (2 * (A.commonBound + 1) *
              (1 + (A.test i).path.referenceLog child z.re) ^ (I.bufferPower + 5)) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          (((A.test i).geometry.determination sign j).logarithm r z).re := by
  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  obtain ⟨base, hbase, _, htail⟩ := exists_belowGood_tail_threshold_inputs G I hδ
  obtain ⟨far, hfar, hcontrol⟩ := exists_coupled_threshold_error_and_height base
    (lt_min hδ (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨far, (fun i u h => hbase i u (hfar i u h)), ?_, ?_⟩
  · intro i u h hstart
    obtain ⟨herr, hheight⟩ := hcontrol i u h hstart
    exact ⟨herr.trans (min_le_right _ _), hheight⟩
  · intro i sign j r child z hband hside hready hr hrj hjchild hpositive hbefore
    let geometry := (A.test i).geometry
    obtain ⟨herror, hheight⟩ := hcontrol i z.re hready
      ((A.test i).geometry.commonStart_lt_of_mem_room hband)
    have him := hheight sign j z rfl hband
    have hf := geometry.reference_positive sign j child z.re hband.1
    have hnormalize := common_buffer_le_later hpositive.le (zero_lt_one.trans hf).le
      A.commonBound_positive (I.buffer_bound i)
    rcases lt_or_eq_of_le hjchild with hjchild | rfl
    · have hlog : F.coefficient r child / 2 *
          ((A.test i).path.scale child z.re /
            (1 + (A.test i).path.referenceLog child z.re) ^ geometry.bufferPower) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          ((geometry.determination sign j).logarithm r z).re := by
        by_cases hfringe : (geometry.room sign j).good z.re -
            (geometry.room sign j).collarWidth z.re < signedHeight sign z
        · have hs : z ∈ (geometry.room sign j).fringe := ⟨hband, hfringe, hside⟩
          apply cutoff_log_ge_later_fringe hs him hr hjchild hpositive hbefore
          exact (mul_le_mul_of_nonneg_right (herror.trans (min_le_left _ _))
            (Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient r l))).trans
              (hcoeff r child hpositive)
        · have hcollar := (geometry.room sign j).collar_positive z.re hband.1
          have hbelow : signedHeight sign z ≤ (geometry.room sign j).good z.re := by
            have hlt := le_of_not_gt hfringe
            linarith
          have hnonroot : 0 < j.val := by have := r.isLt; change r.val < j.val at hrj; omega
          have hpositiveheight := signedHeight_positive_of_nonroot geometry hnonroot hband
          apply dependent_log_ge_half_buffer_of_tail A hband him hr hjchild.le hpositive hbefore hδ.le
            (hcoeff r child hpositive)
          intro l hchildl
          exact htail i sign j child l z hband (hfar i z.re hready) hjchild.le hchildl
            hpositiveheight.le hbelow
      exact (sub_le_sub_right hnormalize _).trans hlog
    · have hown := dependent_log_ge_owning_buffer_inputs I hband hside him hr hrj hpositive hbefore
      have hnormalized := common_buffer_le_owning I.bufferPower hpositive.le hf.le
        geometry.constant_positive A.commonBound_positive (A.geometry_bound i) geometry.sidePower_upper
      exact (sub_le_sub_right hnormalized _).trans hown

/-- An active source retains its original band's inward side restriction,
including when that band is strictly inside the outer coupling. -/
theorem activeSource_below_own_side_inputs (I : InnerProxyInputs G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hnonzero : ((G.packet i sign).source q).value z ≠ 0) :
    signedHeight sign z <
      ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).side z.re := by
  have hband := (G.packet i sign).source_in_band q hnonzero
  by_cases hj : (G.packet i sign).sourceBand q < p
  · have hstop := I.source_owned i sign q z hj hz hnonzero
    have hside := ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).side_positive
      z.re hband.1
    have horder := (((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).ordered
      z.re hband.1).2.1
    linarith
  · have heq : (G.packet i sign).sourceBand q = p :=
      le_antisymm ((G.packet i sign).sourceBand_le q) (le_of_not_gt hj)
    rw [heq]
    exact coupledDomain_below_outer_side (A.test i).geometry hz

/-- The full inward buffer holds at every active source, without requiring
that the source lie on the named fringe. -/
theorem activeSource_inward_buffer_inputs (I : InnerProxyInputs G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hnonzero : ((G.packet i sign).source q).value z ≠ 0) :
    (A.test i).geometry.sideWeight *
        (∑ l ∈ Finset.univ.filter (((G.packet i sign).sourceBand q) < ·),
          (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).scale l z).re) +
      (A.test i).path.scale ((G.packet i sign).sourceBand q) z.re /
        ((A.test i).geometry.constant * Real.rpow
          ((A.test i).path.referenceLog ((G.packet i sign).sourceBand q) z.re)
          ((A.test i).geometry.sidePower + 1)) ≤
      (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).scale
        ((G.packet i sign).sourceBand q) z).re :=
  (A.test i).geometry.inward_buffer sign _ z ((G.packet i sign).source_in_band q hnonzero)
    (activeSource_below_own_side_inputs I hz hnonzero).le

/-- A logarithmic upper bound pays for the retained cosine with a loss
linear in the leading reference logarithm and a common fixed power. -/
theorem retained_cosine_ge_exp_leading_inputs (I : InnerProxyInputs G)
    {i : ι} {sign : Bool} {j child l : Fin m} {z : ℂ} {K : ℝ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hjl : j ≤ l)
    (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (hlog : Real.log (1 + (A.test i).path.referenceLog l z.re) ≤
      (A.test i).path.referenceLog child z.re + Real.log K) :
    Real.exp (-1 - (I.bufferPower : ℝ) *
        ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
      Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) := by
  have hl := (A.test i).geometry.reference_positive sign j l z.re hz.1
  have hbase : 0 < 1 + (A.test i).path.referenceLog l z.re := by linarith
  have hpower : ((A.test i).geometry.bufferPower : ℝ) *
      Real.log (1 + (A.test i).path.referenceLog l z.re) ≤
      (I.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log K) :=
    mul_le_mul (by exact_mod_cast I.buffer_bound i) hlog
      (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  calc
    _ ≤ Real.exp (-(A.test i).geometry.error.value z.re -
        ((A.test i).geometry.bufferPower : ℝ) *
          Real.log (1 + (A.test i).path.referenceLog l z.re)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-(A.test i).geometry.error.value z.re) /
        (1 + (A.test i).path.referenceLog l z.re) ^ (A.test i).geometry.bufferPower := by
      rw [Real.exp_sub, ← Real.log_pow, Real.exp_log (pow_pos hbase _)]
    _ ≤ _ := retained_cosine_lower_bound (A.test i).geometry hjl hz

/-- One permitted threshold and one fixed constant give the actual
secondary-cosine payment on every original band of a dependent cutoff. -/
theorem exists_secondary_cosine_threshold_inputs (base : CoupledFarThreshold G)
    (I : InnerProxyInputs G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 1 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j r child l : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re → r ∉ Set.range F.freeNode →
        r < j → j ≤ l → (∀ t, t < child → F.coefficient r t = 0) →
        Real.exp (-1 - (I.bufferPower : ℝ) *
            ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
          Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) := by
  obtain ⟨K, hK, hreference⟩ := exists_secondary_reference_log_bound A
  obtain ⟨base', hbase', hcontrol⟩ := exists_coupled_threshold_error_and_height base zero_lt_one
  let far := enlargeCoupledFarThreshold base' 1
  refine ⟨far, K, hK, fun i u h => hbase' i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j r child l z hz hready hr hrj hjl hbefore
  have horder := referenceLog_antitone_of_enlarged_ready base' zero_le_one hready
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have herr := (hcontrol i z.re (raiseComparisonThreshold_ready_base hready) hstart).1
  exact retained_cosine_ge_exp_leading_inputs I hz hjl herr
    (hreference i r child l z.re hstart hr (hrj.le.trans hjl) hbefore horder)

/-- Every inward cutoff with a common positive cost comparison retains
an exponential of twice its leading reference logarithm. -/
theorem exists_inward_cutoff_cost_threshold_inputs (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) {c : ℝ} (hc : 0 < c) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < j)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < j → F.coefficient r l = 0)
        (cosineNode : Option (Fin m)) (hlater : ∀ l, cosineNode = some l → j ≤ l),
        s.mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          Real.exp (2 * (A.test i).path.referenceLog child z.re) ≤ s.cost z := by
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨base, hbase, _, hlog⟩ := exists_inward_cutoff_log_threshold_inputs G I
  obtain ⟨base', K, hK, hbase', hcosine⟩ := exists_secondary_cosine_threshold_inputs base I
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine a (2 * (A.commonBound + 1))
    (2 + (I.bufferPower : ℝ))
    ((R.taylorOrder + 2 : ℝ) * A.commonBound + 1 +
      (I.bufferPower : ℝ) * Real.log K - Real.log c)
    (I.bufferPower + 5) ha (by linarith [A.commonBound_positive])
  let far := enlargeCoupledFarThreshold base' T
  refine ⟨far, fun i u h => hbase i u (hbase' i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j s hcomparison rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore z hband hside hready hnonzero
  have hjchild := cutoff_leading_at_or_after_band hpositive hbefore
  have hready' := raiseComparisonThreshold_ready_base hready
  have hready0 := hbase' i z.re hready'
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
  have hfT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog child z.re at hfT
  let f := (A.test i).path.referenceLog child z.re
  let g := (((A.test i).geometry.determination sign j).logarithm r z).re
  let H := -1 - (I.bufferPower : ℝ) * (f + Real.log K)
  have hf1 : 1 ≤ f := hT1.trans hfT
  have hH : H ≤ 0 := by
    have hlogK := Real.log_nonneg hK.le
    have hproduct : 0 ≤ (I.bufferPower : ℝ) * (f + Real.log K) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    dsimp only [H]
    linarith
  have hleading := hlog i sign j r child z hband hside hready0 hr hrj hjchild
    hpositive hchildbefore
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (I.bufferPower + 5) :=
    mul_pos (by linarith [A.commonBound_positive]) (pow_pos (by linarith) _)
  have hnum := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcoeff r child hpositive) (Real.exp_pos f).le) hden.le
  have hloglower : a * Real.exp f /
      (2 * (A.commonBound + 1) * (1 + f) ^ (I.bufferPower + 5)) -
        (R.taylorOrder + 2 : ℝ) * A.commonBound ≤ g :=
    (sub_le_sub_right hnum _).trans hleading
  have hscalar := hT f hfT
  have hlogcost : 2 * f ≤ Real.log c + g + H := by
    dsimp only [H]
    linarith
  have hcost := s.cost_comparison z hband (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcost
  have hbaseline : Real.exp (2 * f) ≤ c *
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change Real.exp (2 * f) ≤ c * Real.exp g
      calc
        _ ≤ Real.exp (Real.log c + g) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log hc]
    | some l =>
      have hcos := hcosine i sign j r child l z hband hready' hr hrj (hlater l rfl) hchildbefore
      change Real.exp H ≤ Real.cos _ at hcos
      change Real.exp (2 * f) ≤ c * (Real.exp g * Real.cos _)
      calc
        _ ≤ Real.exp (Real.log c + g + H) := Real.exp_le_exp.mpr hlogcost
        _ = c * (Real.exp g * Real.exp H) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hc]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) hc.le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    have hproduct := (Real.exp_pos (2 * f)).trans_le hbaseline
    exact ((mul_pos_iff_of_pos_left hc).mp hproduct).le
  exact hbaseline.trans ((mul_le_mul_of_nonneg_right hcomparison hbasenonneg).trans hcost)

/-- The actual source decomposition for a current background is part of
every controlled request, with its path direction and zeroth jet retained. -/
noncomputable def backgroundPathSources_inputs (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) (i : ι) (sign : Bool) (j r : Fin m) :
    SourceDecomposition (E i) sign j (.background sign j r) [] .path G.bounds.threshold :=
  G.bounds.sources i sign j (.background sign j r) (Or.inr (Or.inl ⟨r, rfl⟩)) [] I.zeroth .path

/-- The defect of the actual current background is exactly its supported
finite source sum below the side of the band and in the forward window,
without assuming individual source measurability.
Source: 03-separation.tex:91–147,174–205. -/
theorem band_background_defect_eq_sources_inputs (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    pathDefect (fun w => ((A.test i).geometry.determination sign j).background w r) z =
      ∑ q, ((backgroundPathSources_inputs G I i sign j r).source q).value z := by
  have hlocal : (fun w => ((A.test i).geometry.determination sign j).background w r) =ᶠ[𝓝 z]
      ((E i).background sign j r).jet [] := by
    filter_upwards [(bandRoom_domain_isOpen ((A.test i).geometry.room sign j)).mem_nhds hz.1]
      with w hw
    exact ((E i).background_identity sign j r w hw).symm
  rw [pathDefect_congr hlocal]
  exact (backgroundPathSources_inputs G I i sign j r).exact_sum z ⟨⟨hz, hwin⟩, trivial⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_joinCost_reference_threshold_inputs
#print axioms Hilbert16.Separation.dependent_log_ge_owning_buffer_inputs
#print axioms Hilbert16.Separation.exists_common_epsilon_lower_inputs
#print axioms Hilbert16.Separation.exists_belowGood_tail_threshold_inputs
#print axioms Hilbert16.Separation.exists_inward_cutoff_log_threshold_inputs
#print axioms Hilbert16.Separation.activeSource_below_own_side_inputs
#print axioms Hilbert16.Separation.activeSource_inward_buffer_inputs
#print axioms Hilbert16.Separation.retained_cosine_ge_exp_leading_inputs
#print axioms Hilbert16.Separation.exists_secondary_cosine_threshold_inputs
#print axioms Hilbert16.Separation.exists_inward_cutoff_cost_threshold_inputs
#print axioms Hilbert16.Separation.band_background_defect_eq_sources_inputs
