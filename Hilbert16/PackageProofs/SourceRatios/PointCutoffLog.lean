import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top.BelowGoodRatio
import Hilbert16.PackageProofs.SourceEnvelope.Top.BelowGoodTail
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffFringe
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffLeading
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffLog
import Hilbert16.PackageProofs.SourceEnvelope.Top.GoodPhase
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
/-!
# Pointwise lower bounds for cutoff costs

Source: 03-separation.tex:379–395,632–700,776–786.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Common constants for the pointwise cutoff log bound: a coefficient tail
tolerance and a gap level giving that tolerance below good. -/
theorem exists_point_cutoff_log_constants (Q : CoupledQuantitativeControl G) :
    ∃ δ T : ℝ, 0 < δ ∧ 1 ≤ T ∧
      (∀ r child, 0 < F.coefficient r child →
        δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2) ∧
      ∀ i sign (j child l : Fin m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain → j ≤ child → child < l →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (A.test i).geometry.error.value z.re ≤ 1 / 2 →
        T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re := by
  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  obtain ⟨e, he, hepsilon⟩ := exists_common_epsilon_lower Q
  let K := 2 * A.commonBound / e
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) A.commonBound_positive.le) he.le
  obtain ⟨T, hT1, hT⟩ := exists_exp_gap_polynomial_small
    A.commonBound K Q.polylogPower A.commonBound_positive hK hδ
  refine ⟨δ, T, hδ, hT1, hcoeff, ?_⟩
  intro i sign j child l z hz hjchild hchildl hheight hgood herror hgap
  let P := (A.test i).path
  let geometry := (A.test i).geometry
  let g := P.referenceLog child z.re - P.referenceLog l z.re
  let r := P.rate child z.re - P.rate l z.re
  have hg : T ≤ g := hgap
  have hg1 : 1 ≤ g := hT1.trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog := Real.log_nonneg hg1
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith) (Q.polylog_bound i)
  have hrate := (geometry.real_gap_bounds sign j child l z.re hz.1 hchildl).2
  have hrate' : r ≤ A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower := by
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

/-- The pointwise cutoff log bound: at an inward point of the owning band with
small error and unit height, and with the later gaps of the leading child at
least the common level, the dependent logarithm keeps the leading exponential
over a polynomial. Source: 03-separation.tex:379–395. -/
theorem point_cutoff_log_lower (Q : CoupledQuantitativeControl G) {δ T : ℝ}
    (hδ : 0 < δ)
    (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (htail : ∀ i sign (j child l : Fin m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain → j ≤ child → child < l →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (A.test i).geometry.error.value z.re ≤ 1 / 2 →
        T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re)
    {i : ι} {sign : Bool} {j r child : Fin m} {z : ℂ}
    (hband : z ∈ ((A.test i).geometry.room sign j).domain)
    (hside : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re)
    (him : |z.im| ≤ 1)
    (herror : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2))
    (hgaps : ∀ l, child < l →
      T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re)
    (hr : r ∉ Set.range F.freeNode) (hrj : r < j) (hjchild : j ≤ child)
    (hpositive : 0 < F.coefficient r child) (hbefore : ∀ l, l < child → F.coefficient r l = 0) :
    (F.coefficient r child * (A.test i).path.scale child z.re) /
        (2 * (A.commonBound + 1) *
          (1 + (A.test i).path.referenceLog child z.re) ^ (Q.bufferPower + 5)) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  let geometry := (A.test i).geometry
  have hf := geometry.reference_positive sign j child z.re hband.1
  have hnormalize := common_buffer_le_later hpositive.le (zero_lt_one.trans hf).le
    A.commonBound_positive (Q.buffer_bound i)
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
        exact htail i sign j child l z hband hjchild.le hchildl hpositiveheight.le hbelow
          (herror.trans (min_le_right _ _)) (hgaps l hchildl)
    exact (sub_le_sub_right hnormalize _).trans hlog
  · have hown := dependent_log_ge_owning_buffer Q hband hside him hr hrj hpositive hbefore
    have hnormalized := common_buffer_le_owning Q.bufferPower hpositive.le hf.le
      geometry.constant_positive A.commonBound_positive (A.geometry_bound i) geometry.sidePower_upper
    exact (sub_le_sub_right hnormalized _).trans hown

/-- Pointwise cost lower bound for an active cutoff source: the cutoff log
bound, the secondary cosine loss and the common precision combine at a point
with packet readiness, small error, unit height and large later gaps.
Source: 03-separation.tex:379–395, 776–786. -/
theorem point_cutoff_cost_ge (Q : CoupledQuantitativeControl G) {δ T a K : ℝ}
    (hδ : 0 < δ)
    (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (htail : ∀ i sign (j child l : Fin m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain → j ≤ child → child < l →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (A.test i).geometry.error.value z.re ≤ 1 / 2 →
        T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re)
    (ha : 0 < a) (hacoeff : ∀ r child, 0 < F.coefficient r child → a ≤ F.coefficient r child)
    (hK : 1 < K)
    (hsec : ∀ (i : ι) (r child l : Fin m) (u : ℝ),
      (A.test i).geometry.commonStart < u → r ∉ Set.range F.freeNode → r ≤ l →
      (∀ t, t < child → F.coefficient r t = 0) →
      Antitone (fun t => (A.test i).path.referenceLog t u) →
      Real.log (1 + (A.test i).path.referenceLog l u) ≤
        (A.test i).path.referenceLog child u + Real.log K)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {rule : C.Cutoff} {r : Fin m}
    {hrj : r < (G.packet i sign).sourceBand q} {hr : r ∉ Set.range F.freeNode}
    {hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0}
    {cosineNode : Option (Fin m)}
    {hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l}
    (hmech : ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater)
    {child : Fin m} (hpositive : 0 < F.coefficient r child)
    (hchildbefore : ∀ l, l < child → F.coefficient r l = 0) {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hready : G.bounds.threshold.Ready (A.test i).path z.re)
    (hnz : ((G.packet i sign).source q).value z ≠ 0) (him : |z.im| ≤ 1)
    (herror : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2))
    (hgaps : ∀ l, child < l →
      T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re)
    (horder : Antitone (fun t => (A.test i).path.referenceLog t z.re)) :
    Real.exp (Real.log G.sourcePrecision +
      (a * (A.test i).path.scale child z.re /
          (2 * (A.commonBound + 1) *
            (1 + (A.test i).path.referenceLog child z.re) ^ (Q.bufferPower + 5)) -
        (R.taylorOrder + 2 : ℝ) * A.commonBound) - 1 -
      (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
      ((G.packet i sign).source q).cost z := by
  have hjchild := cutoff_leading_at_or_after_band hpositive hbefore
  have hband := (G.packet i sign).source_in_band q hnz
  have hside := (activeSource_below_own_side Q hz hnz).le
  have hlog := point_cutoff_log_lower Q hδ hcoeff htail hband hside him herror hgaps hr hrj
    hjchild hpositive hchildbefore
  set f := (A.test i).path.referenceLog child z.re with hfdef
  set g := (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re
    with hgdef
  have hf := (A.test i).geometry.reference_positive sign ((G.packet i sign).sourceBand q) child z.re hband.1
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) :=
    mul_pos (by linarith [A.commonBound_positive]) (pow_pos (by linarith) _)
  have hnum : a * (A.test i).path.scale child z.re / (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) ≤
      F.coefficient r child * (A.test i).path.scale child z.re /
        (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hacoeff r child hpositive)
      (Real.exp_pos _).le) hden.le
  set Hloss := -1 - (Q.bufferPower : ℝ) * (f + Real.log K) with hHloss
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hHneg : Hloss ≤ 0 := by
    have : 0 ≤ (Q.bufferPower : ℝ) * (f + Real.log K) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hcost := ((G.packet i sign).source q).cost_comparison z hband hready hnz
  rw [hmech] at hcost
  have hσ := G.sourcePrecision_positive
  have hbaseline : Real.exp (g + Hloss) ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change Real.exp (g + Hloss) ≤ Real.exp g
      exact Real.exp_le_exp.mpr (by linarith)
    | some l =>
      have hjl := hlater l rfl
      have hzc : (A.test i).geometry.commonStart < z.re := by
        simpa only [(A.test i).geometry.common_start] using hband.1
      have hcos := retained_cosine_ge_exp_leading Q hband hjl
        (herror.trans ((min_le_right _ _).trans (by norm_num)))
        (hsec i r child l z.re hzc hr (hrj.le.trans hjl) hchildbefore horder)
      change Real.exp Hloss ≤ Real.cos _ at hcos
      change Real.exp (g + Hloss) ≤ Real.exp g * Real.cos _
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
    (Real.exp_pos _).le.trans hbaseline
  calc Real.exp (Real.log G.sourcePrecision +
        (a * (A.test i).path.scale child z.re /
            (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound) - 1 - (Q.bufferPower : ℝ) * (f + Real.log K)) ≤
      Real.exp (Real.log G.sourcePrecision + (g + Hloss)) := by
        apply Real.exp_le_exp.mpr
        rw [hHloss]
        linarith
    _ = G.sourcePrecision * Real.exp (g + Hloss) := by rw [Real.exp_add, Real.exp_log hσ]
    _ ≤ G.sourcePrecision *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
        mul_le_mul_of_nonneg_left hbaseline hσ.le
    _ ≤ ((G.packet i sign).source q).costLower *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
        mul_le_mul_of_nonneg_right (G.source_cost i sign q) hbasenonneg
    _ ≤ _ := hcost

end Hilbert16.PackageProofs.SourceRatios
