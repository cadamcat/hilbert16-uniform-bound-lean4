import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.PointCutoffLog
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
/-!
A cutoff log-cost bound that keeps the cosine of the leading child instead of
its polynomial buffer, and the cost bound for an arbitrary lower bound of the
cutoff logarithm. Source: §3, lines 379–395, 718–760.
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The real part of a retained band scale is its modulus times the cosine
of its phase, and the modulus is at least `e^{f - 1}`. -/
theorem band_scale_re_ge_exp_cos {i : ι} {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hjl : j ≤ l)
    (herror : (A.test i).geometry.error.value z.re ≤ 1) :
    Real.exp ((A.test i).path.referenceLog l z.re - 1) *
        Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) ≤
      (((A.test i).geometry.determination sign j).scale l z).re := by
  let geometry := (A.test i).geometry
  have hre := geometry.angular_real sign j l z hjl hz
  have hreal : (A.test i).path.referenceLog l z.re - 1 ≤
      ((geometry.determination sign j).logarithm l z).re := by
    have := (abs_le.mp hre).1
    linarith
  have hscale : ((geometry.determination sign j).scale l z).re =
      Real.exp ((geometry.determination sign j).logarithm l z).re *
        Real.cos ((geometry.determination sign j).logarithm l z).im := by
    simp only [BandDetermination.scale, Complex.exp_re]
  have hpos : 0 < ((geometry.determination sign j).scale l z).re := by
    have hbuf := geometry.retained_buffer sign j l z hjl hz
    have hf := geometry.reference_positive sign j l z.re hz.1
    exact (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)).trans_le hbuf
  have hcos : 0 ≤ Real.cos ((geometry.determination sign j).logarithm l z).im := by
    rw [hscale] at hpos
    exact (pos_of_mul_pos_right hpos (Real.exp_pos _).le).le
  rw [hscale]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hreal) hcos

/-- Pointwise cutoff log bound with the leading cosine: for a later leading
child, half its coefficient times `e^{f - 1}` times its cosine, less the
background bound. -/
theorem point_cutoff_log_lower_cos (Q : CoupledQuantitativeControl G) {δ T : ℝ}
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
    (hr : r ∉ Set.range F.freeNode) (hrj : r < j) (hjchild : j < child)
    (hpositive : 0 < F.coefficient r child) (hbefore : ∀ l, l < child → F.coefficient r l = 0) :
    F.coefficient r child / 2 *
        (Real.exp ((A.test i).path.referenceLog child z.re - 1) *
          Real.cos ((((A.test i).geometry.determination sign j).logarithm child z).im)) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hjl : j ≤ l) : 0 ≤ x l := by
    have hbuf := geometry.retained_buffer sign j l z hjl hband
    have hf := geometry.reference_positive sign j l z.re hband.1
    have hnonneg : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geometry.bufferPower :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact hnonneg.trans hbuf
  have herr1 : geometry.error.value z.re ≤ 1 :=
    herror.trans ((min_le_right _ _).trans (by norm_num))
  have hsum : F.coefficient r child / 2 * x child ≤ ∑ l, F.coefficient r l * x l := by
    by_cases hfringe : (geometry.room sign j).good z.re -
        (geometry.room sign j).collarWidth z.re < signedHeight sign z
    · have hs : z ∈ (geometry.room sign j).fringe := ⟨hband, hfringe, hside⟩
      exact affine_sum_ge_half_leading (F.coefficient r) x child
        (geometry.error.nonnegative _) hbefore (fun l hl => hx l (hjchild.le.trans hl))
        (fun l hl => geometry.later_ratio sign j child l z hjchild hl hs)
        ((mul_le_mul_of_nonneg_right (herror.trans (min_le_left _ _))
          (Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient r l))).trans
            (hcoeff r child hpositive))
    · have hcollar := (geometry.room sign j).collar_positive z.re hband.1
      have hbelow : signedHeight sign z ≤ (geometry.room sign j).good z.re := by
        have hlt := le_of_not_gt hfringe
        linarith
      have hnonroot : 0 < j.val := by have := r.isLt; change r.val < j.val at hrj; omega
      have hpositiveheight := signedHeight_positive_of_nonroot geometry hnonroot hband
      exact affine_sum_ge_half_leading (F.coefficient r) x child hδ.le hbefore
        (fun l hl => hx l (hjchild.le.trans hl))
        (fun l hl => htail i sign j child l z hband hjchild.le hl hpositiveheight.le hbelow
          (herror.trans (min_le_right _ _)) (hgaps l hl))
        (hcoeff r child hpositive)
  have hlead := mul_le_mul_of_nonneg_left (band_scale_re_ge_exp_cos (A := A) hband hjchild.le herr1)
    (by positivity : 0 ≤ F.coefficient r child / 2)
  have hbackground := controlled_background_norm_le A (r := r) hband him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hband hr]
  change _ ≤ ∑ l, F.coefficient r l * x l + ((geometry.determination sign j).background z r).re
  change F.coefficient r child / 2 * (Real.exp ((A.test i).path.referenceLog child z.re - 1) *
      Real.cos (((geometry.determination sign j).logarithm child z).im)) ≤
    F.coefficient r child / 2 * x child at hlead
  linarith

/-- The pointwise cost bound for an active cutoff source, from any lower bound
`g₀` of its cutoff logarithm: the secondary cosine loss and the common
precision are paid as in the crude bound. -/
theorem point_cutoff_cost_ge_of_log (Q : CoupledQuantitativeControl G) {δ K g₀ : ℝ}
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
    {child : Fin m} (hchildbefore : ∀ l, l < child → F.coefficient r l = 0) {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hready : G.bounds.threshold.Ready (A.test i).path z.re)
    (hnz : ((G.packet i sign).source q).value z ≠ 0)
    (herror : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2))
    (horder : Antitone (fun t => (A.test i).path.referenceLog t z.re))
    (hlog : g₀ ≤
      (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re) :
    Real.exp (Real.log G.sourcePrecision + g₀ - 1 -
      (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
      ((G.packet i sign).source q).cost z := by
  have hband := (G.packet i sign).source_in_band q hnz
  set f := (A.test i).path.referenceLog child z.re with hfdef
  set g := (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re
    with hgdef
  have hf := (A.test i).geometry.reference_positive sign ((G.packet i sign).sourceBand q) child z.re
    hband.1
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
  calc Real.exp (Real.log G.sourcePrecision + g₀ - 1 - (Q.bufferPower : ℝ) * (f + Real.log K)) ≤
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

end Hilbert16.Separation

#print axioms Hilbert16.Separation.point_cutoff_log_lower_cos
#print axioms Hilbert16.Separation.point_cutoff_cost_ge_of_log
