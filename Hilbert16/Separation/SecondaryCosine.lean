import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.CutoffLog
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SourceGeometry
/-!
The real dependent equation bounds every retained secondary reference
logarithm by the exponential of its leading child. This pays the secondary
cosine loss in the cutoff estimates of §3, lines 379–411 and 765–794.
-/

open Set Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- The root zeroth-jet bound controls the actual real reference background. -/
theorem controlled_referenceBackground_abs_le (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j r : Fin m) {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) :
    |(A.test i).path.referenceBackground u r| ≤ A.commonBound := by
  have h := controlled_background_reference_jet_bound A i sign j r
    (a := 0) (Nat.zero_le _) hu
  simpa only [realJet, Function.iterate_zero, id_eq, A.background_reference,
    Complex.norm_real, Real.norm_eq_abs] using h

/-- A real dependent logarithm is bounded above by the absolute coefficient
sum times its leading exponential, plus the common reference background. -/
theorem dependent_referenceLog_le_exp_leading (A : ControlledPacketTests F b R ι)
    {i : ι} {sign : Bool} {j r child : Fin m} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u)
    (hr : r ∉ Set.range F.freeNode)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (horder : Antitone (fun l => (A.test i).path.referenceLog l u)) :
    (A.test i).path.referenceLog r u ≤
      (∑ l, |F.coefficient r l|) * Real.exp ((A.test i).path.referenceLog child u) +
        A.commonBound := by
  have hstart := (A.test i).geometry.path_start.trans_lt hu
  have hbackground := controlled_referenceBackground_abs_le A i sign j r hu
  have hsum : (∑ l, F.coefficient r l * Real.exp ((A.test i).path.referenceLog l u)) ≤
      (∑ l, |F.coefficient r l|) * Real.exp ((A.test i).path.referenceLog child u) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : l < child
    · rw [hbefore l hl]
      simp
    · calc
        _ ≤ |F.coefficient r l| * Real.exp ((A.test i).path.referenceLog l u) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |F.coefficient r l| * Real.exp ((A.test i).path.referenceLog child u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (horder (le_of_not_gt hl)))
            (abs_nonneg _)
  rw [(A.test i).path.dependent_agreement r u hstart hr]
  exact add_le_add hsum ((le_abs_self _).trans hbackground)

/-- One constant from the fixed coefficient array and background bound pays
for every later reference logarithm, even before the leading child. -/
theorem exists_secondary_reference_log_bound (A : ControlledPacketTests F b R ι) :
    ∃ K : ℝ, 1 < K ∧ ∀ (i : ι) (r child l : Fin m) (u : ℝ),
      (A.test i).geometry.commonStart < u → r ∉ Set.range F.freeNode → r ≤ l →
      (∀ t, t < child → F.coefficient r t = 0) →
      Antitone (fun t => (A.test i).path.referenceLog t u) →
      Real.log (1 + (A.test i).path.referenceLog l u) ≤
        (A.test i).path.referenceLog child u + Real.log K := by
  let S : ℝ := ∑ r, ∑ t, |F.coefficient r t|
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => abs_nonneg _
  let K := 1 + S + A.commonBound
  have hK : 1 < K := by dsimp only [K]; linarith [A.commonBound_positive]
  refine ⟨K, hK, ?_⟩
  intro i r child l u hu hr hrl hbefore horder
  have hroom : ((A.test i).geometry.room true l).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hchild := (A.test i).geometry.reference_positive true l child u hroom
  have hl := (A.test i).geometry.reference_positive true l l u hroom
  have hexp : 1 ≤ Real.exp ((A.test i).path.referenceLog child u) :=
    Real.one_le_exp (by linarith)
  have hrow : (∑ t, |F.coefficient r t|) ≤ S :=
    Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun t _ =>
      abs_nonneg (F.coefficient s t)) (Finset.mem_univ r)
  have hreference := dependent_referenceLog_le_exp_leading A (j := l) (sign := true)
    hu hr hbefore horder
  have hupper : 1 + (A.test i).path.referenceLog l u ≤
      K * Real.exp ((A.test i).path.referenceLog child u) := by
    have hcoeff := mul_le_mul_of_nonneg_right hrow (Real.exp_pos
      ((A.test i).path.referenceLog child u)).le
    have hconstant := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ 1 + A.commonBound by linarith [A.commonBound_positive])
    have hlr := horder hrl
    dsimp only [K]
    nlinarith
  calc
    _ ≤ Real.log (K * Real.exp ((A.test i).path.referenceLog child u)) :=
      Real.log_le_log (by linarith) hupper
    _ = (A.test i).path.referenceLog child u + Real.log K := by
      rw [Real.log_mul (by linarith : K ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
      ring

variable {Tag : Type} {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Nonnegative thresholds on the existing gap comparisons order all real
reference logarithms in their original index order. -/
theorem referenceLog_antitone_of_enlarged_ready (base : CoupledFarThreshold G)
    {level : ℝ} (hlevel : 0 ≤ level) {i : ι} {u : ℝ}
    (hready : (enlargeCoupledFarThreshold base level).threshold.Ready (A.test i).path u) :
    Antitone (fun l => (A.test i).path.referenceLog l u) := by
  intro r l hrl
  rcases lt_or_eq_of_le hrl with hrl | rfl
  · obtain ⟨e, he, hexpr⟩ := A.gap_comparisons r l hrl
    have hgap := raiseComparisonThreshold_level hready he
    rw [hexpr] at hgap
    dsimp only [RateExpression.eval] at hgap
    linarith
  · exact le_rfl

/-- A logarithmic upper bound pays for the retained cosine with a loss
linear in the leading reference logarithm and a common fixed power. -/
theorem retained_cosine_ge_exp_leading (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {j child l : Fin m} {z : ℂ} {K : ℝ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hjl : j ≤ l)
    (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (hlog : Real.log (1 + (A.test i).path.referenceLog l z.re) ≤
      (A.test i).path.referenceLog child z.re + Real.log K) :
    Real.exp (-1 - (Q.bufferPower : ℝ) *
        ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
      Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) := by
  have hl := (A.test i).geometry.reference_positive sign j l z.re hz.1
  have hbase : 0 < 1 + (A.test i).path.referenceLog l z.re := by linarith
  have hpower : ((A.test i).geometry.bufferPower : ℝ) *
      Real.log (1 + (A.test i).path.referenceLog l z.re) ≤
      (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log K) :=
    mul_le_mul (by exact_mod_cast Q.buffer_bound i) hlog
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
theorem exists_secondary_cosine_threshold (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 1 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j r child l : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re → r ∉ Set.range F.freeNode →
        r < j → j ≤ l → (∀ t, t < child → F.coefficient r t = 0) →
        Real.exp (-1 - (Q.bufferPower : ℝ) *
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
  exact retained_cosine_ge_exp_leading Q hz hjl herr
    (hreference i r child l z.re hstart hr (hrj.le.trans hjl) hbefore horder)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.controlled_referenceBackground_abs_le
#print axioms Hilbert16.Separation.dependent_referenceLog_le_exp_leading
#print axioms Hilbert16.Separation.exists_secondary_reference_log_bound
#print axioms Hilbert16.Separation.referenceLog_antitone_of_enlarged_ready
#print axioms Hilbert16.Separation.retained_cosine_ge_exp_leading
#print axioms Hilbert16.Separation.exists_secondary_cosine_threshold
