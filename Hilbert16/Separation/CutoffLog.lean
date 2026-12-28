import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BelowGoodTail
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.SourceGeometry
/-!
Common polynomial-buffer lower bounds for supported dependent cutoff
logarithms on the entire coupled domain, in §3, lines 379–411 and 765–794.
-/

open Set Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

/-- A signed dependent equation with a uniformly small real-part tail
retains half its leading polynomial buffer and a bounded background. -/
theorem dependent_log_ge_half_buffer_of_tail
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b R ι)
    {i : ι} {sign : Bool} {j r child : Fin m} {z : ℂ} {δ : ℝ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (him : |z.im| ≤ 1)
    (hr : r ∉ Set.range F.freeNode) (hjchild : j ≤ child)
    (hpositive : 0 < F.coefficient r child)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0) (hδ : 0 ≤ δ)
    (hsmall : δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (htail : ∀ l, child < l →
      (((A.test i).geometry.determination sign j).scale l z).re ≤
        δ * (((A.test i).geometry.determination sign j).scale child z).re) :
    F.coefficient r child / 2 *
        ((A.test i).path.scale child z.re /
          (1 + (A.test i).path.referenceLog child z.re) ^ (A.test i).geometry.bufferPower) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hjl : j ≤ l) : 0 ≤ x l := by
    have hbuf := geometry.retained_buffer sign j l z hjl hz
    have hf := geometry.reference_positive sign j l z.re hz.1
    have hnonneg : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geometry.bufferPower :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact hnonneg.trans hbuf
  have hsum := affine_sum_ge_half_leading (F.coefficient r) x child hδ hbefore
    (fun l hl => hx l (hjchild.trans hl)) htail hsmall
  have hbuffer := mul_le_mul_of_nonneg_left (geometry.retained_buffer sign j child z hjchild hz)
    (by positivity : 0 ≤ F.coefficient r child / 2)
  have hbackground := controlled_background_norm_le A (r := r) hz him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz hr]
  change _ ≤ ∑ l, F.coefficient r l * x l + ((geometry.determination sign j).background z r).re
  linarith

/-- The inward-side buffer dominates one common polynomial denominator. -/
theorem common_buffer_le_owning {a f C D K : ℝ} (N : ℕ)
    (ha : 0 ≤ a) (hf : 1 ≤ f) (hC : 0 < C) (hD : 0 < D) (hCD : C ≤ D) (hK : K ≤ 4) :
    (a * Real.exp f) / (2 * (D + 1) * (1 + f) ^ (N + 5)) ≤
      a * (Real.exp f / (C * Real.rpow f (K + 1))) := by
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  have hpower : Real.rpow f (K + 1) ≤ (1 + f) ^ (N + 5) := by
    calc
      _ ≤ Real.rpow f (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hf (by linarith)
      _ = f ^ 5 := by norm_num
      _ ≤ (1 + f) ^ 5 := pow_le_pow_left₀ hf0.le (by linarith) _
      _ ≤ (1 + f) ^ (N + 5) := pow_le_pow_right₀ (by linarith) (by omega)
  have hden : C * Real.rpow f (K + 1) ≤ 2 * (D + 1) * (1 + f) ^ (N + 5) :=
    mul_le_mul (by linarith) hpower (Real.rpow_pos_of_pos hf0 _).le (by linarith)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg ha (Real.exp_pos _).le)
    (mul_pos hC (Real.rpow_pos_of_pos hf0 _)) hden

/-- The later-child buffer dominates the same common denominator. -/
theorem common_buffer_le_later {a f D : ℝ} {B N : ℕ}
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hD : 0 < D) (hB : B ≤ N) :
    (a * Real.exp f) / (2 * (D + 1) * (1 + f) ^ (N + 5)) ≤
      a / 2 * (Real.exp f / (1 + f) ^ B) := by
  have hpow : (1 + f) ^ B ≤ (1 + f) ^ (N + 5) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hden : 2 * (1 + f) ^ B ≤ 2 * (D + 1) * (1 + f) ^ (N + 5) :=
    mul_le_mul (by linarith) hpow (pow_nonneg (by linarith) _) (by linarith)
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg ha (Real.exp_pos _).le)
    (mul_pos (by norm_num) (pow_pos (by linarith) _)) hden

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common permitted threshold bounds every dependent cutoff logarithm
at inward points of an original band, without a source-support premise. -/
theorem exists_inward_cutoff_log_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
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
              (1 + (A.test i).path.referenceLog child z.re) ^ (Q.bufferPower + 5)) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          (((A.test i).geometry.determination sign j).logarithm r z).re := by
  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  obtain ⟨base, hbase, _, htail⟩ := exists_belowGood_tail_threshold G Q hδ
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
          exact htail i sign j child l z hband (hfar i z.re hready) hjchild.le hchildl
            hpositiveheight.le hbelow
      exact (sub_le_sub_right hnormalize _).trans hlog
    · have hown := dependent_log_ge_owning_buffer Q hband hside him hr hrj hpositive hbefore
      have hnormalized := common_buffer_le_owning Q.bufferPower hpositive.le hf.le
        geometry.constant_positive A.commonBound_positive (A.geometry_bound i) geometry.sidePower_upper
      exact (sub_le_sub_right hnormalized _).trans hown

/-- One permitted threshold gives the common polynomial-buffer log lower
bound for every active supported cutoff throughout its actual owning band. -/
theorem exists_supported_cutoff_log_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        ∀ sign j (z : ℂ), z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (r child : Fin m) z,
        z ∈ coupledDomain (A.test i).geometry sign p → far.threshold.Ready (A.test i).path z.re →
        ((G.packet i sign).source q).value z ≠ 0 → r ∉ Set.range F.freeNode →
        r < (G.packet i sign).sourceBand q → (G.packet i sign).sourceBand q ≤ child →
        0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
        (F.coefficient r child * (A.test i).path.scale child z.re) /
            (2 * (A.commonBound + 1) *
              (1 + (A.test i).path.referenceLog child z.re) ^ (Q.bufferPower + 5)) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re := by
  obtain ⟨far, hbase, hcontrol, hlog⟩ := exists_inward_cutoff_log_threshold G Q
  refine ⟨far, hbase, hcontrol, ?_⟩
  intro i sign q r child z hz hready hnonzero hr hrj hjchild hpositive hbefore
  exact hlog i sign ((G.packet i sign).sourceBand q) r child z
    ((G.packet i sign).source_in_band q hnonzero)
    (activeSource_below_own_side Q hz hnonzero).le hready hr hrj hjchild hpositive hbefore

end Hilbert16.Separation

#print axioms Hilbert16.Separation.dependent_log_ge_half_buffer_of_tail
#print axioms Hilbert16.Separation.common_buffer_le_owning
#print axioms Hilbert16.Separation.common_buffer_le_later
#print axioms Hilbert16.Separation.exists_inward_cutoff_log_threshold
#print axioms Hilbert16.Separation.exists_supported_cutoff_log_threshold
