import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SourceGeometry
/-!
Later leading children of dependent cutoffs on the owning fringe.
The finite signed tail is absorbed using one common numerical threshold,
as in §3, lines 379–411 and 630–704.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- A uniformly small nonnegative tail leaves half of the actual leading
term of a signed affine sum. -/
theorem affine_sum_ge_half_leading {m : ℕ} (a x : Fin m → ℝ) (child : Fin m)
    {δ : ℝ} (hδ : 0 ≤ δ) (hbefore : ∀ l, l < child → a l = 0)
    (hx : ∀ l, child ≤ l → 0 ≤ x l)
    (hratio : ∀ l, child < l → x l ≤ δ * x child)
    (hsmall : δ * (∑ l, |a l|) ≤ a child / 2) :
    a child / 2 * x child ≤ ∑ l, a l * x l := by
  classical
  have hc := hx child le_rfl
  have hδx : 0 ≤ δ * x child := mul_nonneg hδ hc
  have hterm (l : Fin m) :
      -(δ * x child) * |a l| + (if l = child then a child * x child else 0) ≤
        a l * x l := by
    rcases lt_trichotomy l child with hl | hl | hl
    · simp [hbefore l hl, ne_of_lt hl]
    · subst l
      have hnonpos : -(δ * x child) * |a child| ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδx) (abs_nonneg _)
      simp only [ite_true]
      linarith
    · have hfirst := mul_le_mul_of_nonneg_right (neg_abs_le (a l)) (hx l hl.le)
      have hsecond := mul_le_mul_of_nonpos_left (hratio l hl)
        (neg_nonpos.mpr (abs_nonneg (a l)))
      simp only [ne_of_gt hl, ite_false, add_zero]
      nlinarith
  have hsum := Finset.sum_le_sum (fun l (_hl : l ∈ (Finset.univ : Finset (Fin m))) => hterm l)
  have hnormalized : a child * x child - δ * (∑ l, |a l|) * x child ≤
      ∑ l, a l * x l := by
    calc
      _ = -(δ * x child) * (∑ l, |a l|) + a child * x child := by ring
      _ ≤ _ := by
        simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true] using hsum
  have hpay := mul_le_mul_of_nonneg_right hsmall hc
  linarith

/-- A fixed finite coefficient array admits a positive common tail-error
tolerance for every one of its positive leading coefficients. -/
theorem exists_coefficient_tail_tolerance {m : ℕ} (a : Fin m → Fin m → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r child, 0 < a r child →
      δ * (∑ l, |a r l|) ≤ a r child / 2 := by
  classical
  let f : Fin m × Fin m → ℝ := fun t =>
    if 0 < a t.1 t.2 then a t.1 t.2 / (2 * (1 + ∑ l, |a t.1 l|)) else 1
  have hf (t : Fin m × Fin m) : 0 < f t := by
    dsimp only [f]
    split_ifs with h
    · apply div_pos h
      positivity
    · exact zero_lt_one
  have hfinite (s : Finset (Fin m × Fin m)) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s, δ ≤ f t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert t s _ ih =>
      obtain ⟨δ, hδ, hb⟩ := ih
      refine ⟨min (f t) δ, lt_min (hf t) hδ, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hb v hv)
  obtain ⟨δ, hδ, hb⟩ := hfinite Finset.univ
  refine ⟨δ, hδ, ?_⟩
  intro r child hpositive
  have hbound := hb (r, child) (Finset.mem_univ _)
  simp only [f, hpositive, ite_true] at hbound
  have hsum : 0 ≤ ∑ l, |a r l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hden : 0 < 2 * (1 + ∑ l, |a r l|) := by positivity
  have hmul := (le_div_iff₀ hden).mp hbound
  nlinarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The existing smallest-logarithm and speed comparisons can impose a
common error tolerance and unit angular height without adding expressions. -/
theorem exists_coupled_threshold_error_and_height (base : CoupledFarThreshold G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ δ ∧
        ∀ sign j z, z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1 := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds hδ))
  let level := max (Real.exp U) A.commonBound
  let far := enlargeCoupledFarThreshold base level
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i u hready hstart
  let P := (A.test i).path
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
  have hclock := raiseComparisonThreshold_level hready he
  rw [hexpr] at hclock
  change level ≤ P.referenceLog P.smallestNode u at hclock
  rw [P.smallest_log u ((A.test i).geometry.path_start.trans_lt hstart)] at hclock
  have hu : U ≤ u := Real.exp_le_exp.mp ((le_max_left _ _).trans hclock)
  have hcut : (A.test i).workingAnchor - R.backstep ≤ u := by
    have h := far.room_ready i u hstart hready true P.smallestNode
    rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep] at h
    exact h.le
  refine ⟨(A.geometry_error_bound i u hcut).trans (hU u hu).le, ?_⟩
  intro sign j z hzu hz
  obtain ⟨e, he, hexpr⟩ := A.speed_comparisons j
  have hspeed := raiseComparisonThreshold_level hready he
  rw [hexpr] at hspeed
  change level ≤ P.rate j u at hspeed
  have hpos := (A.test i).geometry.rates_positive sign j u (far.room_ready i u hstart hready sign j)
  have hconstant : (A.test i).geometry.constant ≤ P.rate j u :=
    (A.geometry_bound i).trans ((le_max_right _ _).trans hspeed)
  have hwidth := (A.test i).geometry.angular_width sign j z hz
  rw [hzu] at hwidth
  exact hwidth.trans ((div_le_one hpos).mpr hconstant)

/-- On the actual fringe, a strictly later leading child retains half its
real part after every signed tail term, with a common bounded background. -/
theorem cutoff_log_ge_later_fringe {i : ι} {sign : Bool} {j r child : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).fringe) (him : |z.im| ≤ 1)
    (hr : r ∉ Set.range F.freeNode) (hjchild : j < child)
    (hpositive : 0 < F.coefficient r child)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (hsmall : (A.test i).geometry.error.value z.re * (∑ l, |F.coefficient r l|) ≤
      F.coefficient r child / 2) :
    F.coefficient r child / 2 *
        ((A.test i).path.scale child z.re /
          (1 + (A.test i).path.referenceLog child z.re) ^ (A.test i).geometry.bufferPower) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hjl : j ≤ l) : 0 ≤ x l := by
    have hbuf := geometry.retained_buffer sign j l z hjl hz.1
    have hf := geometry.reference_positive sign j l z.re hz.1.1
    have hnonneg : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geometry.bufferPower :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact hnonneg.trans hbuf
  have hsum := affine_sum_ge_half_leading (F.coefficient r) x child
    (geometry.error.nonnegative _) hbefore (fun l hl => hx l (hjchild.le.trans hl))
    (fun l hl => geometry.later_ratio sign j child l z hjchild hl hz) hsmall
  have hbuffer := mul_le_mul_of_nonneg_left
    (geometry.retained_buffer sign j child z hjchild.le hz.1) (by positivity : 0 ≤ F.coefficient r child / 2)
  have hbackground := controlled_background_norm_le A (r := r) hz.1 him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz.1 hr]
  change _ ≤ ∑ l, F.coefficient r l * x l + ((geometry.determination sign j).background z r).re
  linarith

/-- One permitted threshold gives the later-leading cutoff log estimate for
every actual source on its original fringe, uniformly over the family. -/
theorem exists_cutoff_fringe_log_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (r child : Fin m) z,
        z ∈ ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).fringe →
        far.threshold.Ready (A.test i).path z.re → r ∉ Set.range F.freeNode →
        (G.packet i sign).sourceBand q < child → 0 < F.coefficient r child →
        (∀ l, l < child → F.coefficient r l = 0) →
        F.coefficient r child / 2 *
            ((A.test i).path.scale child z.re /
              (1 + (A.test i).path.referenceLog child z.re) ^ (A.test i).geometry.bufferPower) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re := by
  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  obtain ⟨far, hbase, hfar⟩ := exists_coupled_threshold_error_and_height Q.far hδ
  refine ⟨far, hbase, ?_⟩
  intro i sign q r child z hz hready hr hjchild hpositive hbefore
  obtain ⟨herror, hheight⟩ := hfar i z.re hready ((A.test i).geometry.commonStart_lt_of_mem_room hz.1)
  have hsum : 0 ≤ ∑ l, |F.coefficient r l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  exact cutoff_log_ge_later_fringe hz (hheight sign _ z rfl hz.1) hr hjchild hpositive hbefore
    ((mul_le_mul_of_nonneg_right herror hsum).trans (hcoeff r child hpositive))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.affine_sum_ge_half_leading
#print axioms Hilbert16.Separation.exists_coefficient_tail_tolerance
#print axioms Hilbert16.Separation.exists_coupled_threshold_error_and_height
#print axioms Hilbert16.Separation.cutoff_log_ge_later_fringe
#print axioms Hilbert16.Separation.exists_cutoff_fringe_log_threshold
