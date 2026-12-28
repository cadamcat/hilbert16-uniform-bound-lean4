import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackgroundSensitivity
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DefectPropagation
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SecondaryCosine
/-!
Background differences propagate quantitatively through the actual
triangular logarithms. On a selected join collar this gives the adjacent
logarithm and scale comparison used in §3, lines 379–411.
-/

open Set Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

/-- Two current determinations have identical free logarithms. Their
background differences therefore control every retained logarithm by a
finite polynomial in the common exponential bound. -/
theorem band_logarithm_sub_le_polynomial {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign sign' : Bool} {j j' base : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) (hz' : z ∈ (geometry.room sign' j').domain)
    {L B : ℝ} (hB : 0 ≤ B)
    (hleft : ∀ l, base < l → ((geometry.determination sign j).logarithm l z).re ≤ L)
    (hright : ∀ l, base < l → ((geometry.determination sign' j').logarithm l z).re ≤ L)
    (hbackground : ∀ l, base ≤ l → ‖(geometry.determination sign j).background z l -
      (geometry.determination sign' j').background z l‖ ≤ B)
    (r : Fin m) (hbase : base ≤ r) :
    ‖(geometry.determination sign j).logarithm r z -
      (geometry.determination sign' j').logarithm r z‖ ≤
        B * (1 + flagCoefficientNormSum F * Real.exp L) ^ (m - r.val) := by
  let V := geometry.determination sign j
  let W := geometry.determination sign' j'
  let a : Fin m → Fin m → ℝ := fun i l => |F.coefficient i l| * Real.exp L
  let d : Fin m → ℝ := fun i => ‖V.logarithm i z - W.logarithm i z‖
  let b : Fin m → ℝ := fun i => ‖V.background z i - W.background z i‖
  have hmass : 0 ≤ flagCoefficientNormSum F :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hrow (i : Fin m) (_hbi : base ≤ i) : (∑ l, a i l) ≤ flagCoefficientNormSum F * Real.exp L := by
    have hcoeff : (∑ l, |F.coefficient i l|) ≤ flagCoefficientNormSum F :=
      Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient s l))
        (Finset.mem_univ i)
    change (∑ l, |F.coefficient i l| * Real.exp L) ≤ _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos L).le
  have hrec (i : Fin m) (hbi : base ≤ i) : d i ≤ (∑ l, a i l * d l) + b i := by
    by_cases hfree : i ∈ Set.range F.freeNode
    · obtain ⟨t, rfl⟩ := hfree
      have heq : V.logarithm (F.freeNode t) z = W.logarithm (F.freeNode t) z :=
        (V.free_identity z (geometry.domain_inside sign j hz) t).trans
          (W.free_identity z (geometry.domain_inside sign' j' hz') t).symm
      change ‖V.logarithm (F.freeNode t) z - W.logarithm (F.freeNode t) z‖ ≤ _
      rw [heq, sub_self, norm_zero]
      exact add_nonneg (Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos L).le) (norm_nonneg _)) (norm_nonneg _)
    · have heq : V.logarithm i z - W.logarithm i z =
          (∑ l, (F.coefficient i l : ℂ) *
            (Complex.exp (V.logarithm l z) - Complex.exp (W.logarithm l z))) +
              (V.background z i - W.background z i) := by
        rw [V.dependency_identity z (geometry.domain_inside sign j hz) i hfree,
          W.dependency_identity z (geometry.domain_inside sign' j' hz') i hfree]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have hterm (l : Fin m) :
          ‖(F.coefficient i l : ℂ) * (Complex.exp (V.logarithm l z) -
            Complex.exp (W.logarithm l z))‖ ≤ a i l * d l := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        by_cases hil : i < l
        · have hdiff := norm_exp_sub_exp_le_of_re_le (hleft l (hbi.trans_lt hil))
            (hright l (hbi.trans_lt hil))
          exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans_eq (by dsimp only [a, d]; ring)
        · simp only [F.triangular i l (le_of_not_gt hil), abs_zero, zero_mul, a, le_refl]
      change ‖V.logarithm i z - W.logarithm i z‖ ≤ _
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm l)) le_rfl)
  exact triangular_recurrence_bound a d b base
    (fun i l => mul_nonneg (abs_nonneg _) (Real.exp_pos L).le)
    (fun i l hli => by simp only [a, F.triangular i l hli, abs_zero, zero_mul])
    (mul_nonneg hmass (Real.exp_pos L).le) hB hrow hbackground hrec r hbase

/-- One coefficient-dependent exponential multiplier controls current
logarithm and retained scale differences, including the preceding logarithm. -/
theorem exists_band_difference_multiplier {m k : ℕ} (F : FlagSignature m k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : FreePath F) (geometry : AngularGeometry P)
      (sign sign' : Bool) (j j' p base r : Fin m) (z : ℂ) (B : ℝ),
      z ∈ (geometry.room sign j).domain → z ∈ (geometry.room sign' j').domain →
      j ≤ p → j' ≤ p → p.val ≤ base.val + 1 → base ≤ r →
      Antitone (fun t => P.referenceLog t z.re) → geometry.error.value z.re ≤ 1 → 0 ≤ B →
      (∀ l, base ≤ l → ‖(geometry.determination sign j).background z l -
        (geometry.determination sign' j').background z l‖ ≤ B) →
      ‖(geometry.determination sign j).logarithm r z -
        (geometry.determination sign' j').logarithm r z‖ ≤ Real.exp (D * P.referenceLog p z.re) * B ∧
      (p ≤ r → ‖(geometry.determination sign j).scale r z -
        (geometry.determination sign' j').scale r z‖ ≤ Real.exp (D * P.referenceLog p z.re) * B) := by
  let S := flagCoefficientNormSum F
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  let D := ((m + 1 : ℕ) : ℝ) * (Real.log (1 + S) + 2)
  have hD : 0 < D := mul_pos (by positivity) (by linarith [Real.log_nonneg (show 1 ≤ 1 + S by linarith)])
  refine ⟨D, hD, ?_⟩
  intro P geometry sign sign' j j' p base r z B hz hz' hjp hj'p hpbase hbr horder herr hB hbackground
  let f := P.referenceLog p z.re
  let Z := Real.exp (f + 1)
  have hf : 1 ≤ f := (geometry.reference_positive sign j p z.re hz.1).le
  have hZ : 1 ≤ Z := Real.one_le_exp (by linarith)
  have hreal (s : Bool) (a : Fin m) (ha : z ∈ (geometry.room s a).domain)
      (hap : a ≤ p) (l : Fin m) (hpl : p ≤ l) :
      ((geometry.determination s a).logarithm l z).re ≤ f + 1 := by
    have h := (abs_le.mp (geometry.angular_real s a l z (hap.trans hpl) ha)).2
    have hord := horder hpl
    dsimp only [f]
    linarith
  have hpl (l : Fin m) (hbl : base < l) : p ≤ l := by
    change base.val < l.val at hbl
    change p.val ≤ l.val
    omega
  have hpoly := band_logarithm_sub_le_polynomial geometry hz hz' hB
    (fun l hl => hreal sign j hz hjp l (hpl l hl))
    (fun l hl => hreal sign' j' hz' hj'p l (hpl l hl)) hbackground r hbr
  have hR : 1 ≤ 1 + S * Z := by nlinarith [mul_nonneg hS (zero_le_one.trans hZ)]
  have hpow : (1 + S * Z) ^ (m - r.val) ≤ (1 + S * Z) ^ m :=
    pow_le_pow_right₀ hR (Nat.sub_le _ _)
  have hpoly' : ‖(geometry.determination sign j).logarithm r z -
      (geometry.determination sign' j').logarithm r z‖ ≤ B * (1 + S * Z) ^ m :=
    hpoly.trans (mul_le_mul_of_nonneg_left hpow hB)
  have hmult : Z * (1 + S * Z) ^ m ≤ Real.exp (D * f) := triangular_multiplier_le_exp m hS hf
  constructor
  · have hfirst : (1 + S * Z) ^ m ≤ Z * (1 + S * Z) ^ m := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ (pow_nonneg (by linarith) m)
    exact hpoly'.trans ((mul_le_mul_of_nonneg_left (hfirst.trans hmult) hB).trans_eq (mul_comm _ _))
  · intro hpr
    have hscale := norm_exp_sub_exp_le_of_re_le (hreal sign j hz hjp r hpr)
      (hreal sign' j' hz' hj'p r hpr)
    change ‖Complex.exp _ - Complex.exp _‖ ≤ _
    calc
      _ ≤ Z * ‖(geometry.determination sign j).logarithm r z -
          (geometry.determination sign' j').logarithm r z‖ := hscale
      _ ≤ Z * (B * (1 + S * Z) ^ m) := mul_le_mul_of_nonneg_left hpoly' (Real.exp_pos _).le
      _ = B * (Z * (1 + S * Z) ^ m) := by ring
      _ ≤ B * Real.exp (D * f) := mul_le_mul_of_nonneg_left hmult hB
      _ = _ := mul_comm _ _

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Adjacent actual logarithms and scales retain their common exponential
join error, up to one fixed exponential multiplier in the retained logarithm. -/
theorem exists_adjacent_band_join_estimate (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (D : ℝ), 0 < D ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < p) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → p.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) ∧
        (p ≤ r → ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  obtain ⟨base, hbase, herror⟩ := exists_coupled_threshold_error_and_height Q.far zero_lt_one
  let far := enlargeCoupledFarThreshold base 1
  refine ⟨far, D, hD, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  let next : Fin m := ⟨j.val + 1, hjnext⟩
  have hnext : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain := by
    apply (A.test i).geometry.entering_overlap sign next hnext
    simpa only [hprev] using hz
  have hnextp : next ≤ p := by
    change j.val + 1 ≤ p.val
    exact Nat.succ_le_of_lt hj
  have hbackground (l : Fin m) (_hrl : r ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).geometry.determination sign next).background z l‖ ≤
      G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) := by
    have h := G.bounds.background_join i sign j hjnext l z hz (far.packet_ready i z.re hready)
    rw [(E i).background_identity sign j l z hz.1,
      (E i).background_identity sign next l z hz'] at h
    exact h
  obtain ⟨hlog, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign sign j next p r r z
    (G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re))
    hz.1 hz' hj.le hnextp hpr le_rfl
    (referenceLog_antitone_of_enlarged_ready base zero_le_one hready)
    (herror i z.re (raiseComparisonThreshold_ready_base hready)
      ((A.test i).geometry.commonStart_lt_of_mem_room hz.1)).1
    (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le) hbackground
  have heq : Real.exp (D * (A.test i).path.referenceLog p z.re) *
      (G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) =
      G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
        G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) := by
    rw [sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  exact ⟨hlog.trans_eq heq, fun h => (hscale h).trans_eq heq⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.band_logarithm_sub_le_polynomial
#print axioms Hilbert16.Separation.exists_band_difference_multiplier
#print axioms Hilbert16.Separation.exists_adjacent_band_join_estimate
