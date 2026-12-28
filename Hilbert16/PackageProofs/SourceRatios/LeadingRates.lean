import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.RealRateIdentities
/-!
# Leading child controls the real rate

Source: 03-separation.tex:640–655,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- The absolute error after removing a leading term is controlled by
one relative tail tolerance and the finite coefficient norm. -/
theorem abs_affine_sum_sub_le_tail {m : ℕ} (a x : Fin m → ℝ) (child : Fin m)
    {δ : ℝ} (hδ : 0 ≤ δ) (hbefore : ∀ l, l < child → a l = 0)
    (hx : ∀ l, 0 ≤ x l) (hratio : ∀ l, child < l → x l ≤ δ * x child) :
    |(∑ l, a l * x l) - a child * x child| ≤
      δ * (∑ l, |a l|) * x child := by
  classical
  have hnonneg (l : Fin m) : 0 ≤ (δ * x child) * |a l| :=
    mul_nonneg (mul_nonneg hδ (hx child)) (abs_nonneg _)
  calc
    _ = |∑ l, (a l * x l - if l = child then a child * x child else 0)| := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ ≤ ∑ l, |a l * x l - if l = child then a child * x child else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, (δ * x child) * |a l| := by
      apply Finset.sum_le_sum
      intro l _
      rcases lt_trichotomy l child with hl | hl | hl
      · simpa only [hbefore l hl, zero_mul, ne_of_lt hl, ite_false, sub_zero, abs_zero]
          using hnonneg l
      · subst l
        simpa only [ite_true, sub_self, abs_zero] using hnonneg child
      · simp only [ne_of_gt hl, ite_false, sub_zero, abs_mul, abs_of_nonneg (hx l)]
        exact (mul_le_mul_of_nonneg_left (hratio l hl) (abs_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [← Finset.mul_sum]; ring

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A logarithm gap controls the real scale-rate product without replacing
any child's individual scale or rate by a coarser common level. -/
theorem path_scale_rate_le_of_log_gap (geometry : AngularGeometry P)
    {child l : Fin m} {u δ : ℝ} (hu : geometry.commonStart < u)
    (hl : child < l) (hδ : 0 < δ)
    (hgap : -Real.log δ ≤ P.referenceLog child u - P.referenceLog l u) :
    P.scale l u * P.rate l u ≤ δ * (P.scale child u * P.rate child u) := by
  have hroom : (geometry.room true child).start < u := by rwa [geometry.common_start]
  have hrate := geometry.rates_positive true l u (by rwa [geometry.common_start])
  have horder := geometry.real_rate_order true child child l u hroom hl
  have hscale : P.scale l u ≤ δ * P.scale child u := by
    calc
      _ ≤ Real.exp (Real.log δ + P.referenceLog child u) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log hδ]; rfl
  exact (mul_le_mul hscale horder.le hrate.le (mul_nonneg hδ.le (Real.exp_pos _).le)).trans_eq (by ring)

variable {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι}

/-- The actual dependent rate differs from its first positive scale-rate
term only by the signed finite tail and the shared background derivative. -/
theorem abs_path_rate_sub_leading_le {i : ι} {r child : Fin m} {u δ : ℝ}
    (hu : (A.test i).geometry.commonStart < u)
    (hr : r ∉ Set.range F.freeNode) (hδ : 0 < δ)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (hgap : ∀ l, child < l → -Real.log δ ≤
      (A.test i).path.referenceLog child u - (A.test i).path.referenceLog l u) :
    |(A.test i).path.rate r u - F.coefficient r child *
      ((A.test i).path.scale child u * (A.test i).path.rate child u)| ≤
      δ * (∑ l, |F.coefficient r l|) *
        ((A.test i).path.scale child u * (A.test i).path.rate child u) + A.commonBound := by
  let x : Fin m → ℝ := fun l => (A.test i).path.scale l u * (A.test i).path.rate l u
  have hx (l : Fin m) : 0 ≤ x l := mul_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive true l u (by rwa [(A.test i).geometry.common_start])).le
  have htail := abs_affine_sum_sub_le_tail (F.coefficient r) x child hδ.le hbefore hx
    (fun l hl => path_scale_rate_le_of_log_gap (A.test i).geometry hu hl hδ (hgap l hl))
  have hbg := abs_deriv_referenceBackground_le i r hu
  rw [path_rate_dependent_identity (A.test i).path r hr
    ((A.test i).geometry.path_start.trans_lt hu)]
  calc
    _ = |((∑ l, F.coefficient r l * x l) - F.coefficient r child * x child) +
        deriv (fun v => (A.test i).path.referenceBackground v r) u| := by
      congr 1
      simp only [x, mul_assoc]
      ring
    _ ≤ |(∑ l, F.coefficient r l * x l) - F.coefficient r child * x child| +
        |deriv (fun v => (A.test i).path.referenceBackground v r) u| := abs_add_le _ _
    _ ≤ _ := add_le_add htail hbg

end Hilbert16.PackageProofs.SourceRatios
