import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Mixed retained monomials on the layer trajectory
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem fastMonomial_append (S : LayerSpec) (u : ComplexSpace S.left.count)
    (v : ComplexSpace S.right.count) (μ : LayerFastIndex S) :
    fastMonomial (Fin.append u v) μ =
      (∏ i : Fin S.left.count, u i ^ μ (Fin.castAdd S.right.count i)) *
      (∏ j : Fin S.right.count, v j ^ μ (Fin.natAdd S.left.count j)) := by
  unfold fastMonomial
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem fastMonomial_layerFastProfile (S : LayerSpec) (q D : ℂ)
    (w : LayerBoundedPoint S) (μ : LayerFastIndex S) :
    fastMonomial (layerFastProfile S q D w) μ =
      fastMonomial (Fin.append w.1 w.2.1) μ *
        Complex.exp (- (layerLeftCharge S μ : ℂ) * D - (layerRightCharge S μ : ℂ) * (q - D)) := by
  have heq1 : fastMonomial (layerFastProfile S q D w) μ =
      (∏ i : Fin S.left.count, (w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)) ^ μ (Fin.castAdd S.right.count i)) *
      (∏ j : Fin S.right.count, (w.2.1 j * Complex.exp (-(S.right.weight j : ℂ) * (q - D))) ^ μ (Fin.natAdd S.left.count j)) :=
    fastMonomial_append S _ _ μ
  have heq2 : fastMonomial (Fin.append w.1 w.2.1) μ =
      (∏ i : Fin S.left.count, w.1 i ^ μ (Fin.castAdd S.right.count i)) *
      (∏ j : Fin S.right.count, w.2.1 j ^ μ (Fin.natAdd S.left.count j)) :=
    fastMonomial_append S w.1 w.2.1 μ
  rw [heq1, heq2]
  have hleft : (∏ i : Fin S.left.count,
      (w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)) ^ μ (Fin.castAdd S.right.count i)) =
      (∏ i : Fin S.left.count, w.1 i ^ μ (Fin.castAdd S.right.count i)) *
        Complex.exp (- (layerLeftCharge S μ : ℂ) * D) := by
    have hterm : (∏ x : Fin S.left.count,
        (w.1 x * Complex.exp (-(S.left.weight x : ℂ) * D)) ^ μ (Fin.castAdd S.right.count x)) =
        ∏ x : Fin S.left.count, (w.1 x ^ μ (Fin.castAdd S.right.count x) *
          Complex.exp (- ((S.left.weight x * μ (Fin.castAdd S.right.count x) : ℂ) * D))) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 1
      ring_nf
    rw [hterm, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    unfold layerLeftCharge
    push_cast
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hright : (∏ j : Fin S.right.count,
      (w.2.1 j * Complex.exp (-(S.right.weight j : ℂ) * (q - D))) ^ μ (Fin.natAdd S.left.count j)) =
      (∏ j : Fin S.right.count, w.2.1 j ^ μ (Fin.natAdd S.left.count j)) *
        Complex.exp (- (layerRightCharge S μ : ℂ) * (q - D)) := by
    have hterm : (∏ x : Fin S.right.count,
        (w.2.1 x * Complex.exp (-(S.right.weight x : ℂ) * (q - D))) ^ μ (Fin.natAdd S.left.count x)) =
        ∏ x : Fin S.right.count, (w.2.1 x ^ μ (Fin.natAdd S.left.count x) *
          Complex.exp (- ((S.right.weight x * μ (Fin.natAdd S.left.count x) : ℂ) * (q - D)))) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 1
      ring_nf
    rw [hterm, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    unfold layerRightCharge
    push_cast
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [hleft, hright]
  have hcomm : (∏ i : Fin S.left.count, w.1 i ^ μ (Fin.castAdd S.right.count i)) *
      Complex.exp (- (layerLeftCharge S μ : ℂ) * D) *
      ((∏ j : Fin S.right.count, w.2.1 j ^ μ (Fin.natAdd S.left.count j)) *
        Complex.exp (- (layerRightCharge S μ : ℂ) * (q - D))) =
      ((∏ i : Fin S.left.count, w.1 i ^ μ (Fin.castAdd S.right.count i)) *
        (∏ j : Fin S.right.count, w.2.1 j ^ μ (Fin.natAdd S.left.count j))) *
      (Complex.exp (- (layerLeftCharge S μ : ℂ) * D) *
        Complex.exp (- (layerRightCharge S μ : ℂ) * (q - D))) := by ring
  rw [hcomm, ← Complex.exp_add]
  ring_nf

private theorem layerLeftCharge_pos_of_not_pure {S : LayerSpec} {μ : LayerFastIndex S}
    (hnp : ¬ chargePure S μ) : 1 ≤ layerLeftCharge S μ := by
  have hnot : ¬ (∀ i : Fin S.left.count, μ (Fin.castAdd S.right.count i) = 0) := by
    intro hall
    apply hnp
    exact Or.inl hall
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  have hpos : 0 < μ (Fin.castAdd S.right.count i) := Nat.pos_of_ne_zero hi
  have hw : 0 < S.left.weight i := S.left.positive i
  have h1 : 1 ≤ S.left.weight i * μ (Fin.castAdd S.right.count i) :=
    Nat.succ_le_of_lt (mul_pos hw hpos)
  unfold layerLeftCharge
  have hsum := Finset.single_le_sum (f := fun j => S.left.weight j * μ (Fin.castAdd S.right.count j))
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  exact le_trans h1 hsum

private theorem layerRightCharge_pos_of_not_pure {S : LayerSpec} {μ : LayerFastIndex S}
    (hnp : ¬ chargePure S μ) : 1 ≤ layerRightCharge S μ := by
  have hnot : ¬ (∀ i : Fin S.right.count, μ (Fin.natAdd S.left.count i) = 0) := by
    intro hall
    apply hnp
    exact Or.inr hall
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  have hpos : 0 < μ (Fin.natAdd S.left.count i) := Nat.pos_of_ne_zero hi
  have hw : 0 < S.right.weight i := S.right.positive i
  have h1 : 1 ≤ S.right.weight i * μ (Fin.natAdd S.left.count i) :=
    Nat.succ_le_of_lt (mul_pos hw hpos)
  unfold layerRightCharge
  have hsum := Finset.single_le_sum (f := fun j => S.right.weight j * μ (Fin.natAdd S.left.count j))
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  exact le_trans h1 hsum

private theorem norm_exp_profile_le {q D : ℂ} (hD0 : 0 ≤ D.re) (hD1 : D.re ≤ q.re)
    {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ‖Complex.exp (- (A : ℂ) * D - (B : ℂ) * (q - D))‖ ≤ ‖Complex.exp (-q)‖ := by
  rw [Complex.norm_exp, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (- (A : ℂ) * D - (B : ℂ) * (q - D)).re = - (A : ℝ) * D.re - (B : ℝ) * (q.re - D.re) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, neg_zero]
  have hqre : (-q).re = - q.re := by simp only [Complex.neg_re]
  rw [hre, hqre]
  have hA' : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB' : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hD' : 0 ≤ q.re - D.re := by linarith
  nlinarith

private lemma norm_fastMonomial_le {n : ℕ} (z : ComplexSpace n) (A : ℝ)
    (hz : ∀ i, ‖z i‖ ≤ A) (μ : Fin n → ℕ) :
    ‖fastMonomial z μ‖ ≤ A ^ additiveFastDegree μ := by
  dsimp [fastMonomial, additiveFastDegree]
  rw [norm_prod]
  calc
    ∏ i, ‖z i ^ μ i‖ = ∏ i, ‖z i‖ ^ μ i := by simp only [norm_pow]
    _ ≤ ∏ i : Fin n, A ^ μ i := by
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · exact pow_nonneg (norm_nonneg _) _
      · have : 0 ≤ ‖z i‖ := norm_nonneg _
        have := hz i
        gcongr
    _ = A ^ (∑ i, μ i) := by rw [← Finset.prod_pow_eq_pow_sum]

private lemma factorial_le_pow_of_lt {j J : ℕ} (hj : j < J) :
    (j.factorial : ℝ) ≤ ((J + 1 : ℝ)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < J := Nat.lt_of_succ_lt hj
    have ih' := ih hj'
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    push_cast
    have h1 : (j : ℝ) + 1 ≤ (J : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt hj')
    have h2 : 0 ≤ (j.factorial : ℝ) := by positivity
    have h3 : 0 ≤ (j : ℝ) + 1 := by positivity
    gcongr

private lemma geom_sum_half_le (J : ℕ) : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num)]
  have h1 : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J := by ring
  rw [h1]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  linarith

private lemma norm_inv_q_pow_factorial_le {q : ℂ} {J j : ℕ} {δ : ℝ}
    (hJ : ‖q⁻¹‖ * (J + 1) ≤ δ) (hj : j < J) :
    ‖q⁻¹‖ ^ j * (j.factorial : ℝ) ≤ δ ^ j := by
  calc
    ‖q⁻¹‖ ^ j * (j.factorial : ℝ) ≤ ‖q⁻¹‖ ^ j * ((J + 1 : ℝ) ^ j) := by
      have hj_le := factorial_le_pow_of_lt hj
      have hq_pos : 0 ≤ ‖q⁻¹‖ ^ j := by positivity
      nlinarith
    _ = (‖q⁻¹‖ * (J + 1 : ℝ)) ^ j := by rw [← mul_pow]
    _ ≤ δ ^ j := by
      have hq_pos : 0 ≤ ‖q⁻¹‖ * (J + 1 : ℝ) := by positivity
      gcongr

private lemma pow_succ_le_mul_pow {c C : ℝ} (hc : 0 ≤ c) (h : c ≤ C) (j : ℕ) :
    c ^ (j + 1) ≤ c * C ^ j := by
  rw [pow_succ]
  have : c ^ j ≤ C ^ j := by gcongr
  nlinarith

private lemma norm_inv_q_pow_factorial_C_geom_le {q : ℂ} {J j : ℕ} {C_g : ℝ}
    (hCg : 1 ≤ C_g) (hJ : ‖q⁻¹‖ * (J + 1) ≤ 1 / (2 * C_g)) (hj : j < J) :
    ‖q⁻¹‖ ^ j * (j.factorial : ℝ) * C_g ^ j ≤ (1 / 2 : ℝ) ^ j := by
  have hCg_pos : 0 < C_g := by linarith
  calc
    ‖q⁻¹‖ ^ j * (j.factorial : ℝ) * C_g ^ j = (‖q⁻¹‖ ^ j * (j.factorial : ℝ)) * C_g ^ j := by ring
    _ ≤ (1 / (2 * C_g)) ^ j * C_g ^ j := by
      have h1 := norm_inv_q_pow_factorial_le hJ hj
      have h2 : 0 ≤ C_g ^ j := by positivity
      nlinarith
    _ = ((1 / (2 * C_g)) * C_g) ^ j := by rw [← mul_pow]
    _ = (1 / 2 : ℝ) ^ j := by
      have : (1 / (2 * C_g)) * C_g = 1 / 2 := by
        have : C_g ≠ 0 := by linarith
        field_simp
      rw [this]

private lemma sum_inv_q_gevrey_le {q : ℂ} {J : ℕ} {C_g : ℝ}
    (hCg : 1 ≤ C_g) (hJ : ‖q⁻¹‖ * (J + 1) ≤ 1 / (2 * C_g)) :
    ∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j * (j.factorial : ℝ) * C_g ^ j ≤ 2 := by
  have hterm : ∀ j ∈ Finset.range J, ‖q⁻¹‖ ^ j * (j.factorial : ℝ) * C_g ^ j ≤ (1 / 2 : ℝ) ^ j := by
    intro j hj
    exact norm_inv_q_pow_factorial_C_geom_le hCg hJ (Finset.mem_range.mp hj)
  have hsum := Finset.sum_le_sum hterm
  exact hsum.trans (geom_sum_half_le J)

private lemma fastMonomial_append_left (S : LayerSpec) (u : ComplexSpace S.left.count)
    (v : ComplexSpace S.right.count) (m : Fin S.left.count → ℕ) (ν : Fin S.right.count → ℕ) :
    fastMonomial (Fin.append u v) (Fin.append m ν) =
      fastMonomial u m * fastMonomial v ν := by
  have heq := fastMonomial_append S u v (Fin.append m ν)
  rw [heq]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.append_left]
  · apply Finset.prod_congr rfl
    intro j _
    rw [Fin.append_right]

private lemma fastMonomial_append_right (S : LayerSpec) (u : ComplexSpace S.left.count)
    (v : ComplexSpace S.right.count) (ν : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    fastMonomial (Fin.append u v) (Fin.append ν n) =
      fastMonomial u ν * fastMonomial v n := by
  have heq := fastMonomial_append S u v (Fin.append ν n)
  rw [heq]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.append_left]
  · apply Finset.prod_congr rfl
    intro j _
    rw [Fin.append_right]

private def C_geom (S : LayerSpec) {R : LayerRectification S} (N : LayerFormalNormalization R) (K : ℕ) : ℝ :=
  1 + (∑ f : Fin S.left.count → Fin (K + 1), N.constant true (LayerTailRequest.left (fun i => (f i).val))) +
      (∑ g : Fin S.right.count → Fin (K + 1), N.constant true (LayerTailRequest.right (fun j => (g j).val)))

private lemma one_le_C_geom (S : LayerSpec) {R : LayerRectification S} (N : LayerFormalNormalization R) (K : ℕ) :
    1 ≤ C_geom S N K := by
  unfold C_geom
  have h1 : 0 ≤ ∑ f : Fin S.left.count → Fin (K + 1), N.constant true (LayerTailRequest.left (fun i => (f i).val)) :=
    Finset.sum_nonneg fun f _ => (N.constant_positive true _).le
  have h2 : 0 ≤ ∑ g : Fin S.right.count → Fin (K + 1), N.constant true (LayerTailRequest.right (fun j => (g j).val)) :=
    Finset.sum_nonneg fun g _ => (N.constant_positive true _).le
  linarith

private lemma constant_left_le_C_geom (S : LayerSpec) {R : LayerRectification S} (N : LayerFormalNormalization R) (K : ℕ)
    (f : Fin S.left.count → Fin (K + 1)) :
    N.constant true (LayerTailRequest.left (fun i => (f i).val)) ≤ C_geom S N K := by
  unfold C_geom
  have h1 : N.constant true (LayerTailRequest.left (fun i => (f i).val)) ≤
      ∑ f' : Fin S.left.count → Fin (K + 1), N.constant true (LayerTailRequest.left (fun i => (f' i).val)) :=
    Finset.single_le_sum (f := fun f' => N.constant true (LayerTailRequest.left (fun i => (f' i).val)))
      (fun f' _ => (N.constant_positive true _).le) (Finset.mem_univ f)
  have h2 : 0 ≤ ∑ g : Fin S.right.count → Fin (K + 1), N.constant true (LayerTailRequest.right (fun j => (g j).val)) :=
    Finset.sum_nonneg fun g _ => (N.constant_positive true _).le
  linarith

private lemma constant_right_le_C_geom (S : LayerSpec) {R : LayerRectification S} (N : LayerFormalNormalization R) (K : ℕ)
    (g : Fin S.right.count → Fin (K + 1)) :
    N.constant true (LayerTailRequest.right (fun j => (g j).val)) ≤ C_geom S N K := by
  unfold C_geom
  have h1 : 0 ≤ ∑ f : Fin S.left.count → Fin (K + 1), N.constant true (LayerTailRequest.left (fun i => (f i).val)) :=
    Finset.sum_nonneg fun f _ => (N.constant_positive true _).le
  have h2 : N.constant true (LayerTailRequest.right (fun j => (g j).val)) ≤
      ∑ g' : Fin S.right.count → Fin (K + 1), N.constant true (LayerTailRequest.right (fun j => (g' j).val)) :=
    Finset.single_le_sum (f := fun g' => N.constant true (LayerTailRequest.right (fun j => (g' j).val)))
      (fun g' _ => (N.constant_positive true _).le) (Finset.mem_univ g)
  linarith

private def C_base (S : LayerSpec) {R : LayerRectification S} (N : LayerFormalNormalization R)
    (B : LayerLibrarySize N) (K : ℕ) : ℝ :=
  (∑ f : Fin S.left.count → Fin (K + 1),
    max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
      N.constant true (LayerTailRequest.left (fun i => (f i).val))) +
  (∑ g : Fin S.right.count → Fin (K + 1),
    max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
      N.constant true (LayerTailRequest.right (fun j => (g j).val)))

private lemma C_base_nonneg (S : LayerSpec) {R : LayerRectification S} (N : LayerFormalNormalization R)
    (B : LayerLibrarySize N) (K : ℕ) : 0 ≤ C_base S N B K := by
  unfold C_base
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro f _
    apply mul_nonneg
    · positivity
    · exact (N.constant_positive true _).le
  · apply Finset.sum_nonneg
    intro g _
    apply mul_nonneg
    · positivity
    · exact (N.constant_positive true _).le

private def leftProj (S : LayerSpec) (K : ℕ) (μ : LayerFastIndex S) : Fin S.left.count → Fin (K + 1) :=
  fun i => if h : μ (Fin.castAdd S.right.count i) ≤ K then
    ⟨μ (Fin.castAdd S.right.count i), Nat.lt_succ_of_le h⟩
  else
    ⟨0, Nat.succ_pos K⟩

private def rightProj (S : LayerSpec) (K : ℕ) (μ : LayerFastIndex S) : Fin S.right.count → Fin (K + 1) :=
  fun j => if h : μ (Fin.natAdd S.left.count j) ≤ K then
    ⟨μ (Fin.natAdd S.left.count j), Nat.lt_succ_of_le h⟩
  else
    ⟨0, Nat.succ_pos K⟩

private lemma leftProj_val_of_le {S : LayerSpec} {K : ℕ} {μ : LayerFastIndex S}
    (hK : layerLeftCharge S μ ≤ K) (i : Fin S.left.count) :
    ((leftProj S K μ i).val : ℕ) = μ (Fin.castAdd S.right.count i) := by
  dsimp [leftProj]
  have hw : 1 ≤ S.left.weight i := S.left.positive i
  have h1 : μ (Fin.castAdd S.right.count i) ≤ S.left.weight i * μ (Fin.castAdd S.right.count i) := by
    calc
      μ (Fin.castAdd S.right.count i) = 1 * μ (Fin.castAdd S.right.count i) := by simp
      _ ≤ S.left.weight i * μ (Fin.castAdd S.right.count i) := Nat.mul_le_mul_right _ hw
  have hsum : S.left.weight i * μ (Fin.castAdd S.right.count i) ≤ layerLeftCharge S μ := by
    unfold layerLeftCharge
    exact Finset.single_le_sum (f := fun k => S.left.weight k * μ (Fin.castAdd S.right.count k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hle : μ (Fin.castAdd S.right.count i) ≤ K := h1.trans (hsum.trans hK)
  rw [dif_pos hle]

private lemma rightProj_val_of_le {S : LayerSpec} {K : ℕ} {μ : LayerFastIndex S}
    (hK : layerRightCharge S μ ≤ K) (j : Fin S.right.count) :
    ((rightProj S K μ j).val : ℕ) = μ (Fin.natAdd S.left.count j) := by
  dsimp [rightProj]
  have hw : 1 ≤ S.right.weight j := S.right.positive j
  have h1 : μ (Fin.natAdd S.left.count j) ≤ S.right.weight j * μ (Fin.natAdd S.left.count j) := by
    calc
      μ (Fin.natAdd S.left.count j) = 1 * μ (Fin.natAdd S.left.count j) := by simp
      _ ≤ S.right.weight j * μ (Fin.natAdd S.left.count j) := Nat.mul_le_mul_right _ hw
  have hsum : S.right.weight j * μ (Fin.natAdd S.left.count j) ≤ layerRightCharge S μ := by
    unfold layerRightCharge
    exact Finset.single_le_sum (f := fun k => S.right.weight k * μ (Fin.natAdd S.left.count k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hle : μ (Fin.natAdd S.left.count j) ≤ K := h1.trans (hsum.trans hK)
  rw [dif_pos hle]

private lemma append_leftProj_eq {S : LayerSpec} {K : ℕ} {μ : LayerFastIndex S}
    {f : Fin S.left.count → Fin (K + 1)} (hK : layerLeftCharge S μ ≤ K) (hf : leftProj S K μ = f) :
    Fin.append (fun i => (f i).val) (fun j => μ (Fin.natAdd S.left.count j)) = μ := by
  have hleft : (fun i => (f i).val) = fun i => μ (Fin.castAdd S.right.count i) := by
    funext i
    rw [← hf]
    exact (leftProj_val_of_le hK i)
  rw [hleft]
  exact Fin.append_castAdd_natAdd

private lemma append_rightProj_eq {S : LayerSpec} {K : ℕ} {μ : LayerFastIndex S}
    {g : Fin S.right.count → Fin (K + 1)} (hK : layerRightCharge S μ ≤ K) (hg : rightProj S K μ = g) :
    Fin.append (fun i => μ (Fin.castAdd S.right.count i)) (fun j => (g j).val) = μ := by
  have hright : (fun j => (g j).val) = fun j => μ (Fin.natAdd S.left.count j) := by
    funext j
    rw [← hg]
    exact (rightProj_val_of_le hK j)
  rw [hright]
  exact Fin.append_castAdd_natAdd

private lemma amp_le_fastRadius {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N) :
    B.amplitude ≤ N.fastRadius := by
  have hr := B.amplitude_room
  have hpos := B.amplitude_positive
  have h1 : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ min R.fastRadius N.fastRadius :=
    min_le_right _ _
  have h2 : min R.fastRadius N.fastRadius ≤ N.fastRadius :=
    min_le_right _ _
  linarith

private lemma norm_transform_fastMonomial_left_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) {K : ℕ}
    (w : LayerBoundedPoint S) (hw : w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius)
    (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (f : Fin S.left.count → Fin (K + 1)) (j : ℕ)
    (G : Finset (Fin S.right.count → ℕ)) :
    ∑ ν ∈ G, ‖N.transform j ((LayerTailRequest.left (fun i => (f i).val)).index ν) x *
      fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.left (fun i => (f i).val)).index ν)‖ ≤
    max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
      N.constant true (LayerTailRequest.left (fun i => (f i).val)) ^ (j + 1) * (j.factorial : ℝ) := by
  have h_amp_rad : B.amplitude ≤ N.fastRadius := amp_le_fastRadius B
  have h_w1_le : ∀ i, ‖w.1 i‖ ≤ max 1 B.amplitude := by
    intro i
    have h1 := norm_le_pi_norm w.1 i
    have h2 : ‖w.1‖ ≤ B.amplitude := hw.1.le
    have h3 : B.amplitude ≤ max 1 B.amplitude := le_max_right 1 B.amplitude
    linarith
  have h_w2_le : ∀ j, ‖w.2.1 j‖ ≤ N.fastRadius := by
    intro j
    have h1 := norm_le_pi_norm w.2.1 j
    have h2 : ‖w.2.1‖ ≤ B.amplitude := hw.2.1.le
    linarith
  have h_m_mono := norm_fastMonomial_le w.1 (max 1 B.amplitude) h_w1_le (fun i => (f i).val)
  have h_term : ∀ ν ∈ G,
      ‖N.transform j ((LayerTailRequest.left (fun i => (f i).val)).index ν) x *
        fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.left (fun i => (f i).val)).index ν)‖ ≤
      max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
        (N.majorant true (LayerTailRequest.left (fun i => (f i).val)) j ν *
          N.fastRadius ^ additiveFastDegree ν) := by
    intro ν _
    have h_split : fastMonomial (Fin.append w.1 w.2.1)
        ((LayerTailRequest.left (fun i => (f i).val)).index ν) =
        fastMonomial w.1 (fun i => (f i).val) * fastMonomial w.2.1 ν :=
      fastMonomial_append_left S w.1 w.2.1 (fun i => (f i).val) ν
    have h_trans := N.majorizes true (LayerTailRequest.left (fun i => (f i).val)) j ν x hx
    simp only [ite_true] at h_trans
    have h_ν_mono := norm_fastMonomial_le w.2.1 N.fastRadius h_w2_le ν
    have h_pos_rad : 0 ≤ N.fastRadius ^ additiveFastDegree ν := pow_nonneg N.fast_positive.le _
    calc
      ‖N.transform j ((LayerTailRequest.left (fun i => (f i).val)).index ν) x *
          fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.left (fun i => (f i).val)).index ν)‖ =
        ‖N.transform j ((LayerTailRequest.left (fun i => (f i).val)).index ν) x‖ *
          (‖fastMonomial w.1 (fun i => (f i).val)‖ * ‖fastMonomial w.2.1 ν‖) := by
        rw [norm_mul, h_split, norm_mul]
      _ ≤ N.majorant true (LayerTailRequest.left (fun i => (f i).val)) j ν *
          (max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
            N.fastRadius ^ additiveFastDegree ν) := by
        have h_pos_maj : 0 ≤ N.majorant true (LayerTailRequest.left (fun i => (f i).val)) j ν :=
          N.majorant_nonnegative true _ _ _
        gcongr
      _ = max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
          (N.majorant true (LayerTailRequest.left (fun i => (f i).val)) j ν *
            N.fastRadius ^ additiveFastDegree ν) := by ring
  have h_sum_le : ∑ ν ∈ G, ‖N.transform j ((LayerTailRequest.left (fun i => (f i).val)).index ν) x *
      fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.left (fun i => (f i).val)).index ν)‖ ≤
      ∑ ν ∈ G, (max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
        (N.majorant true (LayerTailRequest.left (fun i => (f i).val)) j ν *
          N.fastRadius ^ additiveFastDegree ν)) :=
    Finset.sum_le_sum h_term
  rw [← Finset.mul_sum] at h_sum_le
  have h_all_nonneg : ∀ ν, 0 ≤ N.majorant true (LayerTailRequest.left (fun i => (f i).val)) j ν *
      N.fastRadius ^ additiveFastDegree ν := by
    intro ν
    have h1 := N.majorant_nonnegative true (LayerTailRequest.left (fun i => (f i).val)) j ν
    have h2 : 0 ≤ N.fastRadius ^ additiveFastDegree ν := pow_nonneg N.fast_positive.le _
    exact mul_nonneg h1 h2
  have h_sum_le_tsum : ∑ ν ∈ G, (N.majorant true (LayerTailRequest.left (fun i => (f i).val)) j ν *
      N.fastRadius ^ additiveFastDegree ν) ≤
      ∑' ν, (N.majorant true (LayerTailRequest.left (fun i => (f i).val)) j ν *
        N.fastRadius ^ additiveFastDegree ν) :=
    (isLUB_hasSum h_all_nonneg (N.summable true (LayerTailRequest.left (fun i => (f i).val)) j).hasSum).1 ⟨G, rfl⟩
  have h_gevrey := N.gevrey true (LayerTailRequest.left (fun i => (f i).val)) j
  have h_inner_le : ∑ ν ∈ G, (N.majorant true (LayerTailRequest.left (fun i => (f i).val)) j ν *
      N.fastRadius ^ additiveFastDegree ν) ≤
      N.constant true (LayerTailRequest.left (fun i => (f i).val)) ^ (j + 1) * (j.factorial : ℝ) :=
    h_sum_le_tsum.trans h_gevrey
  calc
    ∑ ν ∈ G, ‖N.transform j ((LayerTailRequest.left (fun i => (f i).val)).index ν) x *
      fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.left (fun i => (f i).val)).index ν)‖ ≤
      max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
        ∑ ν ∈ G, (N.majorant true (LayerTailRequest.left (fun i => (f i).val)) j ν *
          N.fastRadius ^ additiveFastDegree ν) := h_sum_le
    _ ≤ max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
        (N.constant true (LayerTailRequest.left (fun i => (f i).val)) ^ (j + 1) * (j.factorial : ℝ)) := by
      gcongr
    _ = max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
        N.constant true (LayerTailRequest.left (fun i => (f i).val)) ^ (j + 1) * (j.factorial : ℝ) := by ring

private lemma norm_transform_fastMonomial_right_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) {K : ℕ}
    (w : LayerBoundedPoint S) (hw : w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius)
    (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (g : Fin S.right.count → Fin (K + 1)) (j : ℕ)
    (G : Finset (Fin S.left.count → ℕ)) :
    ∑ ν ∈ G, ‖N.transform j ((LayerTailRequest.right (fun j => (g j).val)).index ν) x *
      fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.right (fun j => (g j).val)).index ν)‖ ≤
    max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
      N.constant true (LayerTailRequest.right (fun j => (g j).val)) ^ (j + 1) * (j.factorial : ℝ) := by
  have h_amp_rad : B.amplitude ≤ N.fastRadius := amp_le_fastRadius B
  have h_w1_le : ∀ i, ‖w.1 i‖ ≤ N.fastRadius := by
    intro i
    have h1 := norm_le_pi_norm w.1 i
    have h2 : ‖w.1‖ ≤ B.amplitude := hw.1.le
    linarith
  have h_w2_le : ∀ j, ‖w.2.1 j‖ ≤ max 1 B.amplitude := by
    intro j
    have h1 := norm_le_pi_norm w.2.1 j
    have h2 : ‖w.2.1‖ ≤ B.amplitude := hw.2.1.le
    have h3 : B.amplitude ≤ max 1 B.amplitude := le_max_right 1 B.amplitude
    linarith
  have h_n_mono := norm_fastMonomial_le w.2.1 (max 1 B.amplitude) h_w2_le (fun j => (g j).val)
  have h_term : ∀ ν ∈ G,
      ‖N.transform j ((LayerTailRequest.right (fun j => (g j).val)).index ν) x *
        fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.right (fun j => (g j).val)).index ν)‖ ≤
      max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
        (N.majorant true (LayerTailRequest.right (fun j => (g j).val)) j ν *
          N.fastRadius ^ additiveFastDegree ν) := by
    intro ν _
    have h_split : fastMonomial (Fin.append w.1 w.2.1)
        ((LayerTailRequest.right (fun j => (g j).val)).index ν) =
        fastMonomial w.1 ν * fastMonomial w.2.1 (fun j => (g j).val) :=
      fastMonomial_append_right S w.1 w.2.1 ν (fun j => (g j).val)
    have h_trans := N.majorizes true (LayerTailRequest.right (fun j => (g j).val)) j ν x hx
    simp only [ite_true] at h_trans
    have h_ν_mono := norm_fastMonomial_le w.1 N.fastRadius h_w1_le ν
    have h_pos_rad : 0 ≤ N.fastRadius ^ additiveFastDegree ν := pow_nonneg N.fast_positive.le _
    calc
      ‖N.transform j ((LayerTailRequest.right (fun j => (g j).val)).index ν) x *
          fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.right (fun j => (g j).val)).index ν)‖ =
        ‖N.transform j ((LayerTailRequest.right (fun j => (g j).val)).index ν) x‖ *
          (‖fastMonomial w.1 ν‖ * ‖fastMonomial w.2.1 (fun j => (g j).val)‖) := by
        rw [norm_mul, h_split, norm_mul]
      _ ≤ N.majorant true (LayerTailRequest.right (fun j => (g j).val)) j ν *
          (N.fastRadius ^ additiveFastDegree ν *
            max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val)) := by
        have h_pos_maj : 0 ≤ N.majorant true (LayerTailRequest.right (fun j => (g j).val)) j ν :=
          N.majorant_nonnegative true _ _ _
        gcongr
      _ = max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
          (N.majorant true (LayerTailRequest.right (fun j => (g j).val)) j ν *
            N.fastRadius ^ additiveFastDegree ν) := by ring
  have h_sum_le : ∑ ν ∈ G, ‖N.transform j ((LayerTailRequest.right (fun j => (g j).val)).index ν) x *
      fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.right (fun j => (g j).val)).index ν)‖ ≤
      ∑ ν ∈ G, (max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
        (N.majorant true (LayerTailRequest.right (fun j => (g j).val)) j ν *
          N.fastRadius ^ additiveFastDegree ν)) :=
    Finset.sum_le_sum h_term
  rw [← Finset.mul_sum] at h_sum_le
  have h_all_nonneg : ∀ ν, 0 ≤ N.majorant true (LayerTailRequest.right (fun j => (g j).val)) j ν *
      N.fastRadius ^ additiveFastDegree ν := by
    intro ν
    have h1 := N.majorant_nonnegative true (LayerTailRequest.right (fun j => (g j).val)) j ν
    have h2 : 0 ≤ N.fastRadius ^ additiveFastDegree ν := pow_nonneg N.fast_positive.le _
    exact mul_nonneg h1 h2
  have h_sum_le_tsum : ∑ ν ∈ G, (N.majorant true (LayerTailRequest.right (fun j => (g j).val)) j ν *
      N.fastRadius ^ additiveFastDegree ν) ≤
      ∑' ν, (N.majorant true (LayerTailRequest.right (fun j => (g j).val)) j ν *
        N.fastRadius ^ additiveFastDegree ν) :=
    (isLUB_hasSum h_all_nonneg (N.summable true (LayerTailRequest.right (fun j => (g j).val)) j).hasSum).1 ⟨G, rfl⟩
  have h_gevrey := N.gevrey true (LayerTailRequest.right (fun j => (g j).val)) j
  have h_inner_le : ∑ ν ∈ G, (N.majorant true (LayerTailRequest.right (fun j => (g j).val)) j ν *
      N.fastRadius ^ additiveFastDegree ν) ≤
      N.constant true (LayerTailRequest.right (fun j => (g j).val)) ^ (j + 1) * (j.factorial : ℝ) :=
    h_sum_le_tsum.trans h_gevrey
  calc
    ∑ ν ∈ G, ‖N.transform j ((LayerTailRequest.right (fun j => (g j).val)).index ν) x *
      fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.right (fun j => (g j).val)).index ν)‖ ≤
      max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
        ∑ ν ∈ G, (N.majorant true (LayerTailRequest.right (fun j => (g j).val)) j ν *
          N.fastRadius ^ additiveFastDegree ν) := h_sum_le
    _ ≤ max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
        (N.constant true (LayerTailRequest.right (fun j => (g j).val)) ^ (j + 1) * (j.factorial : ℝ)) := by
      gcongr
    _ = max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
        N.constant true (LayerTailRequest.right (fun j => (g j).val)) ^ (j + 1) * (j.factorial : ℝ) := by ring

private lemma sum_norm_mixed_monomial_le
    {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
    (B : LayerLibrarySize N) (K : ℕ)
    (q D : ℂ) (hD0 : 0 ≤ D.re) (hD1 : D.re ≤ q.re)
    (w : LayerBoundedPoint S) (hw : w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius)
    (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (j : ℕ) (F : Finset (LayerFastIndex S)) :
    ∑ μ ∈ F, ‖if chargeRetained S K μ ∧ ¬chargePure S μ then
      N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ ≤
    C_base S N B K * C_geom S N K ^ j * (j.factorial : ℝ) * ‖Complex.exp (-q)‖ := by
  let F1 := F.filter (fun μ => chargeRetained S K μ ∧ ¬chargePure S μ)
  have hF1 : ∑ μ ∈ F, ‖if chargeRetained S K μ ∧ ¬chargePure S μ then
      N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ =
      ∑ μ ∈ F1, ‖N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun μ => chargeRetained S K μ ∧ ¬chargePure S μ)]
    have hzero : ∑ μ ∈ F.filter (fun μ => ¬(chargeRetained S K μ ∧ ¬chargePure S μ)),
        ‖if chargeRetained S K μ ∧ ¬chargePure S μ then
          N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ = 0 := by
      apply Finset.sum_eq_zero
      intro μ hμ
      simp only [Finset.mem_filter] at hμ
      rw [if_neg hμ.2, norm_zero]
    have hone : ∑ μ ∈ F.filter (fun μ => chargeRetained S K μ ∧ ¬chargePure S μ),
        ‖if chargeRetained S K μ ∧ ¬chargePure S μ then
          N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ =
        ∑ μ ∈ F1, ‖N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ‖ := by
      apply Finset.sum_congr rfl
      intro μ hμ
      simp only [Finset.mem_filter] at hμ
      rw [if_pos hμ.2]
    rw [hzero, hone, add_zero]
  rw [hF1]
  have h_term_exp : ∀ μ ∈ F1,
      ‖N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ‖ ≤
      ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖ * ‖Complex.exp (-q)‖ := by
    intro μ hμ
    have hμ' := Finset.mem_filter.mp hμ
    have hA := layerLeftCharge_pos_of_not_pure hμ'.2.2
    have hB := layerRightCharge_pos_of_not_pure hμ'.2.2
    have h_prof := fastMonomial_layerFastProfile S q D w μ
    rw [h_prof]
    have h_assoc : N.transform j μ x * (fastMonomial (Fin.append w.1 w.2.1) μ *
        Complex.exp (- ↑(layerLeftCharge S μ) * D - ↑(layerRightCharge S μ) * (q - D))) =
        (N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ) *
        Complex.exp (- ↑(layerLeftCharge S μ) * D - ↑(layerRightCharge S μ) * (q - D)) := by ring
    rw [h_assoc, norm_mul]
    have h_exp := norm_exp_profile_le hD0 hD1 hA hB
    gcongr
  have h_sum_exp : ∑ μ ∈ F1, ‖N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ‖ ≤
      ∑ μ ∈ F1, (‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖ * ‖Complex.exp (-q)‖) :=
    Finset.sum_le_sum h_term_exp
  rw [← Finset.sum_mul] at h_sum_exp
  refine h_sum_exp.trans ?_
  have h_pos_exp : 0 ≤ ‖Complex.exp (-q)‖ := norm_nonneg _
  have h_bound : (∑ μ ∈ F1, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) ≤
      C_base S N B K * C_geom S N K ^ j * (j.factorial : ℝ) := by
    let FL := F1.filter (fun μ => layerLeftCharge S μ ≤ K)
    let FR := F1.filter (fun μ => ¬(layerLeftCharge S μ ≤ K))
    have h_split : ∑ μ ∈ F1, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖ =
        (∑ μ ∈ FL, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) +
        (∑ μ ∈ FR, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) :=
      (Finset.sum_filter_add_sum_filter_not F1 (fun μ => layerLeftCharge S μ ≤ K) _).symm
    rw [h_split]
    have h_left_fib : (∑ μ ∈ FL, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) =
        ∑ f : Fin S.left.count → Fin (K + 1),
          ∑ μ ∈ FL.filter (fun μ => leftProj S K μ = f),
            ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖ :=
      (Finset.sum_fiberwise_of_maps_to (fun μ _ => Finset.mem_univ (leftProj S K μ)) _).symm
    have h_right_fib : (∑ μ ∈ FR, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) =
        ∑ g : Fin S.right.count → Fin (K + 1),
          ∑ μ ∈ FR.filter (fun μ => rightProj S K μ = g),
            ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖ :=
      (Finset.sum_fiberwise_of_maps_to (fun μ _ => Finset.mem_univ (rightProj S K μ)) _).symm
    rw [h_left_fib, h_right_fib]
    have h_left_term : ∀ f : Fin S.left.count → Fin (K + 1),
        (∑ μ ∈ FL.filter (fun μ => leftProj S K μ = f),
          ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) ≤
        max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
          N.constant true (LayerTailRequest.left (fun i => (f i).val)) *
          (C_geom S N K ^ j * (j.factorial : ℝ)) := by
      intro f
      let Sf := FL.filter (fun μ => leftProj S K μ = f)
      let πR : LayerFastIndex S → (Fin S.right.count → ℕ) :=
        fun μ j => μ (Fin.natAdd S.left.count j)
      have h_inj : Set.InjOn πR Sf := by
        intro μ1 h1 μ2 h2 heq
        have h1' := Finset.mem_filter.mp h1
        have h2' := Finset.mem_filter.mp h2
        have hFL1 := Finset.mem_filter.mp h1'.1
        have hFL2 := Finset.mem_filter.mp h2'.1
        have heq1 := append_leftProj_eq hFL1.2 h1'.2
        have heq2 := append_leftProj_eq hFL2.2 h2'.2
        rw [← heq1, ← heq2]
        congr 1
      have h_img := Finset.sum_image (f := fun ν =>
        ‖N.transform j ((LayerTailRequest.left (fun i => (f i).val)).index ν) x *
          fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.left (fun i => (f i).val)).index ν)‖)
        h_inj
      have h_eq_img : (∑ μ ∈ Sf, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) =
          ∑ ν ∈ Sf.image πR, ‖N.transform j ((LayerTailRequest.left (fun i => (f i).val)).index ν) x *
            fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.left (fun i => (f i).val)).index ν)‖ := by
        have h_step : (∑ μ ∈ Sf, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) =
            ∑ μ ∈ Sf, ‖N.transform j ((LayerTailRequest.left (fun i => (f i).val)).index (πR μ)) x *
              fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.left (fun i => (f i).val)).index (πR μ))‖ := by
          apply Finset.sum_congr rfl
          intro μ hμ
          have hμ' := Finset.mem_filter.mp hμ
          have hFL := Finset.mem_filter.mp hμ'.1
          have heq_idx : (LayerTailRequest.left (fun i => (f i).val)).index (πR μ) = μ :=
            append_leftProj_eq hFL.2 hμ'.2
          congr 2
          · congr 1; exact heq_idx.symm
          · congr 1; exact heq_idx.symm
        exact h_step.trans h_img.symm
      rw [h_eq_img]
      have h_bound_left := norm_transform_fastMonomial_left_le B w hw x hx f j (Sf.image πR)
      have h_pow := pow_succ_le_mul_pow (N.constant_positive true _).le
        (constant_left_le_C_geom S N K f) j
      calc
        ∑ ν ∈ Sf.image πR, ‖N.transform j ((LayerTailRequest.left (fun i => (f i).val)).index ν) x *
          fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.left (fun i => (f i).val)).index ν)‖ ≤
          max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
            N.constant true (LayerTailRequest.left (fun i => (f i).val)) ^ (j + 1) * (j.factorial : ℝ) :=
          h_bound_left
        _ ≤ max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
            (N.constant true (LayerTailRequest.left (fun i => (f i).val)) * C_geom S N K ^ j) *
            (j.factorial : ℝ) := by
          have h_m_pos : 0 ≤ max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) := by positivity
          have h_j_pos : 0 ≤ (j.factorial : ℝ) := by positivity
          gcongr
        _ = max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
            N.constant true (LayerTailRequest.left (fun i => (f i).val)) *
            (C_geom S N K ^ j * (j.factorial : ℝ)) := by ring
    have h_right_term : ∀ g : Fin S.right.count → Fin (K + 1),
        (∑ μ ∈ FR.filter (fun μ => rightProj S K μ = g),
          ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) ≤
        max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
          N.constant true (LayerTailRequest.right (fun j => (g j).val)) *
          (C_geom S N K ^ j * (j.factorial : ℝ)) := by
      intro g
      let Sg := FR.filter (fun μ => rightProj S K μ = g)
      let πL : LayerFastIndex S → (Fin S.left.count → ℕ) :=
        fun μ i => μ (Fin.castAdd S.right.count i)
      have h_inj : Set.InjOn πL Sg := by
        intro μ1 h1 μ2 h2 heq
        have h1' := Finset.mem_filter.mp h1
        have h2' := Finset.mem_filter.mp h2
        have hFR1 := Finset.mem_filter.mp h1'.1
        have hFR2 := Finset.mem_filter.mp h2'.1
        have hF1_1 := Finset.mem_filter.mp hFR1.1
        have hF1_2 := Finset.mem_filter.mp hFR2.1
        have hK1 : layerRightCharge S μ1 ≤ K := by
          cases hF1_1.2.1 with
          | inl hl => exact False.elim (hFR1.2 hl)
          | inr hr => exact hr
        have hK2 : layerRightCharge S μ2 ≤ K := by
          cases hF1_2.2.1 with
          | inl hl => exact False.elim (hFR2.2 hl)
          | inr hr => exact hr
        have heq1 := append_rightProj_eq hK1 h1'.2
        have heq2 := append_rightProj_eq hK2 h2'.2
        rw [← heq1, ← heq2]
        congr 1
      have h_img := Finset.sum_image (f := fun ν =>
        ‖N.transform j ((LayerTailRequest.right (fun j => (g j).val)).index ν) x *
          fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.right (fun j => (g j).val)).index ν)‖)
        h_inj
      have h_eq_img : (∑ μ ∈ Sg, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) =
          ∑ ν ∈ Sg.image πL, ‖N.transform j ((LayerTailRequest.right (fun j => (g j).val)).index ν) x *
            fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.right (fun j => (g j).val)).index ν)‖ := by
        have h_step : (∑ μ ∈ Sg, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) =
            ∑ μ ∈ Sg, ‖N.transform j ((LayerTailRequest.right (fun j => (g j).val)).index (πL μ)) x *
              fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.right (fun j => (g j).val)).index (πL μ))‖ := by
          apply Finset.sum_congr rfl
          intro μ hμ
          have hμ' := Finset.mem_filter.mp hμ
          have hFR := Finset.mem_filter.mp hμ'.1
          have hF1 := Finset.mem_filter.mp hFR.1
          have hK : layerRightCharge S μ ≤ K := by
            cases hF1.2.1 with
            | inl hl => exact False.elim (hFR.2 hl)
            | inr hr => exact hr
          have heq_idx : (LayerTailRequest.right (fun j => (g j).val)).index (πL μ) = μ :=
            append_rightProj_eq hK hμ'.2
          congr 2
          · congr 1; exact heq_idx.symm
          · congr 1; exact heq_idx.symm
        exact h_step.trans h_img.symm
      rw [h_eq_img]
      have h_bound_right := norm_transform_fastMonomial_right_le B w hw x hx g j (Sg.image πL)
      have h_pow := pow_succ_le_mul_pow (N.constant_positive true _).le
        (constant_right_le_C_geom S N K g) j
      calc
        ∑ ν ∈ Sg.image πL, ‖N.transform j ((LayerTailRequest.right (fun j => (g j).val)).index ν) x *
          fastMonomial (Fin.append w.1 w.2.1) ((LayerTailRequest.right (fun j => (g j).val)).index ν)‖ ≤
          max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
            N.constant true (LayerTailRequest.right (fun j => (g j).val)) ^ (j + 1) * (j.factorial : ℝ) :=
          h_bound_right
        _ ≤ max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
            (N.constant true (LayerTailRequest.right (fun j => (g j).val)) * C_geom S N K ^ j) *
            (j.factorial : ℝ) := by
          have h_m_pos : 0 ≤ max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) := by positivity
          have h_j_pos : 0 ≤ (j.factorial : ℝ) := by positivity
          gcongr
        _ = max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
            N.constant true (LayerTailRequest.right (fun j => (g j).val)) *
            (C_geom S N K ^ j * (j.factorial : ℝ)) := by ring
    have h_sum_left : (∑ f : Fin S.left.count → Fin (K + 1),
        ∑ μ ∈ FL.filter (fun μ => leftProj S K μ = f),
          ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) ≤
        (∑ f : Fin S.left.count → Fin (K + 1),
          max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
            N.constant true (LayerTailRequest.left (fun i => (f i).val))) *
          (C_geom S N K ^ j * (j.factorial : ℝ)) := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun f _ => h_left_term f)
      rw [← Finset.sum_mul] at h
      exact h
    have h_sum_right : (∑ g : Fin S.right.count → Fin (K + 1),
        ∑ μ ∈ FR.filter (fun μ => rightProj S K μ = g),
          ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) ≤
        (∑ g : Fin S.right.count → Fin (K + 1),
          max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
            N.constant true (LayerTailRequest.right (fun j => (g j).val))) *
          (C_geom S N K ^ j * (j.factorial : ℝ)) := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => h_right_term g)
      rw [← Finset.sum_mul] at h
      exact h
    calc
      (∑ f : Fin S.left.count → Fin (K + 1),
        ∑ μ ∈ FL.filter (fun μ => leftProj S K μ = f),
          ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) +
      (∑ g : Fin S.right.count → Fin (K + 1),
        ∑ μ ∈ FR.filter (fun μ => rightProj S K μ = g),
          ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) ≤
        (∑ f : Fin S.left.count → Fin (K + 1),
          max 1 B.amplitude ^ additiveFastDegree (fun i => (f i).val) *
            N.constant true (LayerTailRequest.left (fun i => (f i).val))) *
          (C_geom S N K ^ j * (j.factorial : ℝ)) +
        (∑ g : Fin S.right.count → Fin (K + 1),
          max 1 B.amplitude ^ additiveFastDegree (fun j => (g j).val) *
            N.constant true (LayerTailRequest.right (fun j => (g j).val))) *
          (C_geom S N K ^ j * (j.factorial : ℝ)) := add_le_add h_sum_left h_sum_right
      _ = C_base S N B K * (C_geom S N K ^ j * (j.factorial : ℝ)) := by
        unfold C_base
        ring
      _ = C_base S N B K * C_geom S N K ^ j * (j.factorial : ℝ) := by ring
  calc
    (∑ μ ∈ F1, ‖N.transform j μ x * fastMonomial (Fin.append w.1 w.2.1) μ‖) * ‖Complex.exp (-q)‖ ≤
      (C_base S N B K * C_geom S N K ^ j * (j.factorial : ℝ)) * ‖Complex.exp (-q)‖ := by
      gcongr
    _ = C_base S N B K * C_geom S N K ^ j * (j.factorial : ℝ) * ‖Complex.exp (-q)‖ := by ring
/-- On the layer trajectory the mixed retained monomials of the reduced transform carry the layer exponential, uniformly in the slow order for inverse clocks of size proportional to the inverse order. -/
theorem chargeMixedTransform_profile_le {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N) (K : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ (q D : ℂ), 0 ≤ D.re → D.re ≤ q.re →
      ∀ w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius,
      ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
        (4 * N.stateRadius) (4 * N.parameterRadius),
      ∀ J : ℕ, ‖q⁻¹‖ * (J + 1) ≤ δ →
        ‖chargeMixedTransform N K J x (layerFastProfile S q D w) q⁻¹‖ ≤ C * ‖Complex.exp (-q)‖ := by
  let C_g := C_geom S N K
  let δ := 1 / (2 * C_g)
  let C := 2 * C_base S N B K
  have hCg : 1 ≤ C_g := one_le_C_geom S N K
  have hCg_pos : 0 < C_g := by linarith
  have hδ : 0 < δ := by positivity
  refine ⟨δ, C, hδ, ?_⟩
  intro q D hD0 hD1 w hw x hx J hJ
  unfold chargeMixedTransform
  calc
    ‖∑ j ∈ Finset.range J, (q⁻¹) ^ j * ∑' μ : LayerFastIndex S,
        if chargeRetained S K μ ∧ ¬chargePure S μ then
          N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ ≤
      ∑ j ∈ Finset.range J, ‖(q⁻¹) ^ j * ∑' μ : LayerFastIndex S,
        if chargeRetained S K μ ∧ ¬chargePure S μ then
          N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j * ‖∑' μ : LayerFastIndex S,
        if chargeRetained S K μ ∧ ¬chargePure S μ then
          N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ := by
      simp only [norm_mul, norm_pow]
    _ ≤ ∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j * (C_base S N B K * C_g ^ j * (j.factorial : ℝ) * ‖Complex.exp (-q)‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hF_bound : ∀ F : Finset (LayerFastIndex S),
          ∑ μ ∈ F, ‖if chargeRetained S K μ ∧ ¬chargePure S μ then
            N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ ≤
          C_base S N B K * C_g ^ j * (j.factorial : ℝ) * ‖Complex.exp (-q)‖ :=
        fun F => sum_norm_mixed_monomial_le B K q D hD0 hD1 w hw x hx j F
      have hsum_norm : Summable (fun μ => ‖if chargeRetained S K μ ∧ ¬chargePure S μ then
          N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖) :=
        summable_of_sum_le (fun _ => norm_nonneg _) hF_bound
      have h_norm_le := norm_tsum_le_tsum_norm hsum_norm
      have h_tsum_le : (∑' μ, ‖if chargeRetained S K μ ∧ ¬chargePure S μ then
          N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖) ≤
          C_base S N B K * C_g ^ j * (j.factorial : ℝ) * ‖Complex.exp (-q)‖ :=
        Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hF_bound
      have h_total := h_norm_le.trans h_tsum_le
      have h_pow_pos : 0 ≤ ‖q⁻¹‖ ^ j := by positivity
      exact mul_le_mul_of_nonneg_left h_total h_pow_pos
    _ = (C_base S N B K * ‖Complex.exp (-q)‖) * ∑ j ∈ Finset.range J, ‖q⁻¹‖ ^ j * (j.factorial : ℝ) * C_g ^ j := by
      have : ∀ j, ‖q⁻¹‖ ^ j * (C_base S N B K * C_g ^ j * (j.factorial : ℝ) * ‖Complex.exp (-q)‖) =
          (C_base S N B K * ‖Complex.exp (-q)‖) * (‖q⁻¹‖ ^ j * (j.factorial : ℝ) * C_g ^ j) := fun j => by ring
      simp_rw [this, ← Finset.mul_sum]
    _ ≤ (C_base S N B K * ‖Complex.exp (-q)‖) * 2 := by
      have h_sum_gevrey := sum_inv_q_gevrey_le hCg hJ
      have h_pos_base : 0 ≤ C_base S N B K := C_base_nonneg S N B K
      have h_pos_exp : 0 ≤ ‖Complex.exp (-q)‖ := norm_nonneg _
      have h_pos_prod : 0 ≤ C_base S N B K * ‖Complex.exp (-q)‖ := mul_nonneg h_pos_base h_pos_exp
      exact mul_le_mul_of_nonneg_left h_sum_gevrey h_pos_prod
    _ = C * ‖Complex.exp (-q)‖ := by ring

end Hilbert16.OneRateLayers
