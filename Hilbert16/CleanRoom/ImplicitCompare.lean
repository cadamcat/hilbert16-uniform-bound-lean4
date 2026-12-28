import Hilbert16.ImplicitRoots.FaaDiBruno
import Hilbert16.ImplicitRoots.ImplicitBounds
import Hilbert16.ImplicitRoots.RealJets
/-! # Derivatives of implicit graphs at one point

The derivatives of an implicit graph at a point are fixed by the
derivatives of its field at the graph point, through the differentiated
equation. So bounds and comparisons hold point by point: two implicit
graphs with the same linear parts, whose fields have close derivatives at
their graph points, have close derivatives at that point. Nothing is
assumed away from the point, which lets the comparison run on the frozen
slices of the replay, where the slot comparisons are known.
Source: `04-calculus.tex:675–687,943–953`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.ImplicitRoots

variable {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The bound sequence for differences of the derivatives of two implicit
graphs. -/
def diffSeq (M K a b β : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (diffSeq M K a b β k)
      (K * (Fintype.card (OrderedFinpartition (k + 1)) : ℝ) * (a + b * β + 1) ^ (k + 1) *
        (1 + M * ((k : ℝ) + 1) * b * diffSeq M K a b β k + K * b * M))

theorem diffSeq_nonneg (M K a b β : ℝ) : ∀ k, 0 ≤ diffSeq M K a b β k
  | 0 => le_rfl
  | k + 1 => (diffSeq_nonneg M K a b β k).trans (le_max_left _ _)

theorem diffSeq_mono (M K a b β : ℝ) : Monotone (diffSeq M K a b β) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

/-- Two lower blocks with the same linear parts differ by the unknown
derivatives only. -/
theorem lowerBlock_sub_norm_le (A : E →L[ℝ] W) (B : X →L[ℝ] W) (v₁ v₂ : E → X) (k : ℕ) (y : E)
    {b δ : ℝ} (hb : ‖B‖ ≤ b) (hδ0 : 0 ≤ δ)
    (hδ : ∀ j, 1 ≤ j → j < k → ‖iteratedFDeriv ℝ j v₁ y - iteratedFDeriv ℝ j v₂ y‖ ≤ δ)
    {j : ℕ} (hj : 1 ≤ j) (m' : Fin j → E) :
    ‖lowerBlock A B v₁ k y j m' - lowerBlock A B v₂ k y j m'‖ ≤ b * δ * ∏ r, ‖m' r‖ := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  unfold lowerBlock
  rw [add_sub_add_left_eq_sub]
  by_cases h : j < k
  · rw [if_pos h, if_pos h, ← map_sub]
    calc ‖B (iteratedFDeriv ℝ j v₁ y m' - iteratedFDeriv ℝ j v₂ y m')‖
        ≤ ‖B‖ * ‖iteratedFDeriv ℝ j v₁ y m' - iteratedFDeriv ℝ j v₂ y m'‖ := B.le_opNorm _
      _ ≤ b * (δ * ∏ r, ‖m' r‖) := by
          gcongr
          rw [← ContinuousMultilinearMap.sub_apply]
          exact ((iteratedFDeriv ℝ j v₁ y - iteratedFDeriv ℝ j v₂ y).le_opNorm m').trans
            (mul_le_mul_of_nonneg_right (hδ j hj h) (by positivity))
      _ = b * δ * ∏ r, ‖m' r‖ := by ring
  · rw [if_neg h, if_neg h, sub_self, norm_zero]
    positivity

/-- A product of block bounds with one block replaced by a difference. -/
theorem prod_ite_blocks_le {k : ℕ} (c : OrderedFinpartition k) (m : Fin k → E)
    (g₁ g₂ : Fin c.length → W) (i₀ : Fin c.length) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hg : ∀ i, max ‖g₁ i‖ ‖g₂ i‖ ≤ γ * ∏ r, ‖m (c.emb i r)‖)
    (hx : ‖g₁ i₀ - g₂ i₀‖ ≤ δ * ∏ r, ‖m (c.emb i₀ r)‖) :
    ∏ j, (if j = i₀ then ‖g₁ i₀ - g₂ i₀‖ else max ‖g₁ j‖ ‖g₂ j‖) ≤
      δ * (γ + 1) ^ k * ∏ j, ‖m j‖ := by
  classical
  calc ∏ j, (if j = i₀ then ‖g₁ i₀ - g₂ i₀‖ else max ‖g₁ j‖ ‖g₂ j‖)
      ≤ ∏ i, (Function.update (fun _ => γ) i₀ δ i * ∏ r, ‖m (c.emb i r)‖) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
        · split_ifs
          · exact norm_nonneg _
          · exact le_max_of_le_left (norm_nonneg _)
        · by_cases hi : i = i₀
          · subst hi
            simpa using hx
          · simpa [hi, Function.update_of_ne hi] using hg i
    _ = (δ * γ ^ (c.length - 1)) * ∏ j, ‖m j‖ := by
        rw [Finset.prod_mul_distrib, c.prod_sigma_eq_prod (fun j => ‖m j‖),
          Finset.prod_update_of_mem (Finset.mem_univ _)]
        simp [Finset.prod_const, Finset.card_univ_diff]
    _ ≤ δ * (γ + 1) ^ k * ∏ j, ‖m j‖ := by
        gcongr
        exact pow_length_le (by have := c.length_le; omega) hγ

/-- Bounds for the derivatives of an implicit graph at one point, from
bounds of the field at its graph point. -/
theorem implicitGraph_bounded_at (G : ImplicitGraph E X W) {y : E} (hy : y ∈ G.U)
    {M K a b : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (ha : ‖G.A‖ ≤ a) (hb : ‖G.B‖ ≤ b)
    (hJ : ‖(G.jacobian y).symm.toContinuousLinearMap‖ ≤ K) {order : ℕ}
    (ho : order ≤ G.order)
    (hF : ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j G.F (G.point y)‖ ≤ M) :
    ∀ k, 1 ≤ k → k ≤ order → ‖iteratedFDeriv ℝ k G.v y‖ ≤ boundSeq M K a b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk1 hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hβ : ∀ j, 1 ≤ j → j < k' + 1 → ‖iteratedFDeriv ℝ j G.v y‖ ≤ boundSeq M K a b k' :=
    fun j hj1 hjk => (ih j hjk hj1 (by omega)).trans (boundSeq_mono M K a b (by omega))
  refine ContinuousMultilinearMap.opNorm_le_bound (boundSeq_nonneg M K a b _) fun m => ?_
  rw [G.top hy hk1 (hk.trans ho) m, norm_neg]
  have hsum := G.norm_lowerSum_le hk1 hM (fun j hj1 hj => hF j hj1 (hj.trans hk)) ha hb
    (boundSeq_nonneg M K a b k') hβ m
  calc ‖(G.jacobian y).symm (G.lowerSum y (k' + 1) m)‖
      ≤ ‖(G.jacobian y).symm.toContinuousLinearMap‖ * ‖G.lowerSum y (k' + 1) m‖ :=
        (G.jacobian y).symm.toContinuousLinearMap.le_opNorm _
    _ ≤ K * ((Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
        (M * (a + b * boundSeq M K a b k' + 1) ^ (k' + 1)) * ∏ j, ‖m j‖) :=
        mul_le_mul hJ hsum (norm_nonneg _) hK
    _ = K * (Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
        (M * (a + b * boundSeq M K a b k' + 1) ^ (k' + 1)) * ∏ j, ‖m j‖ := by ring
    _ ≤ boundSeq M K a b (k' + 1) * ∏ j, ‖m j‖ := by
        gcongr
        exact le_max_right _ _

/-- The lower sums of two implicit graphs with the same linear parts are
close when the field derivatives at their graph points and the lower
derivatives of the graphs are close. -/
theorem implicitGraph_lowerSum_sub_le (G₁ G₂ : ImplicitGraph E X W) (hA : G₁.A = G₂.A)
    (hB : G₁.B = G₂.B) {y : E} {k : ℕ} (hk1 : 1 ≤ k) {M a b β ε δ : ℝ} (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (ha : ‖G₂.A‖ ≤ a) (hb : ‖G₂.B‖ ≤ b) (hβ0 : 0 ≤ β)
    (hF : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j G₂.F (G₂.point y)‖ ≤ M)
    (hdiff : ∀ j, 1 ≤ j → j ≤ k →
      ‖iteratedFDeriv ℝ j G₁.F (G₁.point y) - iteratedFDeriv ℝ j G₂.F (G₂.point y)‖ ≤ ε)
    (hβ₁ : ∀ j, 1 ≤ j → j < k → ‖iteratedFDeriv ℝ j G₁.v y‖ ≤ β)
    (hβ₂ : ∀ j, 1 ≤ j → j < k → ‖iteratedFDeriv ℝ j G₂.v y‖ ≤ β)
    (hδ : ∀ j, 1 ≤ j → j < k →
      ‖iteratedFDeriv ℝ j G₁.v y - iteratedFDeriv ℝ j G₂.v y‖ ≤ δ)
    (m : Fin k → E) :
    ‖G₁.lowerSum y k m - G₂.lowerSum y k m‖ ≤ (Fintype.card (OrderedFinpartition k) : ℝ) *
      ((ε + M * k * (b * δ)) * (a + b * β + 1) ^ k) * ∏ j, ‖m j‖ := by
  classical
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hγ : 0 ≤ a + b * β := by positivity
  have ha₁ : ‖G₁.A‖ ≤ a := hA ▸ ha
  have hb₁ : ‖G₁.B‖ ≤ b := hB ▸ hb
  unfold ImplicitGraph.lowerSum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ c : OrderedFinpartition k,
      ‖iteratedFDeriv ℝ c.length G₁.F (G₁.point y)
          (fun i => lowerBlock G₁.A G₁.B G₁.v k y (c.partSize i) (m ∘ c.emb i)) -
        iteratedFDeriv ℝ c.length G₂.F (G₂.point y)
          (fun i => lowerBlock G₂.A G₂.B G₂.v k y (c.partSize i) (m ∘ c.emb i))‖ ≤
        (ε + M * k * (b * δ)) * (a + b * β + 1) ^ k * ∏ j, ‖m j‖ := by
    intro c
    have hlen1 : 1 ≤ c.length := c.length_pos (by omega)
    let g₁ : Fin c.length → W := fun i =>
      lowerBlock G₁.A G₁.B G₁.v k y (c.partSize i) (m ∘ c.emb i)
    let g₂ : Fin c.length → W := fun i =>
      lowerBlock G₂.A G₂.B G₂.v k y (c.partSize i) (m ∘ c.emb i)
    have hg₁ : ∀ i, ‖g₁ i‖ ≤ (a + b * β) * ∏ r, ‖m (c.emb i r)‖ := fun i =>
      lowerBlock_norm_le G₁.A G₁.B G₁.v k y ha₁ hb₁ hβ0 hβ₁ (c.partSize_pos i) _
    have hg₂ : ∀ i, ‖g₂ i‖ ≤ (a + b * β) * ∏ r, ‖m (c.emb i r)‖ := fun i =>
      lowerBlock_norm_le G₂.A G₂.B G₂.v k y ha hb hβ0 hβ₂ (c.partSize_pos i) _
    have hgd : ∀ i, ‖g₁ i - g₂ i‖ ≤ b * δ * ∏ r, ‖m (c.emb i r)‖ := by
      intro i
      have e : g₁ i = lowerBlock G₂.A G₂.B G₁.v k y (c.partSize i) (m ∘ c.emb i) := by
        simp only [g₁, hA, hB]
      rw [e]
      exact lowerBlock_sub_norm_le G₂.A G₂.B G₁.v G₂.v k y hb hδ0 hδ (c.partSize_pos i) _
    let T₁ := iteratedFDeriv ℝ c.length G₁.F (G₁.point y)
    let T₂ := iteratedFDeriv ℝ c.length G₂.F (G₂.point y)
    have split : T₁ g₁ - T₂ g₂ = (T₁ - T₂) g₁ + (T₂ g₁ - T₂ g₂) := by
      rw [ContinuousMultilinearMap.sub_apply]
      abel
    change ‖T₁ g₁ - T₂ g₂‖ ≤ _
    rw [split]
    refine (norm_add_le _ _).trans ?_
    have first : ‖(T₁ - T₂) g₁‖ ≤ ε * ((a + b * β + 1) ^ k * ∏ j, ‖m j‖) := by
      refine ((T₁ - T₂).le_opNorm g₁).trans ?_
      have hprod := prod_blocks_le c m g₁ hγ hg₁
      calc ‖T₁ - T₂‖ * ∏ i, ‖g₁ i‖ ≤ ε * ((a + b * β) ^ c.length * ∏ j, ‖m j‖) :=
            mul_le_mul (hdiff _ hlen1 c.length_le) hprod (by positivity) hε
        _ ≤ ε * ((a + b * β + 1) ^ k * ∏ j, ‖m j‖) := by
            gcongr
            exact pow_length_le c.length_le hγ
    have second : ‖T₂ g₁ - T₂ g₂‖ ≤ M * k * (b * δ) * ((a + b * β + 1) ^ k * ∏ j, ‖m j‖) := by
      refine (T₂.norm_image_sub_le' g₁ g₂).trans ?_
      have each : ∀ i : Fin c.length,
          ∏ j, (if j = i then ‖g₁ i - g₂ i‖ else max ‖g₁ j‖ ‖g₂ j‖) ≤
            b * δ * (a + b * β + 1) ^ k * ∏ j, ‖m j‖ := fun i =>
        prod_ite_blocks_le c m g₁ g₂ i hγ (by positivity)
          (fun j => max_le (hg₁ j) (hg₂ j)) (hgd i)
      have nonneg : ∀ i : Fin c.length,
          0 ≤ ∏ j, (if j = i then ‖g₁ i - g₂ i‖ else max ‖g₁ j‖ ‖g₂ j‖) := fun i =>
        Finset.prod_nonneg fun j _ => by
          split_ifs
          · exact norm_nonneg _
          · exact le_max_of_le_left (norm_nonneg _)
      calc ‖T₂‖ * ∑ i, ∏ j, (if j = i then ‖g₁ i - g₂ i‖ else max ‖g₁ j‖ ‖g₂ j‖)
          ≤ M * ∑ i : Fin c.length, b * δ * (a + b * β + 1) ^ k * ∏ j, ‖m j‖ :=
            mul_le_mul (hF _ hlen1 c.length_le) (Finset.sum_le_sum fun i _ => each i)
              (Finset.sum_nonneg fun i _ => nonneg i) hM
        _ = M * c.length * (b * δ) * ((a + b * β + 1) ^ k * ∏ j, ‖m j‖) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ M * k * (b * δ) * ((a + b * β + 1) ^ k * ∏ j, ‖m j‖) := by
            gcongr
            exact_mod_cast c.length_le
    calc _ ≤ ε * ((a + b * β + 1) ^ k * ∏ j, ‖m j‖) +
          M * k * (b * δ) * ((a + b * β + 1) ^ k * ∏ j, ‖m j‖) := add_le_add first second
      _ = (ε + M * k * (b * δ)) * (a + b * β + 1) ^ k * ∏ j, ‖m j‖ := by ring
  refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Two implicit graphs with the same linear parts have close derivatives
at a point, when their fields have close derivatives at the graph points.
Everything is assumed at that point only. -/
theorem implicitGraph_compare_at (G₁ G₂ : ImplicitGraph E X W) (hA : G₁.A = G₂.A)
    (hB : G₁.B = G₂.B)
    {y : E} (hy₁ : y ∈ G₁.U) (hy₂ : y ∈ G₂.U) {M K a b β ε : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (ha : ‖G₂.A‖ ≤ a) (hb : ‖G₂.B‖ ≤ b) (hβ0 : 0 ≤ β) {order : ℕ}
    (ho₁ : order ≤ G₁.order) (ho₂ : order ≤ G₂.order)
    (hJ₁ : ‖(G₁.jacobian y).symm.toContinuousLinearMap‖ ≤ K)
    (hJ₂ : ‖(G₂.jacobian y).symm.toContinuousLinearMap‖ ≤ K)
    (hF : ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j G₂.F (G₂.point y)‖ ≤ M)
    (hdiff : ∀ j, 1 ≤ j → j ≤ order →
      ‖iteratedFDeriv ℝ j G₁.F (G₁.point y) - iteratedFDeriv ℝ j G₂.F (G₂.point y)‖ ≤ ε)
    (hβ₁ : ∀ j, 1 ≤ j → j < order → ‖iteratedFDeriv ℝ j G₁.v y‖ ≤ β)
    (hβ₂ : ∀ j, 1 ≤ j → j < order → ‖iteratedFDeriv ℝ j G₂.v y‖ ≤ β) :
    ∀ k, 1 ≤ k → k ≤ order →
      ‖iteratedFDeriv ℝ k G₁.v y - iteratedFDeriv ℝ k G₂.v y‖ ≤ diffSeq M K a b β k * ε := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk1 hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set δ := diffSeq M K a b β k' * ε with hδdef
  have hδ0 : 0 ≤ δ := mul_nonneg (diffSeq_nonneg _ _ _ _ _ _) hε
  have hδ : ∀ j, 1 ≤ j → j < k' + 1 →
      ‖iteratedFDeriv ℝ j G₁.v y - iteratedFDeriv ℝ j G₂.v y‖ ≤ δ := fun j hj1 hjk =>
    (ih j hjk hj1 (by omega)).trans
      (mul_le_mul_of_nonneg_right (diffSeq_mono M K a b β (by omega)) hε)
  -- the unknown Jacobians are close
  have hD : ‖fderiv ℝ G₁.F (G₁.point y) - fderiv ℝ G₂.F (G₂.point y)‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε fun w => ?_
    have e := hdiff 1 le_rfl (by omega)
    have e2 := (iteratedFDeriv ℝ 1 G₁.F (G₁.point y) -
      iteratedFDeriv ℝ 1 G₂.F (G₂.point y)).le_opNorm (fun _ => w)
    rw [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
      Fin.prod_univ_one] at e2
    rw [ContinuousLinearMap.sub_apply]
    exact e2.trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))
  have hJd : ∀ x : X, ‖(G₁.jacobian y).symm x - (G₂.jacobian y).symm x‖ ≤
      K * (ε * b) * K * ‖x‖ := by
    intro x
    set z := (G₂.jacobian y).symm x
    have j1 : (G₁.jacobian y) z = fderiv ℝ G₁.F (G₁.point y) (G₁.B z) := by
      have := congrArg (fun T : X →L[ℝ] X => T z) (G₁.jacobian_eq y hy₁)
      simpa [ImplicitGraph.point] using this.symm
    have j2 : (G₂.jacobian y) z = fderiv ℝ G₂.F (G₂.point y) (G₂.B z) := by
      have := congrArg (fun T : X →L[ℝ] X => T z) (G₂.jacobian_eq y hy₂)
      simpa [ImplicitGraph.point] using this.symm
    have hx : x = (G₂.jacobian y) z := by simp [z]
    have e : (G₁.jacobian y).symm x - z =
        (G₁.jacobian y).symm ((G₂.jacobian y) z - (G₁.jacobian y) z) := by
      rw [map_sub, ContinuousLinearEquiv.symm_apply_apply, ← hx]
    rw [e]
    have hz : ‖z‖ ≤ K * ‖x‖ :=
      ((G₂.jacobian y).symm.toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hJ₂ (norm_nonneg _))
    have hdz : ‖(G₂.jacobian y) z - (G₁.jacobian y) z‖ ≤ ε * b * ‖z‖ := by
      rw [j1, j2, hB, ← ContinuousLinearMap.sub_apply]
      calc ‖(fderiv ℝ G₂.F (G₂.point y) - fderiv ℝ G₁.F (G₁.point y)) (G₂.B z)‖
          ≤ ‖fderiv ℝ G₂.F (G₂.point y) - fderiv ℝ G₁.F (G₁.point y)‖ * ‖G₂.B z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ε * (b * ‖z‖) := mul_le_mul (by rw [norm_sub_rev]; exact hD) ((G₂.B.le_opNorm z).trans
            (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _) hε
        _ = ε * b * ‖z‖ := by ring
    calc ‖(G₁.jacobian y).symm ((G₂.jacobian y) z - (G₁.jacobian y) z)‖
        ≤ K * ‖(G₂.jacobian y) z - (G₁.jacobian y) z‖ :=
          ((G₁.jacobian y).symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hJ₁ (norm_nonneg _))
      _ ≤ K * (ε * b * (K * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (hdz.trans (mul_le_mul_of_nonneg_left hz (by positivity))) hK
      _ = K * (ε * b) * K * ‖x‖ := by ring
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (diffSeq_nonneg _ _ _ _ _ _) hε) fun m => ?_
  rw [ContinuousMultilinearMap.sub_apply, G₁.top hy₁ hk1 (hk.trans ho₁) m,
    G₂.top hy₂ hk1 (hk.trans ho₂) m]
  have hL₂ := G₂.norm_lowerSum_le hk1 hM (fun j hj1 hj => hF j hj1 (hj.trans hk)) ha hb hβ0
    (fun j hj1 hjk => hβ₂ j hj1 (lt_of_lt_of_le hjk hk)) m
  have hL := implicitGraph_lowerSum_sub_le G₁ G₂ hA hB hk1 hM hε hδ0 ha hb hβ0
    (fun j hj1 hj => hF j hj1 (hj.trans hk)) (fun j hj1 hj => hdiff j hj1 (hj.trans hk))
    (fun j hj1 hjk => hβ₁ j hj1 (lt_of_lt_of_le hjk hk))
    (fun j hj1 hjk => hβ₂ j hj1 (lt_of_lt_of_le hjk hk)) hδ m
  set L₁ := G₁.lowerSum y (k' + 1) m
  set L₂ := G₂.lowerSum y (k' + 1) m
  have key : -(G₁.jacobian y).symm L₁ - -(G₂.jacobian y).symm L₂ =
      -((G₁.jacobian y).symm (L₁ - L₂)) - ((G₁.jacobian y).symm L₂ - (G₂.jacobian y).symm L₂) := by
    rw [map_sub]
    abel
  rw [key]
  set γ := a + b * β + 1
  set N := (Fintype.card (OrderedFinpartition (k' + 1)) : ℝ)
  set P := ∏ j, ‖m j‖
  have hP : 0 ≤ P := by positivity
  have hN : 0 ≤ N := by positivity
  calc ‖-((G₁.jacobian y).symm (L₁ - L₂)) - ((G₁.jacobian y).symm L₂ - (G₂.jacobian y).symm L₂)‖
      ≤ ‖(G₁.jacobian y).symm (L₁ - L₂)‖ +
          ‖(G₁.jacobian y).symm L₂ - (G₂.jacobian y).symm L₂‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
    _ ≤ K * ‖L₁ - L₂‖ + K * (ε * b) * K * ‖L₂‖ := by
        refine add_le_add ?_ (hJd L₂)
        exact ((G₁.jacobian y).symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hJ₁ (norm_nonneg _))
    _ ≤ K * (N * ((ε + M * ((k' + 1 : ℕ) : ℝ) * (b * δ)) * γ ^ (k' + 1)) * P) +
          K * (ε * b) * K * (N * (M * γ ^ (k' + 1)) * P) := by
        gcongr
    _ = (K * N * γ ^ (k' + 1) * (1 + M * ((k' : ℝ) + 1) * b * diffSeq M K a b β k' + K * b * M)) *
          ε * P := by
        rw [hδdef]
        push_cast
        ring
    _ ≤ diffSeq M K a b β (k' + 1) * ε * P := by
        gcongr
        exact le_max_right _ _

#print axioms implicitGraph_bounded_at
#print axioms implicitGraph_lowerSum_sub_le
#print axioms implicitGraph_compare_at

end Hilbert16.CleanRoom
