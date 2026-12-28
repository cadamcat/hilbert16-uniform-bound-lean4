import Hilbert16.ImplicitRoots.FaaDiBruno
import Hilbert16.ImplicitRoots.ImplicitBounds
/-!
# Differences of two implicit graphs

Two implicit graphs with the same source and unknown inclusions are compared
at one source point. If the field derivatives at the two graph points differ by
at most a multiple of `ε`, then so do the graph derivatives, through the finite
order, with a constant fixed by the order, the field, inverse and graph
bounds.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set

variable {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem prod_update_le_num {k : ℕ} (c : OrderedFinpartition k) (m : Fin k → E)
    (f : Fin c.length → ℝ) (i₀ : Fin c.length) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hf : ∀ i, i ≠ i₀ → 0 ≤ f i ∧ f i ≤ γ * ∏ r, ‖m (c.emb i r)‖)
    (hfi : 0 ≤ f i₀ ∧ f i₀ ≤ δ * ∏ r, ‖m (c.emb i₀ r)‖) :
    ∏ i, f i ≤ δ * (γ + 1) ^ k * ∏ j, ‖m j‖ := by
  classical
  calc ∏ i, f i
      ≤ ∏ i, (Function.update (fun _ => γ) i₀ δ i * ∏ r, ‖m (c.emb i r)‖) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
        · by_cases hi : i = i₀
          · subst hi; exact hfi.1
          · exact (hf i hi).1
        · by_cases hi : i = i₀
          · subst hi; simpa using hfi.2
          · simpa [Function.update_of_ne hi] using (hf i hi).2
    _ = (δ * γ ^ (c.length - 1)) * ∏ j, ‖m j‖ := by
        rw [Finset.prod_mul_distrib, c.prod_sigma_eq_prod (fun j => ‖m j‖),
          Finset.prod_update_of_mem (Finset.mem_univ _)]
        simp [Finset.prod_const, Finset.card_univ_diff]
    _ ≤ δ * (γ + 1) ^ k * ∏ j, ‖m j‖ := by
        gcongr
        exact pow_length_le (by have := c.length_le; omega) hγ

/-- The bound sequence for differences of two implicit graphs. -/
def seamSeq (M K a b Eb β : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (seamSeq M K a b Eb β k)
      (K * ((Fintype.card (OrderedFinpartition (k + 1)) : ℝ) *
        ((Eb + M * (k + 1) * b * seamSeq M K a b Eb β k) * (a + b * β + 1) ^ (k + 1)) +
          Eb * b * β))

theorem seamSeq_nonneg (M K a b Eb β : ℝ) : ∀ k, 0 ≤ seamSeq M K a b Eb β k
  | 0 => le_rfl
  | k + 1 => (seamSeq_nonneg M K a b Eb β k).trans (le_max_left _ _)

theorem seamSeq_mono (M K a b Eb β : ℝ) : Monotone (seamSeq M K a b Eb β) :=
  monotone_nat_of_le_succ fun k => le_max_left _ _

namespace ImplicitGraph

/-- Differences of graph derivatives from differences of field derivatives. -/
theorem seam (G₁ G₂ : ImplicitGraph E X W) (hA : G₂.A = G₁.A) (hB : G₂.B = G₁.B)
    {M K a b Eb β ε : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (ha : ‖G₁.A‖ ≤ a) (hb : ‖G₁.B‖ ≤ b)
    (hEb : 0 ≤ Eb) (hβ0 : 0 ≤ β) (hε : 0 ≤ ε) {y : E} (hy₁ : y ∈ G₁.U) (hy₂ : y ∈ G₂.U)
    {n : ℕ} (hn₁ : n ≤ G₁.order) (hn₂ : n ≤ G₂.order)
    (hJ : ‖(G₁.jacobian y).symm.toContinuousLinearMap‖ ≤ K)
    (hF₂ : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j G₂.F (G₂.point y)‖ ≤ M)
    (hdF : ∀ j, 1 ≤ j → j ≤ n →
      ‖iteratedFDeriv ℝ j G₁.F (G₁.point y) - iteratedFDeriv ℝ j G₂.F (G₂.point y)‖ ≤ Eb * ε)
    (hβ₁ : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j G₁.v y‖ ≤ β)
    (hβ₂ : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j G₂.v y‖ ≤ β) :
    ∀ k, 1 ≤ k → k ≤ n →
      ‖iteratedFDeriv ℝ k G₁.v y - iteratedFDeriv ℝ k G₂.v y‖ ≤ seamSeq M K a b Eb β k * ε := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hγ : 0 ≤ a + b * β := by positivity
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk1 hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set σ := seamSeq M K a b Eb β k'
  have hσ0 : 0 ≤ σ := seamSeq_nonneg _ _ _ _ _ _ k'
  have hA2 : ‖G₂.A‖ ≤ a := hA ▸ ha
  have hB2 : ‖G₂.B‖ ≤ b := hB ▸ hb
  have hβ₁' : ∀ j, 1 ≤ j → j < k' + 1 → ‖iteratedFDeriv ℝ j G₁.v y‖ ≤ β :=
    fun j hj1 hj => hβ₁ j hj1 (by omega)
  have hβ₂' : ∀ j, 1 ≤ j → j < k' + 1 → ‖iteratedFDeriv ℝ j G₂.v y‖ ≤ β :=
    fun j hj1 hj => hβ₂ j hj1 (by omega)
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (seamSeq_nonneg _ _ _ _ _ _ _) hε) fun m => ?_
  set π := ∏ j, ‖m j‖
  have hπ : 0 ≤ π := by positivity
  -- the Faà di Bruno terms
  have hterm : ∀ c : OrderedFinpartition (k' + 1),
      ‖iteratedFDeriv ℝ c.length G₁.F (G₁.point y)
          (fun i => lowerBlock G₁.A G₁.B G₁.v (k' + 1) y (c.partSize i) (m ∘ c.emb i)) -
        iteratedFDeriv ℝ c.length G₂.F (G₂.point y)
          (fun i => lowerBlock G₂.A G₂.B G₂.v (k' + 1) y (c.partSize i) (m ∘ c.emb i))‖ ≤
        (Eb + M * (k' + 1) * b * σ) * (a + b * β + 1) ^ (k' + 1) * ε * π := by
    intro c
    set φ₁ := iteratedFDeriv ℝ c.length G₁.F (G₁.point y)
    set φ₂ := iteratedFDeriv ℝ c.length G₂.F (G₂.point y)
    set L₁ := fun i => lowerBlock G₁.A G₁.B G₁.v (k' + 1) y (c.partSize i) (m ∘ c.emb i)
    set L₂ := fun i => lowerBlock G₂.A G₂.B G₂.v (k' + 1) y (c.partSize i) (m ∘ c.emb i)
    have hlen1 : 1 ≤ c.length := c.length_pos (by omega)
    have hL₁ : ∀ i, ‖L₁ i‖ ≤ (a + b * β) * ∏ r, ‖m (c.emb i r)‖ := fun i =>
      lowerBlock_norm_le G₁.A G₁.B G₁.v (k' + 1) y ha hb hβ0 hβ₁' (c.partSize_pos i) _
    have hL₂ : ∀ i, ‖L₂ i‖ ≤ (a + b * β) * ∏ r, ‖m (c.emb i r)‖ := fun i =>
      lowerBlock_norm_le G₂.A G₂.B G₂.v (k' + 1) y hA2 hB2 hβ0 hβ₂' (c.partSize_pos i) _
    have hΔ : ∀ i, ‖L₁ i - L₂ i‖ ≤ (b * σ * ε) * ∏ r, ‖m (c.emb i r)‖ := by
      intro i
      simp only [L₁, L₂, lowerBlock, hA, hB]
      by_cases hs : c.partSize i < k' + 1
      · rw [if_pos hs, if_pos hs, add_sub_add_left_eq_sub, ← map_sub]
        have hih := ih (c.partSize i) hs (c.partSize_pos i) (by omega)
        calc ‖G₁.B (iteratedFDeriv ℝ (c.partSize i) G₁.v y (m ∘ c.emb i) -
              iteratedFDeriv ℝ (c.partSize i) G₂.v y (m ∘ c.emb i))‖
            ≤ ‖G₁.B‖ * ‖(iteratedFDeriv ℝ (c.partSize i) G₁.v y -
                iteratedFDeriv ℝ (c.partSize i) G₂.v y) (m ∘ c.emb i)‖ := G₁.B.le_opNorm _
          _ ≤ b * (seamSeq M K a b Eb β (c.partSize i) * ε * ∏ r, ‖m (c.emb i r)‖) := by
              refine mul_le_mul hb (((iteratedFDeriv ℝ (c.partSize i) G₁.v y -
                iteratedFDeriv ℝ (c.partSize i) G₂.v y).le_opNorm _).trans ?_)
                (norm_nonneg _) hb0
              exact mul_le_mul_of_nonneg_right hih (by positivity)
          _ ≤ b * (σ * ε * ∏ r, ‖m (c.emb i r)‖) := by
              gcongr
              exact seamSeq_mono _ _ _ _ _ _ (by omega)
          _ = (b * σ * ε) * ∏ r, ‖m (c.emb i r)‖ := by ring
      · rw [if_neg hs, if_neg hs]
        simp only [add_zero, sub_self, norm_zero]
        positivity
    have hsplit : φ₁ L₁ - φ₂ L₂ = (φ₁ - φ₂) L₁ + (φ₂ L₁ - φ₂ L₂) := by
      simp only [ContinuousMultilinearMap.sub_apply]; abel
    have h₁ : ‖(φ₁ - φ₂) L₁‖ ≤ Eb * (a + b * β + 1) ^ (k' + 1) * ε * π := by
      have hprod := prod_blocks_le c m L₁ hγ hL₁
      calc ‖(φ₁ - φ₂) L₁‖ ≤ ‖φ₁ - φ₂‖ * ∏ i, ‖L₁ i‖ := (φ₁ - φ₂).le_opNorm _
        _ ≤ (Eb * ε) * ((a + b * β) ^ c.length * π) :=
            mul_le_mul (hdF _ hlen1 (c.length_le.trans hk)) hprod (by positivity) (by positivity)
        _ ≤ (Eb * ε) * ((a + b * β + 1) ^ (k' + 1) * π) := by
            gcongr
            exact pow_length_le c.length_le hγ
        _ = Eb * (a + b * β + 1) ^ (k' + 1) * ε * π := by ring
    have h₂ : ‖φ₂ L₁ - φ₂ L₂‖ ≤ M * (k' + 1) * b * σ * (a + b * β + 1) ^ (k' + 1) * ε * π := by
      classical
      refine (φ₂.norm_image_sub_le' L₁ L₂).trans ?_
      have hi : ∀ i, ∏ j, (if j = i then ‖L₁ i - L₂ i‖ else max ‖L₁ j‖ ‖L₂ j‖) ≤
          (b * σ * ε) * (a + b * β + 1) ^ (k' + 1) * π := by
        intro i
        refine prod_update_le_num c m _ i hγ (by positivity) (fun j hj => ?_) ?_
        · rw [if_neg hj]
          exact ⟨le_max_of_le_left (norm_nonneg _), max_le (hL₁ j) (hL₂ j)⟩
        · rw [if_pos rfl]
          exact ⟨norm_nonneg _, hΔ i⟩
      calc ‖φ₂‖ * ∑ i, ∏ j, (if j = i then ‖L₁ i - L₂ i‖ else max ‖L₁ j‖ ‖L₂ j‖)
          ≤ M * ∑ _i : Fin c.length, (b * σ * ε) * (a + b * β + 1) ^ (k' + 1) * π :=
            mul_le_mul (hF₂ _ hlen1 (c.length_le.trans hk)) (Finset.sum_le_sum fun i _ => hi i)
              (Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
                split_ifs <;> positivity) hM
        _ = M * c.length * b * σ * (a + b * β + 1) ^ (k' + 1) * ε * π := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ M * (k' + 1) * b * σ * (a + b * β + 1) ^ (k' + 1) * ε * π := by
            gcongr
            exact_mod_cast c.length_le
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have := add_le_add h₁ h₂
    linarith
  have hS : ‖G₁.lowerSum y (k' + 1) m - G₂.lowerSum y (k' + 1) m‖ ≤
      (Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
        ((Eb + M * (k' + 1) * b * σ) * (a + b * β + 1) ^ (k' + 1) * ε * π) := by
    simp only [lowerSum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the Jacobian difference
  set u := iteratedFDeriv ℝ (k' + 1) G₂.v y m
  have hu : ‖u‖ ≤ β * π :=
    ((iteratedFDeriv ℝ (k' + 1) G₂.v y).le_opNorm m).trans
      (mul_le_mul_of_nonneg_right (hβ₂ _ hk1 hk) hπ)
  have hJeq : ∀ (G : ImplicitGraph E X W), y ∈ G.U → ∀ z,
      G.jacobian y z = fderiv ℝ G.F (G.point y) (G.B z) := by
    intro G hyG z
    have := congrArg (fun T : X →L[ℝ] X => T z) (G.jacobian_eq y hyG)
    simpa [point] using this.symm
  have hJdiff : ‖G₁.jacobian y u - G₂.jacobian y u‖ ≤ Eb * ε * (b * (β * π)) := by
    rw [hJeq G₁ hy₁, hJeq G₂ hy₂, hB]
    have h1 : fderiv ℝ G₁.F (G₁.point y) (G₁.B u) - fderiv ℝ G₂.F (G₂.point y) (G₁.B u) =
        (iteratedFDeriv ℝ 1 G₁.F (G₁.point y) - iteratedFDeriv ℝ 1 G₂.F (G₂.point y))
          (fun _ => G₁.B u) := by
      simp [iteratedFDeriv_one_apply]
    rw [h1]
    refine ((iteratedFDeriv ℝ 1 G₁.F (G₁.point y) -
      iteratedFDeriv ℝ 1 G₂.F (G₂.point y)).le_opNorm _).trans ?_
    rw [Fin.prod_univ_one]
    refine mul_le_mul (hdF 1 le_rfl (hk1.trans hk)) ?_ (norm_nonneg _) (by positivity)
    exact (G₁.B.le_opNorm u).trans (mul_le_mul hb hu (norm_nonneg _) hb0)
  have hdiff : iteratedFDeriv ℝ (k' + 1) G₁.v y m - u = (G₁.jacobian y).symm
      (-(G₁.lowerSum y (k' + 1) m - G₂.lowerSum y (k' + 1) m) -
        (G₁.jacobian y u - G₂.jacobian y u)) := by
    apply (G₁.jacobian y).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_sub, G₁.top hy₁ hk1 (hk.trans hn₁) m]
    have h2 : G₂.jacobian y u = -G₂.lowerSum y (k' + 1) m := by
      rw [show u = iteratedFDeriv ℝ (k' + 1) G₂.v y m from rfl, G₂.top hy₂ hk1 (hk.trans hn₂) m]
      simp
    rw [h2]
    simp
    abel
  rw [ContinuousMultilinearMap.sub_apply, hdiff]
  calc ‖(G₁.jacobian y).symm (-(G₁.lowerSum y (k' + 1) m - G₂.lowerSum y (k' + 1) m) -
        (G₁.jacobian y u - G₂.jacobian y u))‖
      ≤ K * ‖-(G₁.lowerSum y (k' + 1) m - G₂.lowerSum y (k' + 1) m) -
        (G₁.jacobian y u - G₂.jacobian y u)‖ :=
        ((G₁.jacobian y).symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
    _ ≤ K * ((Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
          ((Eb + M * (k' + 1) * b * σ) * (a + b * β + 1) ^ (k' + 1) * ε * π) +
          Eb * ε * (b * (β * π))) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
        exact add_le_add hS hJdiff
    _ = (K * ((Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
          ((Eb + M * (k' + 1) * b * σ) * (a + b * β + 1) ^ (k' + 1)) + Eb * b * β)) * ε * π := by
        ring
    _ ≤ seamSeq M K a b Eb β (k' + 1) * ε * π := by
        gcongr
        refine le_trans (le_of_eq ?_) (le_max_right _ _)
        push_cast
        ring

end ImplicitGraph

end Hilbert16.ImplicitRoots
