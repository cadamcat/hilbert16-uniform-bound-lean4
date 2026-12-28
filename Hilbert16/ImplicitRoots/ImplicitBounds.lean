import Hilbert16.ImplicitRoots.FaaDiBruno
/-!
# Uniform derivative bounds for implicit graphs

An implicit graph `F (A y + B (v y)) = 0` with a uniformly invertible unknown
Jacobian has derivative bounds, through a finite order, depending only on the
order, the field bounds, the inverse bound and the norms of `A` and `B`.
If every field derivative with a marked argument has a numerical small factor,
so does every derivative of `v` with a marked argument.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set

variable {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An implicit graph through a finite order, with its actual unknown Jacobians. -/
structure ImplicitGraph (E X W : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] where
  A : E →L[ℝ] W
  B : X →L[ℝ] W
  v : E → X
  F : W → X
  U : Set E
  V : Set W
  order : ℕ
  U_open : IsOpen U
  V_open : IsOpen V
  F_smooth : ContDiffOn ℝ order F V
  v_smooth : ContDiffOn ℝ order v U
  maps : ∀ y ∈ U, A y + B (v y) ∈ V
  zero : ∀ y ∈ U, F (A y + B (v y)) = 0
  jacobian : E → (X ≃L[ℝ] X)
  jacobian_eq : ∀ y ∈ U,
    (fderiv ℝ F (A y + B (v y))).comp B = (jacobian y).toContinuousLinearMap

namespace ImplicitGraph

variable (G : ImplicitGraph E X W)

/-- The graph point. -/
def point (y : E) : W := G.A y + G.B (G.v y)

/-- The Faà di Bruno sum of lower terms. -/
def lowerSum (y : E) (k : ℕ) (m : Fin k → E) : X :=
  ∑ c : OrderedFinpartition k, iteratedFDeriv ℝ c.length G.F (G.point y)
    (fun i => lowerBlock G.A G.B G.v k y (c.partSize i) (m ∘ c.emb i))

theorem top {y : E} (hy : y ∈ G.U) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ G.order) (m : Fin k → E) :
    iteratedFDeriv ℝ k G.v y m = -(G.jacobian y).symm (G.lowerSum y k m) := by
  have h := implicit_faa_di_bruno G.A G.B G.U_open G.V_open G.F_smooth G.v_smooth G.maps G.zero
    hy hk1 hk m
  have hJ : fderiv ℝ G.F (G.A y + G.B (G.v y)) (G.B (iteratedFDeriv ℝ k G.v y m)) =
      G.jacobian y (iteratedFDeriv ℝ k G.v y m) := by
    have := congrArg (fun T : X →L[ℝ] X => T (iteratedFDeriv ℝ k G.v y m)) (G.jacobian_eq y hy)
    simpa using this
  rw [hJ] at h
  have h2 : G.jacobian y (iteratedFDeriv ℝ k G.v y m) = -G.lowerSum y k m :=
    eq_neg_of_add_eq_zero_left h
  rw [← map_neg, ← h2]
  simp

end ImplicitGraph

theorem lowerBlock_norm_le (A : E →L[ℝ] W) (B : X →L[ℝ] W) (v : E → X) (k : ℕ) (y : E)
    {a b β : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hβ0 : 0 ≤ β)
    (hβ : ∀ j, 1 ≤ j → j < k → ‖iteratedFDeriv ℝ j v y‖ ≤ β) {j : ℕ} (hj : 1 ≤ j)
    (m' : Fin j → E) :
    ‖lowerBlock A B v k y j m'‖ ≤ (a + b * β) * ∏ r, ‖m' r‖ := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hprod : 0 ≤ ∏ r, ‖m' r‖ := by positivity
  unfold lowerBlock
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(if h : j = 1 then A (m' ⟨0, by omega⟩) else 0)‖ ≤ a * ∏ r, ‖m' r‖ := by
    by_cases h : j = 1
    · subst h
      rw [dif_pos rfl, Fin.prod_univ_one]
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    · rw [dif_neg h, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans ha) hprod
  have h2 : ‖(if j < k then B (iteratedFDeriv ℝ j v y m') else 0)‖ ≤ b * β * ∏ r, ‖m' r‖ := by
    by_cases h : j < k
    · rw [if_pos h]
      calc ‖B (iteratedFDeriv ℝ j v y m')‖ ≤ ‖B‖ * ‖iteratedFDeriv ℝ j v y m'‖ := B.le_opNorm _
        _ ≤ b * (β * ∏ r, ‖m' r‖) := by
          gcongr
          exact ((iteratedFDeriv ℝ j v y).le_opNorm m').trans
            (mul_le_mul_of_nonneg_right (hβ j hj h) hprod)
        _ = b * β * ∏ r, ‖m' r‖ := by ring
    · rw [if_neg h, norm_zero]
      positivity
  linarith

theorem prod_blocks_le {k : ℕ} (c : OrderedFinpartition k) (m : Fin k → E)
    (g : Fin c.length → W) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ i, ‖g i‖ ≤ γ * ∏ r, ‖m (c.emb i r)‖) :
    ∏ i, ‖g i‖ ≤ γ ^ c.length * ∏ j, ‖m j‖ := by
  calc ∏ i, ‖g i‖ ≤ ∏ i, (γ * ∏ r, ‖m (c.emb i r)‖) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h i
    _ = γ ^ c.length * ∏ j, ‖m j‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          c.prod_sigma_eq_prod (fun j => ‖m j‖)]

theorem pow_length_le {k l : ℕ} (hl : l ≤ k) {γ : ℝ} (hγ : 0 ≤ γ) :
    γ ^ l ≤ (γ + 1) ^ k :=
  (pow_le_pow_left₀ hγ (by linarith) l).trans (pow_le_pow_right₀ (by linarith) hl)

/-- The bound sequence for derivatives of an implicit graph. -/
def boundSeq (M K a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (boundSeq M K a b k)
      (K * (Fintype.card (OrderedFinpartition (k + 1)) : ℝ) *
        (M * (a + b * boundSeq M K a b k + 1) ^ (k + 1)))

theorem boundSeq_nonneg (M K a b : ℝ) : ∀ k, 0 ≤ boundSeq M K a b k
  | 0 => le_rfl
  | k + 1 => (boundSeq_nonneg M K a b k).trans (le_max_left _ _)

theorem boundSeq_mono (M K a b : ℝ) : Monotone (boundSeq M K a b) :=
  monotone_nat_of_le_succ fun k => le_max_left _ _

namespace ImplicitGraph

variable (G : ImplicitGraph E X W)

theorem norm_lowerSum_le {y : E} {k : ℕ} (hk1 : 1 ≤ k) {M a b β : ℝ} (hM : 0 ≤ M)
    (hF : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j G.F (G.point y)‖ ≤ M)
    (ha : ‖G.A‖ ≤ a) (hb : ‖G.B‖ ≤ b) (hβ0 : 0 ≤ β)
    (hβ : ∀ j, 1 ≤ j → j < k → ‖iteratedFDeriv ℝ j G.v y‖ ≤ β) (m : Fin k → E) :
    ‖G.lowerSum y k m‖ ≤ (Fintype.card (OrderedFinpartition k) : ℝ) *
      (M * (a + b * β + 1) ^ k) * ∏ j, ‖m j‖ := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hγ : 0 ≤ a + b * β := by positivity
  unfold lowerSum
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ c : OrderedFinpartition k,
      ‖iteratedFDeriv ℝ c.length G.F (G.point y)
        (fun i => lowerBlock G.A G.B G.v k y (c.partSize i) (m ∘ c.emb i))‖ ≤
        M * (a + b * β + 1) ^ k * ∏ j, ‖m j‖ := by
    intro c
    refine ((iteratedFDeriv ℝ c.length G.F (G.point y)).le_opNorm _).trans ?_
    have hlen1 : 1 ≤ c.length := c.length_pos (by omega)
    have hprod := prod_blocks_le c m
      (fun i => lowerBlock G.A G.B G.v k y (c.partSize i) (m ∘ c.emb i)) hγ
      (fun i => lowerBlock_norm_le G.A G.B G.v k y ha hb hβ0 hβ (c.partSize_pos i) _)
    calc ‖iteratedFDeriv ℝ c.length G.F (G.point y)‖ *
          ∏ i, ‖lowerBlock G.A G.B G.v k y (c.partSize i) (m ∘ c.emb i)‖
        ≤ M * ((a + b * β) ^ c.length * ∏ j, ‖m j‖) :=
          mul_le_mul (hF _ hlen1 c.length_le) hprod (by positivity) hM
      _ ≤ M * ((a + b * β + 1) ^ k * ∏ j, ‖m j‖) := by
          gcongr
          exact pow_length_le c.length_le hγ
      _ = M * (a + b * β + 1) ^ k * ∏ j, ‖m j‖ := by ring
  refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring_nf
  exact le_rfl

/-- Uniform bounds for all derivatives through the finite order. -/
theorem bounded {M K a b : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (ha : ‖G.A‖ ≤ a) (hb : ‖G.B‖ ≤ b)
    (hJ : ∀ y ∈ G.U, ‖(G.jacobian y).symm.toContinuousLinearMap‖ ≤ K)
    (hF : ∀ y ∈ G.U, ∀ j, 1 ≤ j → j ≤ G.order →
      ‖iteratedFDeriv ℝ j G.F (G.point y)‖ ≤ M) :
    ∀ k, 1 ≤ k → k ≤ G.order → ∀ y ∈ G.U,
      ‖iteratedFDeriv ℝ k G.v y‖ ≤ boundSeq M K a b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk1 hk y hy
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hβ : ∀ j, 1 ≤ j → j < k' + 1 → ‖iteratedFDeriv ℝ j G.v y‖ ≤ boundSeq M K a b k' :=
    fun j hj1 hjk => (ih j hjk hj1 (by omega) y hy).trans (boundSeq_mono M K a b (by omega))
  refine ContinuousMultilinearMap.opNorm_le_bound (boundSeq_nonneg M K a b _) fun m => ?_
  rw [G.top hy hk1 hk m, norm_neg]
  have hsum := G.norm_lowerSum_le hk1 hM (fun j hj1 hj => hF y hy j hj1 (hj.trans hk)) ha hb
    (boundSeq_nonneg M K a b k') hβ m
  calc ‖(G.jacobian y).symm (G.lowerSum y (k' + 1) m)‖
      ≤ ‖(G.jacobian y).symm.toContinuousLinearMap‖ * ‖G.lowerSum y (k' + 1) m‖ :=
        (G.jacobian y).symm.toContinuousLinearMap.le_opNorm _
    _ ≤ K * ((Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
        (M * (a + b * boundSeq M K a b k' + 1) ^ (k' + 1)) * ∏ j, ‖m j‖) :=
        mul_le_mul (hJ y hy) hsum (norm_nonneg _) hK
    _ = K * (Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
        (M * (a + b * boundSeq M K a b k' + 1) ^ (k' + 1)) * ∏ j, ‖m j‖ := by ring
    _ ≤ boundSeq M K a b (k' + 1) * ∏ j, ‖m j‖ := by
        gcongr
        exact le_max_right _ _

end ImplicitGraph

theorem prod_update_blocks_le {k : ℕ} (c : OrderedFinpartition k) (m : Fin k → E)
    (g : Fin c.length → W) (i₀ : Fin c.length) (x : W) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hg : ∀ i, ‖g i‖ ≤ γ * ∏ r, ‖m (c.emb i r)‖)
    (hx : ‖x‖ ≤ δ * ∏ r, ‖m (c.emb i₀ r)‖) :
    ∏ i, ‖Function.update g i₀ x i‖ ≤ δ * (γ + 1) ^ k * ∏ j, ‖m j‖ := by
  classical
  calc ∏ i, ‖Function.update g i₀ x i‖
      ≤ ∏ i, (Function.update (fun _ => γ) i₀ δ i * ∏ r, ‖m (c.emb i r)‖) := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        by_cases hi : i = i₀
        · subst hi; simpa using hx
        · simpa [Function.update_of_ne hi] using hg i
    _ = (δ * γ ^ (c.length - 1)) * ∏ j, ‖m j‖ := by
        rw [Finset.prod_mul_distrib, c.prod_sigma_eq_prod (fun j => ‖m j‖),
          Finset.prod_update_of_mem (Finset.mem_univ _)]
        simp [Finset.prod_const, Finset.card_univ_diff]
    _ ≤ δ * (γ + 1) ^ k * ∏ j, ‖m j‖ := by
        gcongr
        exact pow_length_le (by have := c.length_le; omega) hγ

theorem lowerBlock_A_norm_le (A : E →L[ℝ] W) {a : ℝ} (ha : ‖A‖ ≤ a) {j : ℕ}
    (m' : Fin j → E) :
    ‖(if h : j = 1 then A (m' ⟨0, by omega⟩) else 0)‖ ≤ a * ∏ r, ‖m' r‖ := by
  by_cases h : j = 1
  · subst h
    rw [dif_pos rfl, Fin.prod_univ_one]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  · rw [dif_neg h, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans ha) (by positivity)

/-- The bound sequence for marked derivatives of an implicit graph. -/
def markSeq (M K a b Q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (markSeq M K a b Q k)
      (K * (Fintype.card (OrderedFinpartition (k + 1)) : ℝ) *
        ((Q * a + M * b * markSeq M K a b Q k) * (a + b * boundSeq M K a b k + 1) ^ (k + 1)))

theorem markSeq_nonneg (M K a b Q : ℝ) : ∀ k, 0 ≤ markSeq M K a b Q k
  | 0 => le_rfl
  | k + 1 => (markSeq_nonneg M K a b Q k).trans (le_max_left _ _)

theorem markSeq_mono (M K a b Q : ℝ) : Monotone (markSeq M K a b Q) :=
  monotone_nat_of_le_succ fun k => le_max_left _ _

namespace ImplicitGraph

variable (G : ImplicitGraph E X W)

/-- Marked smallness propagates through the differentiated implicit equation. -/
theorem marked {M K a b Q : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (ha : ‖G.A‖ ≤ a) (hb : ‖G.B‖ ≤ b)
    (hQ : 0 ≤ Q)
    (hJ : ∀ y ∈ G.U, ‖(G.jacobian y).symm.toContinuousLinearMap‖ ≤ K)
    (hF : ∀ y ∈ G.U, ∀ j, 1 ≤ j → j ≤ G.order →
      ‖iteratedFDeriv ℝ j G.F (G.point y)‖ ≤ M)
    (SE : Set E) (SW : Set W) (hA : ∀ e ∈ SE, G.A e ∈ SW) (σ : E → ℝ)
    (hσ : ∀ y ∈ G.U, 0 ≤ σ y)
    (hFm : ∀ y ∈ G.U, ∀ j, 1 ≤ j → j ≤ G.order → ∀ (w : Fin j → W) (k₀ : Fin j), w k₀ ∈ SW →
      ‖iteratedFDeriv ℝ j G.F (G.point y) w‖ ≤ Q * σ y * ∏ i, ‖w i‖) :
    ∀ k, 1 ≤ k → k ≤ G.order → ∀ y ∈ G.U, ∀ (m : Fin k → E) (k₀ : Fin k), m k₀ ∈ SE →
      ‖iteratedFDeriv ℝ k G.v y m‖ ≤ markSeq M K a b Q k * σ y * ∏ i, ‖m i‖ := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk1 hk y hy m k₀ hm
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set β := boundSeq M K a b k'
  set μ := markSeq M K a b Q k'
  have hβ0 : 0 ≤ β := boundSeq_nonneg M K a b k'
  have hμ0 : 0 ≤ μ := markSeq_nonneg M K a b Q k'
  have hγ : 0 ≤ a + b * β := by positivity
  have hσy := hσ y hy
  have hβ : ∀ j, 1 ≤ j → j < k' + 1 → ‖iteratedFDeriv ℝ j G.v y‖ ≤ β :=
    fun j hj1 hjk => (G.bounded hM hK ha hb hJ hF j hj1 (by omega) y hy).trans
      (boundSeq_mono M K a b (by omega))
  have hterm : ∀ c : OrderedFinpartition (k' + 1),
      ‖iteratedFDeriv ℝ c.length G.F (G.point y)
        (fun i => lowerBlock G.A G.B G.v (k' + 1) y (c.partSize i) (m ∘ c.emb i))‖ ≤
        (Q * a + M * b * μ) * (a + b * β + 1) ^ (k' + 1) * σ y * ∏ j, ‖m j‖ := by
    intro c
    set φ := iteratedFDeriv ℝ c.length G.F (G.point y)
    set L := fun i => lowerBlock G.A G.B G.v (k' + 1) y (c.partSize i) (m ∘ c.emb i)
    obtain ⟨i₀, r₀, hemb⟩ : ∃ (i₀ : Fin c.length) (r₀ : Fin (c.partSize i₀)),
        c.emb i₀ r₀ = k₀ := ⟨_, _, c.emb_invEmbedding k₀⟩
    set P₁ : W := if h : c.partSize i₀ = 1 then G.A ((m ∘ c.emb i₀) ⟨0, by omega⟩) else 0
    set P₂ : W := if c.partSize i₀ < k' + 1 then
      G.B (iteratedFDeriv ℝ (c.partSize i₀) G.v y (m ∘ c.emb i₀)) else 0
    have hLi : L i₀ = P₁ + P₂ := rfl
    have hsplit : φ L = φ (Function.update L i₀ P₁) + φ (Function.update L i₀ P₂) := by
      rw [← φ.map_update_add, ← hLi, Function.update_eq_self]
    have hLb : ∀ i, ‖L i‖ ≤ (a + b * β) * ∏ r, ‖m (c.emb i r)‖ := fun i =>
      lowerBlock_norm_le G.A G.B G.v (k' + 1) y ha hb hβ0 hβ (c.partSize_pos i) _
    have hlen1 : 1 ≤ c.length := c.length_pos (by omega)
    -- the marked ambient term
    have h₁ : ‖φ (Function.update L i₀ P₁)‖ ≤
        Q * a * (a + b * β + 1) ^ (k' + 1) * σ y * ∏ j, ‖m j‖ := by
      by_cases hs : c.partSize i₀ = 1
      · have hP₁ : P₁ = G.A (m k₀) := by
          have h0 : c.emb i₀ ⟨0, by omega⟩ = k₀ := by
            have : (⟨0, by omega⟩ : Fin (c.partSize i₀)) = r₀ :=
              Fin.ext (by have := r₀.isLt; simp; omega)
            rw [this, hemb]
          simp only [P₁, dif_pos hs, Function.comp_apply, h0]
        have hmem : Function.update L i₀ P₁ i₀ ∈ SW := by
          rw [Function.update_self, hP₁]; exact hA _ hm
        refine (hFm y hy c.length hlen1 (c.length_le.trans hk) _ i₀ hmem).trans ?_
        have hprod := prod_update_blocks_le c m L i₀ P₁ hγ ha0 hLb
          (lowerBlock_A_norm_le G.A ha _)
        calc Q * σ y * ∏ i, ‖Function.update L i₀ P₁ i‖
            ≤ Q * σ y * (a * (a + b * β + 1) ^ (k' + 1) * ∏ j, ‖m j‖) := by gcongr
          _ = Q * a * (a + b * β + 1) ^ (k' + 1) * σ y * ∏ j, ‖m j‖ := by ring
      · have hP₁ : P₁ = 0 := by simp only [P₁, dif_neg hs]
        have h0 : φ (Function.update L i₀ 0) = 0 := φ.toMultilinearMap.map_update_zero L i₀
        rw [hP₁, h0, norm_zero]
        positivity
    -- the lower graph term
    have h₂ : ‖φ (Function.update L i₀ P₂)‖ ≤
        M * b * μ * (a + b * β + 1) ^ (k' + 1) * σ y * ∏ j, ‖m j‖ := by
      have hP₂ : ‖P₂‖ ≤ (b * μ * σ y) * ∏ r, ‖m (c.emb i₀ r)‖ := by
        by_cases hs : c.partSize i₀ < k' + 1
        · simp only [P₂, if_pos hs]
          have hmark := ih (c.partSize i₀) hs (c.partSize_pos i₀) (by omega) y hy
            (m ∘ c.emb i₀) r₀ (by simpa [hemb] using hm)
          calc ‖G.B (iteratedFDeriv ℝ (c.partSize i₀) G.v y (m ∘ c.emb i₀))‖
              ≤ ‖G.B‖ * ‖iteratedFDeriv ℝ (c.partSize i₀) G.v y (m ∘ c.emb i₀)‖ :=
                G.B.le_opNorm _
            _ ≤ b * (markSeq M K a b Q (c.partSize i₀) * σ y * ∏ r, ‖m (c.emb i₀ r)‖) :=
                mul_le_mul hb hmark (norm_nonneg _) hb0
            _ ≤ b * (μ * σ y * ∏ r, ‖m (c.emb i₀ r)‖) := by
                gcongr
                exact markSeq_mono M K a b Q (by omega)
            _ = (b * μ * σ y) * ∏ r, ‖m (c.emb i₀ r)‖ := by
                ring
        · simp only [P₂, if_neg hs, norm_zero]
          positivity
      have hprod := prod_update_blocks_le c m L i₀ P₂ hγ (by positivity) hLb hP₂
      calc ‖φ (Function.update L i₀ P₂)‖ ≤ ‖φ‖ * ∏ i, ‖Function.update L i₀ P₂ i‖ :=
            φ.le_opNorm _
        _ ≤ M * ((b * μ * σ y) * (a + b * β + 1) ^ (k' + 1) * ∏ j, ‖m j‖) :=
            mul_le_mul (hF y hy _ hlen1 (c.length_le.trans hk)) hprod (by positivity) hM
        _ = M * b * μ * (a + b * β + 1) ^ (k' + 1) * σ y * ∏ j, ‖m j‖ := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have := add_le_add h₁ h₂
    linarith
  refine le_trans ?_ (le_of_eq (by ring) : markSeq M K a b Q (k' + 1) * σ y * ∏ i, ‖m i‖ ≤ _)
  rw [G.top hy hk1 hk m, norm_neg]
  have hsum : ‖G.lowerSum y (k' + 1) m‖ ≤ (Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
      ((Q * a + M * b * μ) * (a + b * β + 1) ^ (k' + 1) * σ y * ∏ j, ‖m j‖) := by
    unfold lowerSum
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc ‖(G.jacobian y).symm (G.lowerSum y (k' + 1) m)‖
      ≤ ‖(G.jacobian y).symm.toContinuousLinearMap‖ * ‖G.lowerSum y (k' + 1) m‖ :=
        (G.jacobian y).symm.toContinuousLinearMap.le_opNorm _
    _ ≤ K * ((Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
        ((Q * a + M * b * μ) * (a + b * β + 1) ^ (k' + 1) * σ y * ∏ j, ‖m j‖)) :=
        mul_le_mul (hJ y hy) hsum (norm_nonneg _) hK
    _ = (K * (Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
        ((Q * a + M * b * μ) * (a + b * β + 1) ^ (k' + 1))) * σ y * ∏ j, ‖m j‖ := by ring
    _ ≤ markSeq M K a b Q (k' + 1) * σ y * ∏ i, ‖m i‖ := by
        gcongr
        exact le_max_right _ _

end ImplicitGraph

end Hilbert16.ImplicitRoots
