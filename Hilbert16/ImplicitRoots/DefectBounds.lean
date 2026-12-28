import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ImplicitRoots.Defects
import Hilbert16.ImplicitRoots.FaaDiBruno
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.ImplicitBounds
/-!
# Uniform bounds for differentiated defects of implicit graphs

If every differentiated ambient defect at the graph point is bounded by `D₀`,
then every differentiated graph defect through the finite order is bounded by
a constant times `D₀`; the constant depends only on the order, the field and
inverse bounds, the graph derivative bound and the dimensions.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint

variable {p q : ℕ}

/-- Twisted derivatives are controlled by their values on frame words and real units. -/
theorem twist_bound {a b n : ℕ}
    (φ : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => ComplexSpace a) (ComplexSpace b))
    {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (h : ∀ (t : Fin n → ComplexDerivativeSlot a) (h' : Fin a),
      ‖φ (Fin.snoc (fun i => (complexFrame a).vec (t i)) (Complex.I • Pi.single h' 1)) -
        Complex.I • φ (Fin.snoc (fun i => (complexFrame a).vec (t i)) (Pi.single h' 1))‖ ≤ D₀)
    (m : Fin n → ComplexSpace a) (x : ComplexSpace a) :
    ‖φ (Fin.snoc m (Complex.I • x)) - Complex.I • φ (Fin.snoc m x)‖ ≤
      (Fintype.card (ComplexDerivativeSlot a) : ℝ) ^ (n + 1) * D₀ * ((∏ i, ‖m i‖) * ‖x‖) := by
  set κ : ℝ := (Fintype.card (ComplexDerivativeSlot a) : ℝ)
  set ψ := φ.curryRight
  have hψ : ∀ m x, ψ m x = φ (Fin.snoc m x) := fun m x => by
    simp [ψ, ContinuousMultilinearMap.curryRight_apply]
  have step1 : ∀ (t : Fin n → ComplexDerivativeSlot a) (s : ComplexDerivativeSlot a),
      ‖anti (ψ (fun i => (complexFrame a).vec (t i))) ((complexFrame a).vec s)‖ ≤ D₀ := by
    intro t s
    rcases s with ⟨h', _ | _⟩
    · have hv : (complexFrame a).vec (h', false) = Pi.single h' 1 := by simp [complexFrame]
      rw [hv, anti_apply, hψ, hψ]
      exact h t h'
    · have hv : (complexFrame a).vec (h', true) = Complex.I • Pi.single h' 1 := by
        simp [complexFrame, ← Pi.single_smul']
      rw [hv, anti_I, norm_neg, norm_I_smul, anti_apply, hψ, hψ]
      exact h t h'
  set χ := (antiEval (b := b) x).compContinuousMultilinearMap ψ
  have hχ : ∀ m, χ m = φ (Fin.snoc m (Complex.I • x)) - Complex.I • φ (Fin.snoc m x) := by
    intro m
    simp [χ, antiEval, hψ]
  have hκ : 0 ≤ κ := by positivity
  have hnorm : ‖χ‖ ≤ κ ^ n * (κ * D₀ * ‖x‖) := by
    have := (complexFrame a).norm_le χ (M := κ * D₀ * ‖x‖) (by positivity) (fun t => by
      have h2 := (complexFrame a).norm_clm_le (anti (ψ (fun i => (complexFrame a).vec (t i))))
        hD₀ (step1 t) x
      have : χ (fun k => (complexFrame a).vec (t k)) =
          anti (ψ (fun i => (complexFrame a).vec (t i))) x := by
        simp [χ, antiEval]
      rw [this]
      exact h2)
    simpa [κ] using this
  rw [← hχ]
  calc ‖χ m‖ ≤ ‖χ‖ * ∏ i, ‖m i‖ := χ.le_opNorm m
    _ ≤ κ ^ n * (κ * D₀ * ‖x‖) * ∏ i, ‖m i‖ := by gcongr
    _ = κ ^ (n + 1) * D₀ * ((∏ i, ‖m i‖) * ‖x‖) := by ring

/-- Twisted derivatives in update form, with the twisted argument last. -/
theorem twist_bound_update {a b l : ℕ}
    (φ : ContinuousMultilinearMap ℝ (fun _ : Fin l => ComplexSpace a) (ComplexSpace b))
    {D₀ : ℝ} (hD₀ : 0 ≤ D₀) (hl : 1 ≤ l)
    (h : ∀ (n : ℕ) (hn : n + 1 = l) (t : Fin n → ComplexDerivativeSlot a) (h' : Fin a),
      ‖φ (fun i => Fin.snoc (α := fun _ => ComplexSpace a) (fun i => (complexFrame a).vec (t i))
          (Complex.I • Pi.single h' 1) (Fin.cast hn.symm i)) -
        Complex.I • φ (fun i => Fin.snoc (α := fun _ => ComplexSpace a)
          (fun i => (complexFrame a).vec (t i)) (Pi.single h' 1) (Fin.cast hn.symm i))‖ ≤ D₀)
    (w : Fin l → ComplexSpace a) (i₀ : Fin l) (hi₀ : i₀.val + 1 = l) (x : ComplexSpace a) :
    ‖φ (Function.update w i₀ (Complex.I • x)) - Complex.I • φ (Function.update w i₀ x)‖ ≤
      (Fintype.card (ComplexDerivativeSlot a) : ℝ) ^ l * D₀ *
        ∏ i, ‖Function.update w i₀ x i‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have hi : i₀ = Fin.last n := Fin.ext (by simp; omega)
  subst hi
  have hw : w = Fin.snoc (Fin.init w) (w (Fin.last n)) := (Fin.snoc_init_self w).symm
  have hupd : ∀ z, Function.update w (Fin.last n) z = Fin.snoc (Fin.init w) z := by
    intro z; rw [hw, Fin.update_snoc_last, Fin.init_snoc]
  rw [hupd, hupd]
  have := twist_bound φ hD₀ (fun t h' => by simpa using h n rfl t h') (Fin.init w) x
  refine this.trans (le_of_eq ?_)
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The bound sequence for differentiated graph defects. -/
def defSeq (M K a b Q β : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (defSeq M K a b Q β k)
      (K * ((Fintype.card (OrderedFinpartition (k + 1)) : ℝ) *
        ((Q + M * b * defSeq M K a b Q β k) * (a + b * β + 1) ^ (k + 1)) + Q * b * β))

theorem defSeq_nonneg (M K a b Q β : ℝ) : ∀ k, 0 ≤ defSeq M K a b Q β k
  | 0 => le_rfl
  | k + 1 => (defSeq_nonneg M K a b Q β k).trans (le_max_left _ _)

theorem defSeq_mono (M K a b Q β : ℝ) : Monotone (defSeq M K a b Q β) :=
  monotone_nat_of_le_succ fun k => le_max_left _ _

namespace ImplicitGraph

variable (G : ImplicitGraph (ComplexSpace p) (ComplexSpace q) (ComplexSpace (p + q)))

/-- Differentiated graph defects are bounded by the ambient defect bound. -/
theorem defect_bound (hAI : ∀ y, G.A (Complex.I • y) = Complex.I • G.A y)
    (hBI : ∀ x, G.B (Complex.I • x) = Complex.I • G.B x)
    {M K a b Q β D₀ : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (ha : ‖G.A‖ ≤ a) (hb : ‖G.B‖ ≤ b)
    (hQ : 0 ≤ Q) (hβ0 : 0 ≤ β) (hD₀ : 0 ≤ D₀) {y : ComplexSpace p} (hy : y ∈ G.U)
    (hJ : ‖(G.jacobian y).symm.toContinuousLinearMap‖ ≤ K)
    (hF : ∀ j, 1 ≤ j → j ≤ G.order → ‖iteratedFDeriv ℝ j G.F (G.point y)‖ ≤ M)
    (hβ : ∀ j, 1 ≤ j → j ≤ G.order → ‖iteratedFDeriv ℝ j G.v y‖ ≤ β)
    (hD : ∀ l, 1 ≤ l → l ≤ G.order → ∀ (w : Fin l → ComplexSpace (p + q)) (i₀ : Fin l),
      i₀.val + 1 = l → ∀ x,
        ‖iteratedFDeriv ℝ l G.F (G.point y) (Function.update w i₀ (Complex.I • x)) -
          Complex.I • iteratedFDeriv ℝ l G.F (G.point y) (Function.update w i₀ x)‖ ≤
          Q * D₀ * ∏ i, ‖Function.update w i₀ x i‖) :
    ∀ s, 1 ≤ s → s ≤ G.order → ∀ (w : Fin s → ComplexSpace p) (r₀ : Fin s), r₀.val + 1 = s →
      ∀ e, ‖iteratedFDeriv ℝ s G.v y (Function.update w r₀ (Complex.I • e)) -
          Complex.I • iteratedFDeriv ℝ s G.v y (Function.update w r₀ e)‖ ≤
        defSeq M K a b Q β s * D₀ * ∏ r, ‖Function.update w r₀ e r‖ := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  intro s
  induction s using Nat.strong_induction_on with
  | _ k ih =>
  intro hk1 hk w r₀ hr₀ e
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set μ := defSeq M K a b Q β k'
  have hμ0 : 0 ≤ μ := defSeq_nonneg _ _ _ _ _ _ k'
  have hγ : 0 ≤ a + b * β := by positivity
  set J := G.jacobian y
  set S : ComplexSpace p → ComplexSpace q := fun x => G.lowerSum y (k' + 1) (Function.update w r₀ x)
  set u := iteratedFDeriv ℝ (k' + 1) G.v y (Function.update w r₀ e)
  set π := ∏ j, ‖Function.update w r₀ e j‖
  have hπ : 0 ≤ π := by positivity
  have hJD : ∀ x, J (iteratedFDeriv ℝ (k' + 1) G.v y (Function.update w r₀ x)) = -S x := by
    intro x
    rw [G.top hy hk1 hk]
    simp [J, S]
  have hβ' : ∀ j, 1 ≤ j → j < k' + 1 → ‖iteratedFDeriv ℝ j G.v y‖ ≤ β :=
    fun j hj1 hj => hβ j hj1 (by omega)
  -- the commutator of the actual Jacobian with multiplication by `I`
  have hcomm : ‖J (Complex.I • u) - Complex.I • J u‖ ≤ Q * D₀ * (b * (β * π)) := by
    have hJeq : ∀ z, J z = fderiv ℝ G.F (G.point y) (G.B z) := by
      intro z
      have := congrArg (fun T : ComplexSpace q →L[ℝ] ComplexSpace q => T z) (G.jacobian_eq y hy)
      simpa [point] using this.symm
    rw [hJeq, hJeq, hBI]
    have h1 := hD 1 le_rfl (hk1.trans hk) (fun _ => 0) 0 rfl (G.B u)
    simp only [iteratedFDeriv_one_apply, Function.update_self, Fin.prod_univ_one] at h1
    refine h1.trans ?_
    gcongr
    calc ‖G.B u‖ ≤ ‖G.B‖ * ‖u‖ := G.B.le_opNorm u
      _ ≤ b * (β * π) := by
        gcongr
        exact ((iteratedFDeriv ℝ (k' + 1) G.v y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hβ _ hk1 hk) hπ)
  -- the twisted Faà di Bruno terms
  have hterm : ∀ c : OrderedFinpartition (k' + 1),
      ‖iteratedFDeriv ℝ c.length G.F (G.point y)
          (fun i => lowerBlock G.A G.B G.v (k' + 1) y (c.partSize i)
            (Function.update w r₀ (Complex.I • e) ∘ c.emb i)) -
        Complex.I • iteratedFDeriv ℝ c.length G.F (G.point y)
          (fun i => lowerBlock G.A G.B G.v (k' + 1) y (c.partSize i)
            (Function.update w r₀ e ∘ c.emb i))‖ ≤
        (Q + M * b * μ) * (a + b * β + 1) ^ (k' + 1) * D₀ * π := by
    intro c
    set φ := iteratedFDeriv ℝ c.length G.F (G.point y)
    set L : ComplexSpace p → Fin c.length → ComplexSpace (p + q) := fun x i =>
      lowerBlock G.A G.B G.v (k' + 1) y (c.partSize i) (Function.update w r₀ x ∘ c.emb i)
    obtain ⟨β₀, ρ, hemb⟩ : ∃ (β₀ : Fin c.length) (ρ : Fin (c.partSize β₀)), c.emb β₀ ρ = r₀ :=
      ⟨_, _, c.emb_invEmbedding r₀⟩
    have hmax : ∀ j : Fin (k' + 1), j ≤ r₀ := fun j => by
      rw [Fin.le_def]; have := j.isLt; omega
    have hρ : ρ.val + 1 = c.partSize β₀ := by
      by_contra hne
      have hlt : ρ.val + 1 < c.partSize β₀ := by have := ρ.isLt; omega
      have h2 := c.emb_strictMono β₀ (show ρ < ⟨ρ.val + 1, hlt⟩ from by
        rw [Fin.lt_def]; simp)
      rw [hemb] at h2
      exact absurd (hmax _) (not_le.mpr h2)
    have hβ₀ : β₀.val + 1 = c.length := by
      by_contra hne
      have hlt : β₀.val + 1 < c.length := by have := β₀.isLt; omega
      have h2 := c.parts_strictMono (show β₀ < ⟨β₀.val + 1, hlt⟩ from by
        rw [Fin.lt_def]; simp)
      have heq : c.emb β₀ ⟨c.partSize β₀ - 1, Nat.sub_one_lt_of_lt (c.partSize_pos β₀)⟩ = r₀ := by
        rw [← hemb]; congr 1; ext; simp; omega
      simp only at h2
      rw [heq] at h2
      exact absurd (hmax _) (not_le.mpr h2)
    have hother : ∀ x, ∀ i, i ≠ β₀ → Function.update w r₀ x ∘ c.emb i = w ∘ c.emb i := by
      intro x i hi
      funext r
      simp only [Function.comp_apply]
      rw [Function.update_of_ne]
      rw [← hemb]
      exact c.emb_ne_emb_of_ne hi
    have hown : ∀ x, Function.update w r₀ x ∘ c.emb β₀ = Function.update (w ∘ c.emb β₀) ρ x := by
      intro x
      rw [← hemb]
      exact Function.update_comp_eq_of_injective _ (c.emb_strictMono β₀).injective _ _
    have hL : ∀ x, L x = Function.update (L e) β₀ (L x β₀) := by
      intro x
      funext i
      by_cases hi : i = β₀
      · subst hi; simp
      · rw [Function.update_of_ne hi]
        simp only [L]
        rw [hother x i hi, hother e i hi]
    set U := L e β₀
    set Δ := L (Complex.I • e) β₀ - Complex.I • U
    have hsplit : φ (L (Complex.I • e)) - Complex.I • φ (L e) =
        (φ (Function.update (L e) β₀ (Complex.I • U)) -
          Complex.I • φ (Function.update (L e) β₀ U)) + φ (Function.update (L e) β₀ Δ) := by
      have h1 : L (Complex.I • e) β₀ = Complex.I • U + Δ := by simp [Δ]
      have h2 : Function.update (L e) β₀ U = L e := Function.update_eq_self β₀ (L e)
      rw [hL (Complex.I • e), h1, φ.map_update_add, h2]
      abel
    have hLb : ∀ i, ‖L e i‖ ≤ (a + b * β) * ∏ r, ‖Function.update w r₀ e (c.emb i r)‖ :=
      fun i => lowerBlock_norm_le G.A G.B G.v (k' + 1) y ha hb hβ0 hβ' (c.partSize_pos i) _
    have hlen1 : 1 ≤ c.length := c.length_pos (by omega)
    have h₁ : ‖φ (Function.update (L e) β₀ (Complex.I • U)) -
        Complex.I • φ (Function.update (L e) β₀ U)‖ ≤
        Q * (a + b * β + 1) ^ (k' + 1) * D₀ * π := by
      refine (hD c.length hlen1 (c.length_le.trans hk) (L e) β₀ hβ₀ U).trans ?_
      rw [Function.update_eq_self β₀ (L e)]
      have hprod := prod_blocks_le c (Function.update w r₀ e) (L e) hγ hLb
      calc Q * D₀ * ∏ i, ‖L e i‖ ≤ Q * D₀ * ((a + b * β) ^ c.length * π) := by gcongr
        _ ≤ Q * D₀ * ((a + b * β + 1) ^ (k' + 1) * π) := by
          gcongr
          exact pow_length_le c.length_le hγ
        _ = Q * (a + b * β + 1) ^ (k' + 1) * D₀ * π := by ring
    have hΔ : ‖Δ‖ ≤ (b * μ * D₀) * ∏ r, ‖Function.update w r₀ e (c.emb β₀ r)‖ := by
      have hLx : ∀ x, L x β₀ = lowerBlock G.A G.B G.v (k' + 1) y (c.partSize β₀)
          (Function.update (w ∘ c.emb β₀) ρ x) := fun x => by simp only [L]; rw [hown x]
      have hprodeq : ∏ r, ‖Function.update w r₀ e (c.emb β₀ r)‖ =
          ∏ r, ‖Function.update (w ∘ c.emb β₀) ρ e r‖ := by
        rw [← hown e]; rfl
      simp only [Δ, U, hLx, lowerBlock]
      rw [hprodeq]
      have hApart : ((if h : c.partSize β₀ = 1 then
            G.A (Function.update (w ∘ c.emb β₀) ρ (Complex.I • e) ⟨0, by omega⟩) else 0) -
          Complex.I • (if h : c.partSize β₀ = 1 then
            G.A (Function.update (w ∘ c.emb β₀) ρ e ⟨0, by omega⟩) else 0)) = 0 := by
        by_cases hs : c.partSize β₀ = 1
        · have h0 : (⟨0, by omega⟩ : Fin (c.partSize β₀)) = ρ := Fin.ext (by omega)
          rw [dif_pos hs, dif_pos hs, h0, Function.update_self, Function.update_self, hAI,
            sub_self]
        · rw [dif_neg hs, dif_neg hs, smul_zero, sub_zero]
      have hBpart : ‖(if c.partSize β₀ < k' + 1 then G.B (iteratedFDeriv ℝ (c.partSize β₀) G.v y
            (Function.update (w ∘ c.emb β₀) ρ (Complex.I • e))) else 0) -
          Complex.I • (if c.partSize β₀ < k' + 1 then G.B (iteratedFDeriv ℝ (c.partSize β₀) G.v y
            (Function.update (w ∘ c.emb β₀) ρ e)) else 0)‖ ≤
          b * μ * D₀ * ∏ r, ‖Function.update (w ∘ c.emb β₀) ρ e r‖ := by
        by_cases hs : c.partSize β₀ < k' + 1
        · rw [if_pos hs, if_pos hs, ← hBI, ← map_sub]
          have hih := ih (c.partSize β₀) hs (c.partSize_pos β₀) (by omega) (w ∘ c.emb β₀) ρ hρ e
          calc ‖G.B _‖ ≤ ‖G.B‖ * ‖iteratedFDeriv ℝ (c.partSize β₀) G.v y
                (Function.update (w ∘ c.emb β₀) ρ (Complex.I • e)) -
                Complex.I • iteratedFDeriv ℝ (c.partSize β₀) G.v y
                (Function.update (w ∘ c.emb β₀) ρ e)‖ := G.B.le_opNorm _
            _ ≤ b * (defSeq M K a b Q β (c.partSize β₀) * D₀ *
                ∏ r, ‖Function.update (w ∘ c.emb β₀) ρ e r‖) :=
                mul_le_mul hb hih (norm_nonneg _) hb0
            _ ≤ b * (μ * D₀ * ∏ r, ‖Function.update (w ∘ c.emb β₀) ρ e r‖) := by
                gcongr
                exact defSeq_mono _ _ _ _ _ _ (by omega)
            _ = b * μ * D₀ * ∏ r, ‖Function.update (w ∘ c.emb β₀) ρ e r‖ := by ring
        · rw [if_neg hs, if_neg hs, smul_zero, sub_zero, norm_zero]
          positivity
      rw [smul_add, add_sub_add_comm, hApart, zero_add]
      exact hBpart
    have h₂ : ‖φ (Function.update (L e) β₀ Δ)‖ ≤
        M * b * μ * (a + b * β + 1) ^ (k' + 1) * D₀ * π := by
      have hprod := prod_update_blocks_le c (Function.update w r₀ e) (L e) β₀ Δ hγ
        (by positivity) hLb hΔ
      calc ‖φ (Function.update (L e) β₀ Δ)‖ ≤ ‖φ‖ * ∏ i, ‖Function.update (L e) β₀ Δ i‖ :=
            φ.le_opNorm _
        _ ≤ M * ((b * μ * D₀) * (a + b * β + 1) ^ (k' + 1) * π) :=
            mul_le_mul (hF _ hlen1 (c.length_le.trans hk)) hprod (by positivity) hM
        _ = M * b * μ * (a + b * β + 1) ^ (k' + 1) * D₀ * π := by ring
    show ‖φ (L (Complex.I • e)) - Complex.I • φ (L e)‖ ≤ _
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have := add_le_add h₁ h₂
    linarith
  -- assemble
  have hS : ‖S (Complex.I • e) - Complex.I • S e‖ ≤
      (Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
        ((Q + M * b * μ) * (a + b * β + 1) ^ (k' + 1) * D₀ * π) := by
    simp only [S, lowerSum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hg : iteratedFDeriv ℝ (k' + 1) G.v y (Function.update w r₀ (Complex.I • e)) -
      Complex.I • u = J.symm (-(S (Complex.I • e) - Complex.I • S e) -
        (J (Complex.I • u) - Complex.I • J u)) := by
    apply J.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_sub, hJD, hJD e]
    simp only [smul_neg]
    abel
  rw [hg]
  calc ‖J.symm (-(S (Complex.I • e) - Complex.I • S e) - (J (Complex.I • u) - Complex.I • J u))‖
      ≤ K * ‖-(S (Complex.I • e) - Complex.I • S e) - (J (Complex.I • u) - Complex.I • J u)‖ :=
        (J.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
    _ ≤ K * ((Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
          ((Q + M * b * μ) * (a + b * β + 1) ^ (k' + 1) * D₀ * π) + Q * D₀ * (b * (β * π))) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
        exact add_le_add hS hcomm
    _ = (K * ((Fintype.card (OrderedFinpartition (k' + 1)) : ℝ) *
          ((Q + M * b * μ) * (a + b * β + 1) ^ (k' + 1)) + Q * b * β)) * D₀ * π := by ring
    _ ≤ defSeq M K a b Q β (k' + 1) * D₀ * π := by
        gcongr
        exact le_max_right _ _

end ImplicitGraph

end Hilbert16.ImplicitRoots
