import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.MainPath
import Hilbert16.BoxKernels.PowerNozero.Pending.RatWeight
import Hilbert16.PowerAnnuli.Long.LongFactor
import Hilbert16.PowerAnnuli.Long.Pending.LongLayerRoom
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-!
# One-rate layer specs of long power passages

The monomials of a long passage are the coefficient `A T u_L^{m-1}` (clock
rate one) and the profiles `χ_j T^{a_j} u_L^{β_j}` with `a_j ≠ 0`; a profile
with `a_j = 0` is a monomial with zero coefficient and its constant joins the
ordinary block. A common denominator of the clock powers turns the rates into
positive integer weights. At every state center and ordinary center of a
compact set of realized centers, both orientations give a box layer spec of
the long factor with fixed radii. The one-rate layer point of a passage
carries the decaying monomials at their amplitude ends, the start state and
the ordinary block with the profile constants.
Source: 10-terminal.tex:160-194, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Metric

variable {r k : ℕ}

/-- The clock rates of the monomials: one for the coefficient, then the profile
clock powers (zero for time-constant profiles). -/
def lmRate (aq : Fin r → ℚ) : Fin (r + 1) → ℚ := Fin.cons 1 aq

/-- The state exponents of the monomials. -/
def lmSexp (e : ℝ) (β : Fin r → ℝ) : Fin (r + 1) → ℝ := Fin.cons e β

/-- The monomial coefficients: the amplitude, then the profile coefficients of
profiles with nonzero clock power. -/
def lmCoef (aq : Fin r → ℚ) (B : ℝ) (χ : Space r) : Space (r + 1) :=
  Fin.cons B (fun j => if aq j = 0 then 0 else χ j)

/-- The monomial values at a logarithmic clock `l`, normalized at the
logarithmic state `v`. -/
def lmVal (aq : Fin r → ℚ) (e : ℝ) (β : Fin r → ℝ) (B : ℝ) (χ : Space r) (l v : ℝ) :
    Space (r + 1) := fun i =>
  lmCoef aq B χ i * Real.exp ((lmRate aq i : ℝ) * l + lmSexp e β i * v)

/-- The constants of the time-constant profiles, normalized at `v`. -/
def lmConst (aq : Fin r → ℚ) (β : Fin r → ℝ) (χ : Space r) (v : ℝ) : Space r := fun j =>
  if aq j = 0 then χ j * Real.exp (β j * v) else 0

/-- The common denominator of the clock powers. -/
def lmDen (aq : Fin r → ℚ) : ℕ := ∏ j, (aq j).den

theorem lmDen_pos (aq : Fin r → ℚ) : 0 < lmDen aq :=
  Finset.prod_pos fun j _ => (aq j).den_pos

/-- The weights of the monomials. -/
def lmWeight (aq : Fin r → ℚ) : Fin (r + 1) → ℕ :=
  Fin.cons (lmDen aq) (fun j => if aq j = 0 then 1 else (aq j).num.natAbs * (lmDen aq / (aq j).den))

theorem lmWeight_pos (aq : Fin r → ℚ) (i : Fin (r + 1)) : 0 < lmWeight aq i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [lmWeight] using lmDen_pos aq
  · simp only [lmWeight, Fin.cons_succ]
    split_ifs with h
    · exact one_pos
    · exact (rat_weight _ h _ (lmDen_pos aq)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))).1

theorem lmWeight_eq (aq : Fin r → ℚ) (i : Fin (r + 1)) (hi : lmRate aq i ≠ 0) :
    (lmWeight aq i : ℝ) = (lmDen aq : ℝ) * |(lmRate aq i : ℝ)| := by
  revert hi
  refine Fin.cases ?_ (fun j => ?_) i
  · intro _; simp [lmWeight, lmRate]
  · intro hi
    simp only [lmRate, Fin.cons_succ] at hi
    simp only [lmWeight, lmRate, Fin.cons_succ, if_neg hi]
    exact (rat_weight _ hi _ (lmDen_pos aq) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))).2

/-- A time-constant monomial has zero coefficient. -/
theorem lmCoef_of_rate_zero (aq : Fin r → ℚ) (B : ℝ) (χ : Space r) (i : Fin (r + 1))
    (hi : lmRate aq i = 0) : lmCoef aq B χ i = 0 := by
  revert hi
  refine Fin.cases ?_ (fun j => ?_) i
  · intro h; simp [lmRate] at h
  · intro h
    simp only [lmRate, Fin.cons_succ] at h
    simp [lmCoef, h]

/-- The room data of the long layer specs of a passage family. -/
structure LongRoom (r k : ℕ) where
  F : BoundedAnalyticField (k + r + 1)
  R₀ : ℝ
  R₀_pos : 0 < R₀
  ordSet : Set (Space k)
  room : ∀ O ∈ ordSet, ball (cellCenter (r := r) O) (2 * R₀) ⊆ F.domain
  aq : Fin r → ℚ
  e : ℝ
  β : Fin r → ℝ
  εc : ℝ
  M : ℝ
  Y : ℝ
  Z : ℝ
  ρs : ℝ
  ρp : ℝ
  ρm : ℝ
  ρs_pos : 0 < ρs
  ρs_le : ρs ≤ 1 / 2
  ρp_pos : 0 < ρp
  ρp_le : ρp ≤ R₀
  ρm_pos : 0 < ρm
  Z_ge : Y + 2 ≤ Z
  hε : ∀ j, εc * Real.exp (2 * |β j|) < R₀ / 2
  hsmall : ∀ j, (2 * ρm + ρp) * Real.exp (|β j| * (Y + 2)) < R₀ / 2

namespace LongRoom

variable (W : LongRoom r k)

/-- The long factor of the family. -/
def factor : BoundedAnalyticField (k + r + r + 1) := longFactor W.F W.e W.β W.Z

/-- The realized centers: state, ordinary block and profile constants. -/
def centerSet : Set (ℝ × Space k × Space r) :=
  {c | |c.1| ≤ W.Y ∧ c.2.1 ∈ closure W.ordSet ∧ ‖c.2.1‖ ≤ W.M ∧
    ∀ j, |c.2.2 j| * Real.exp (W.β j * c.1) ≤ W.εc}

theorem centerSet_isCompact : IsCompact W.centerSet := by
  have hc1 : Continuous (fun c : ℝ × Space k × Space r => c.1) := continuous_fst
  have hc2 : Continuous (fun c : ℝ × Space k × Space r => c.2.1) := continuous_fst.comp continuous_snd
  have hc3 : ∀ j, Continuous (fun c : ℝ × Space k × Space r => c.2.2 j) := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have hclosed : IsClosed W.centerSet := by
    have h1 : IsClosed {c : ℝ × Space k × Space r | |c.1| ≤ W.Y} :=
      isClosed_le hc1.abs continuous_const
    have h2 : IsClosed {c : ℝ × Space k × Space r | c.2.1 ∈ closure W.ordSet} :=
      isClosed_closure.preimage hc2
    have h3 : IsClosed {c : ℝ × Space k × Space r | ‖c.2.1‖ ≤ W.M} :=
      isClosed_le hc2.norm continuous_const
    have h4 : IsClosed {c : ℝ × Space k × Space r |
        ∀ j, |c.2.2 j| * Real.exp (W.β j * c.1) ≤ W.εc} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun j => isClosed_le
        ((hc3 j).abs.mul (Real.continuous_exp.comp (continuous_const.mul hc1))) continuous_const
    have : W.centerSet = {c : ℝ × Space k × Space r | |c.1| ≤ W.Y} ∩
        ({c | c.2.1 ∈ closure W.ordSet} ∩ ({c | ‖c.2.1‖ ≤ W.M} ∩
          {c | ∀ j, |c.2.2 j| * Real.exp (W.β j * c.1) ≤ W.εc})) := by
      ext c; simp [centerSet]
    rw [this]
    exact h1.inter (h2.inter (h3.inter h4))
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  set K : ℝ := max W.Y (max W.M (|W.εc| * ∑ j, Real.exp (|W.β j| * W.Y))) with hK
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨K, fun c hc => ?_⟩
  obtain ⟨hy, -, hM, hcj⟩ := hc
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (le_trans hy (le_max_left _ _))
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [Real.norm_eq_abs]; exact le_trans hy (le_max_left _ _)
  · exact le_trans hM (le_trans (le_max_left _ _) (le_max_right _ _))
  · refine (pi_norm_le_iff_of_nonneg hK0).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    have h1 := hcj j
    have hE : Real.exp (-(|W.β j| * W.Y)) ≤ Real.exp (W.β j * c.1) := by
      apply Real.exp_le_exp.mpr
      have : |W.β j * c.1| ≤ |W.β j| * W.Y := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
      linarith [neg_abs_le (W.β j * c.1)]
    have h2 : |c.2.2 j| * Real.exp (-(|W.β j| * W.Y)) ≤ |W.εc| :=
      le_trans (mul_le_mul_of_nonneg_left hE (abs_nonneg _)) (le_trans h1 (le_abs_self _))
    have h3 : |c.2.2 j| ≤ |W.εc| * Real.exp (|W.β j| * W.Y) := by
      have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (|W.β j| * W.Y)).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
    have h4 : |W.εc| * Real.exp (|W.β j| * W.Y) ≤ |W.εc| * ∑ j, Real.exp (|W.β j| * W.Y) :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => Real.exp (|W.β j| * W.Y))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j)) (abs_nonneg _)
    exact le_trans h3 (le_trans h4 (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- The box layer data of an orientation at a center. -/
def layerAt (σ : ℝ) (c : ℝ × Space k × Space r) (hc : c ∈ W.centerSet) :
    BoxLayerData r (k + r) where
  weight := lmWeight W.aq
  weight_pos := lmWeight_pos W.aq
  κ := (lmDen W.aq : ℝ) * σ
  factor := W.factor
  Amax := 2 * W.ρm
  Amax_pos := by have := W.ρm_pos; positivity
  stateCenter := c.1
  stateRadius := W.ρs
  stateRadius_pos := W.ρs_pos
  slack := W.ρs
  slack_pos := W.ρs_pos
  parameterCenter := Fin.append c.2.1 c.2.2
  parameterRadius := W.ρp
  parameterRadius_pos := W.ρp_pos
  profileRadius := W.ρm
  profileRadius_pos := W.ρm_pos
  room := fun t z E H η _ hE hH hz hη =>
    long_layer_room W.F W.R₀ W.ordSet W.room W.R₀_pos W.e W.β W.εc W.Y W.Z W.ρs W.ρp W.ρm _
      W.ρm_pos W.ρs_le W.ρp_le W.Z_ge W.hε W.hsmall c.1 c.2.1 c.2.2 hc.1 hc.2.1 hc.2.2.2
      t z E H η hE hH hz hη

end LongRoom

/-- The one-rate layer point of a long passage between the logarithmic clocks
`l₁, l₂`, normalized at the logarithmic state `v`, with start state `y₁`. -/
def longPoint (L : BoxLayerData r (k + r)) (aq : Fin r → ℚ) (e : ℝ) (β : Fin r → ℝ)
    (D σ B : ℝ) (χ : Space r) (O : Space k) (l₁ l₂ v y₁ : ℝ) : LayerPoint L.spec :=
  (layerEquiv (r + 1) (r + 1) (k + r)).symm
    ((σ * (l₂ - l₁)) / D,
     fun i => if σ * (lmRate aq i : ℝ) < 0 then lmVal aq e β B χ l₁ v i else 0,
     fun i => if σ * (lmRate aq i : ℝ) < 0 then 0 else lmVal aq e β B χ l₂ v i,
     y₁, Fin.append O (lmConst aq β χ v))

section Proj

variable (L : BoxLayerData r (k + r)) (aq : Fin r → ℚ) (e : ℝ) (β : Fin r → ℝ)
  (D σ B : ℝ) (χ : Space r) (O : Space k) (l₁ l₂ v y₁ : ℝ)

theorem longPoint_apply : layerEquiv (r + 1) (r + 1) (k + r) (longPoint L aq e β D σ B χ O l₁ l₂ v y₁) =
    ((σ * (l₂ - l₁)) / D,
     fun i => if σ * (lmRate aq i : ℝ) < 0 then lmVal aq e β B χ l₁ v i else 0,
     fun i => if σ * (lmRate aq i : ℝ) < 0 then 0 else lmVal aq e β B χ l₂ v i,
     y₁, Fin.append O (lmConst aq β χ v)) :=
  (layerEquiv (r + 1) (r + 1) (k + r)).apply_symm_apply _

@[simp] theorem longPoint_rate :
    layerRate _ _ _ (longPoint L aq e β D σ B χ O l₁ l₂ v y₁) = (σ * (l₂ - l₁)) / D :=
  congrArg (fun w => w.1) (longPoint_apply L aq e β D σ B χ O l₁ l₂ v y₁)

@[simp] theorem longPoint_left :
    layerLeft _ _ _ (longPoint L aq e β D σ B χ O l₁ l₂ v y₁) =
      fun i => if σ * (lmRate aq i : ℝ) < 0 then lmVal aq e β B χ l₁ v i else 0 :=
  congrArg (fun w => w.2.1) (longPoint_apply L aq e β D σ B χ O l₁ l₂ v y₁)

@[simp] theorem longPoint_right :
    layerRight _ _ _ (longPoint L aq e β D σ B χ O l₁ l₂ v y₁) =
      fun i => if σ * (lmRate aq i : ℝ) < 0 then 0 else lmVal aq e β B χ l₂ v i :=
  congrArg (fun w => w.2.2.1) (longPoint_apply L aq e β D σ B χ O l₁ l₂ v y₁)

@[simp] theorem longPoint_input :
    layerInput _ _ _ (longPoint L aq e β D σ B χ O l₁ l₂ v y₁) = y₁ :=
  congrArg (fun w => w.2.2.2.1) (longPoint_apply L aq e β D σ B χ O l₁ l₂ v y₁)

@[simp] theorem longPoint_param :
    layerParam _ _ _ (longPoint L aq e β D σ B χ O l₁ l₂ v y₁) = Fin.append O (lmConst aq β χ v) :=
  congrArg (fun w => w.2.2.2.2) (longPoint_apply L aq e β D σ B χ O l₁ l₂ v y₁)

end Proj

/-- A monomial is the sum of its two layer profiles at every intermediate
clock, in logarithmic form. -/
theorem lm_layer_sum {c ρ σ D l₁ l₂ l : ℝ} (hσ : σ * σ = 1) (hD : 0 < D) (hρ : σ * ρ ≠ 0)
    (hL : σ * (l₂ - l₁) ≠ 0) :
    (if σ * ρ < 0 then c * Real.exp (ρ * l₁) else 0) *
        Real.exp (-(D * |ρ|) * ((σ * (l₂ - l₁)) / D) *
          ((σ * l - σ * l₁) / (σ * l₂ - σ * l₁))) +
      (if σ * ρ < 0 then 0 else c * Real.exp (ρ * l₂)) *
        Real.exp (-(D * |ρ|) * ((σ * (l₂ - l₁)) / D) *
          (1 - (σ * l - σ * l₁) / (σ * l₂ - σ * l₁))) =
      c * Real.exp (ρ * l) := by
  have h := mono_layer_sum (c := c) (ρ := ρ) (σ := σ) (D := D) (τ₁ := Real.exp l₁)
    (τ₂ := Real.exp l₂) (τ := Real.exp l) hσ hD (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    hρ (by rwa [Real.log_exp, Real.log_exp])
  have hp : ∀ x : ℝ, Real.rpow (Real.exp x) ρ = Real.exp (ρ * x) := fun x => by
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, mul_comm]
  simp only [Real.log_exp, hp] at h
  exact h

#print axioms LongRoom.layerAt
#print axioms LongRoom.centerSet_isCompact
#print axioms lm_layer_sum

end Hilbert16.PowerAnnuli
