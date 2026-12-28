import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerDriftProduct
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFieldTaylor
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.Pending.CoeffEvalAnalytic
import Hilbert16.OneRateLayers.Pending.CoeffMulAnalytic
import Hilbert16.OneRateLayers.Pending.EvalLastCongr
import Hilbert16.OneRateLayers.Pending.EvalLastZero
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.LayerTaylorAnalytic
import Hilbert16.OneRateLayers.Pending.LayerTaylorZero
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
import Hilbert16.OneRateLayers.Pending.StateDerivAnalytic
import Hilbert16.OneRateLayers.Pending.TimeDerivAnalytic
/-!
# The canonical solution of the layer balanced/imbalance equations

Every field monomial carries a fast factor, so the coefficient of the original
field after the formal change at a fast index only involves transform
coefficients of strictly smaller fast degree and no larger slow order. The
drift product only involves coefficients of strictly smaller fast degree,
because the transform has no fast-free part and the drift has no left-free
part. Hence the equations are triangular in `j + |μ|`: the coefficients are
built by recursion on that weight, and any other solution on an open part of
the room agrees with them.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter MvPolynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {S : LayerSpec}

/-- The canonical solution of the exact balanced/imbalance equations on the
fixed room, unique on every open part of it.
Source: `07-regular.tex:184–236`. -/
structure LayerFormalSolution (R : LayerRectification S) where
  transform : LayerFormalArray S
  drift : LayerFormalArray S
  equations : LayerFormalEquations R (layerFormalRoom R) transform drift
  analytic : ∀ (kind : Bool) j μ,
    AnalyticOnNhd ℂ (if kind then transform j μ else drift j μ) (layerFormalRoom R)
  unique : ∀ U : Set (OneRatePoint S.ordinaryDimension), IsOpen U → U ⊆ layerFormalRoom R →
    ∀ t C, LayerFormalEquations R U t C →
      ∀ j μ x, x ∈ U → t j μ x = transform j μ x ∧ C j μ x = drift j μ x

/-! ### Index bookkeeping -/

theorem layerFormalIndex_castSucc (j : ℕ) (μ : LayerFastIndex S) (i : Fin (layerFastDimension S)) :
    layerFormalIndex S j μ (Fin.castSucc i) = μ i := Fin.append_left _ _ _

theorem layerFormalIndex_last_FormalSolution (j : ℕ) (μ : LayerFastIndex S) :
    layerFormalIndex S j μ (Fin.last _) = j := by
  show Fin.append μ (fun _ : Fin 1 => j) (Fin.natAdd _ 0) = j
  exact Fin.append_right _ _ _

theorem layerFormalIndex_sum (j : ℕ) (μ : LayerFastIndex S) :
    ∑ i, layerFormalIndex S j μ i = j + additiveFastDegree μ := by
  rw [Fin.sum_univ_castSucc]
  simp only [layerFormalIndex_castSucc, layerFormalIndex_last_FormalSolution, additiveFastDegree]
  ring

theorem layerFormalPolynomial_coeff (c : LayerFormalArray S) (N : ℕ)
    (x : OneRatePoint S.ordinaryDimension) (a : Fin (layerFastDimension S + 1) →₀ ℕ) :
    (layerFormalPolynomial S c N x).coeff a =
      if ∑ i, a i ≤ N then c (a (Fin.last _)) (fun i => a (Fin.castSucc i)) x else 0 := by
  unfold layerFormalPolynomial
  rw [finiteFastPolynomial_coeff]
  rfl

theorem layerImbalance_zero : layerImbalance S 0 = 0 := by
  simp [layerImbalance, layerRightCharge, layerLeftCharge]

theorem layerLeftCharge_zero : layerLeftCharge S 0 = 0 := by
  unfold layerLeftCharge
  exact Finset.sum_eq_zero fun i _ => by
    rw [show (0 : LayerFastIndex S) (Fin.castAdd S.right.count i) = 0 from rfl, mul_zero]

/-- A balanced index with zero left charge is zero. -/
theorem eq_zero_of_balanced_leftCharge {μ : LayerFastIndex S} (hb : layerImbalance S μ = 0)
    (hl : layerLeftCharge S μ = 0) : μ = 0 := by
  have hr : layerRightCharge S μ = 0 := by
    unfold layerImbalance at hb
    have : (layerRightCharge S μ : ℤ) = layerLeftCharge S μ := sub_eq_zero.mp hb
    rw [hl] at this
    exact_mod_cast this
  have hL : ∀ i, μ (Fin.castAdd S.right.count i) = 0 := by
    intro i
    have h := (Finset.sum_eq_zero_iff.mp hl) i (Finset.mem_univ _)
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (S.left.positive i).ne'
    · exact h
  have hR : ∀ i, μ (Fin.natAdd S.left.count i) = 0 := by
    intro i
    have h := (Finset.sum_eq_zero_iff.mp hr) i (Finset.mem_univ _)
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (S.right.positive i).ne'
    · exact h
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact hL i
  · exact hR i

theorem additiveFastDegree_pos_of_ne_zero {n : ℕ} {μ : Fin n → ℕ} (h : μ ≠ 0) :
    0 < additiveFastDegree μ := by
  unfold additiveFastDegree
  by_contra hz
  apply h
  funext i
  exact (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hz)) i (Finset.mem_univ _)

/-! ### Triangularity of the composition and of the drift product -/

theorem layerFieldTaylor_support_fast (R : LayerRectification S)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerFormalRoom R) (N : ℕ) :
    ∀ ν ∈ (finiteFastPolynomial N (layerFieldTaylor R x)).support,
      ∃ i : Fin (layerFastDimension S), ν (Fin.castSucc i) ≠ 0 := by
  intro ν hν
  rw [mem_support_iff, finiteFastPolynomial_coeff] at hν
  by_contra hall
  push_neg at hall
  apply hν
  split_ifs
  · exact layerFieldTaylor_zero_fast R hx _ (fun i => hall i)
  · rfl

/-- The composition coefficient only uses transform coefficients of strictly
smaller fast degree and no larger slow order. -/
theorem layerComposition_congr (R : LayerRectification S) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ layerFormalRoom R) {t t' : LayerFormalArray S} {j : ℕ} {μ : LayerFastIndex S}
    (h : ∀ j' μ', j' ≤ j → additiveFastDegree μ' < additiveFastDegree μ →
      t j' μ' x = t' j' μ' x) :
    layerComposition R t j μ x = layerComposition R t' j μ x := by
  rw [layerComposition_eq_lastSubst, layerComposition_eq_lastSubst]
  apply eval₂_lastSubst_coeff_congr _ _ _ _ (layerFieldTaylor_support_fast R hx _)
  intro a ha hlt
  rw [layerFormalPolynomial_coeff, layerFormalPolynomial_coeff]
  split_ifs
  · apply h
    · have := ha (Fin.last _)
      simpa [layerFormalIndex_last_FormalSolution] using this
    · simpa [additiveFastDegree, layerFormalIndex_castSucc] using hlt
  · rfl

/-- The composition coefficient at the zero fast index vanishes. -/
theorem layerComposition_zero_index (R : LayerRectification S)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerFormalRoom R) (t : LayerFormalArray S)
    (j : ℕ) : layerComposition R t j 0 x = 0 := by
  rw [layerComposition_eq_lastSubst]
  apply eval₂_lastSubst_coeff_eq_zero _ _ _ (layerFieldTaylor_support_fast R hx _)
  intro i
  simp [layerFormalIndex_castSucc]

/-- State derivative of one transform coefficient. -/
def layerStateDeriv (t : LayerFormalArray S) (j : ℕ) (μ : LayerFastIndex S)
    (x : OneRatePoint S.ordinaryDimension) : ℂ :=
  deriv (fun z => t j μ (x.1, z, x.2.2)) x.2.1

/-- The drift product only uses coefficients of strictly smaller fast degree,
since the transform has no fast-free part and the drift has no left-free part. -/
theorem layerDriftProduct_congr {t t' C C' : LayerFormalArray S} {j : ℕ} {μ : LayerFastIndex S}
    {x : OneRatePoint S.ordinaryDimension}
    (h1 : ∀ j' μ', j' ≤ j → additiveFastDegree μ' < additiveFastDegree μ →
      layerStateDeriv t j' μ' x = layerStateDeriv t' j' μ' x)
    (h2 : ∀ j' μ', j' ≤ j → additiveFastDegree μ' < additiveFastDegree μ →
      C j' μ' x = C' j' μ' x)
    (h3 : ∀ j', layerStateDeriv t j' 0 x = 0) (h3' : ∀ j', layerStateDeriv t' j' 0 x = 0)
    (h4 : ∀ j', C j' 0 x = 0) (h4' : ∀ j', C' j' 0 x = 0) :
    layerDriftProduct S t C j μ x = layerDriftProduct S t' C' j μ x := by
  unfold layerDriftProduct
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  obtain ⟨a, b⟩ := ab
  rw [Finset.mem_antidiagonal] at hab
  have hsum : ∀ i, a i + b i = layerFormalIndex S j μ i := by
    intro i
    rw [← Finsupp.add_apply, hab]
    rfl
  simp only [layerFormalPolynomial_coeff]
  by_cases ha : (fun i => a (Fin.castSucc i)) = 0
  · have e1 := h3 (a (Fin.last _))
    have e2 := h3' (a (Fin.last _))
    rw [← ha] at e1 e2
    simp only [layerStateDeriv] at e1 e2
    split_ifs <;> simp [e1, e2]
  by_cases hb : (fun i => b (Fin.castSucc i)) = 0
  · have e1 := h4 (b (Fin.last _))
    have e2 := h4' (b (Fin.last _))
    rw [← hb] at e1 e2
    split_ifs <;> simp [e1, e2]
  have hfa := additiveFastDegree_pos_of_ne_zero ha
  have hfb := additiveFastDegree_pos_of_ne_zero hb
  have hdeg : additiveFastDegree (fun i => a (Fin.castSucc i)) +
      additiveFastDegree (fun i => b (Fin.castSucc i)) = additiveFastDegree μ := by
    unfold additiveFastDegree
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum, layerFormalIndex_castSucc]
  have hlast := hsum (Fin.last _)
  rw [layerFormalIndex_last_FormalSolution] at hlast
  have ea := h1 (a (Fin.last _)) (fun i => a (Fin.castSucc i)) (by omega) (by omega)
  have eb := h2 (b (Fin.last _)) (fun i => b (Fin.castSucc i)) (by omega) (by omega)
  simp only [layerStateDeriv] at ea
  rw [ea, eb]

/-! ### The recursion on the weight `j + |μ|` -/

variable (R : LayerRectification S)

/-- The drift coefficient prescribed by the balanced projection. -/
def layerNewDrift (t : LayerFormalArray S) : LayerFormalArray S := fun j μ x =>
  if layerImbalance S μ = 0 ∧ layerLeftCharge S μ ≠ 0 then layerComposition R t j μ x else 0

/-- The transform coefficient prescribed by the imbalance division. -/
def layerNewTransform (t C : LayerFormalArray S) : LayerFormalArray S := fun j μ x =>
  if layerImbalance S μ = 0 then 0 else
    (layerComposition R t j μ x - layerDriftProduct S t C j μ x -
      (if j = 0 then 0 else deriv (fun s => t (j - 1) μ (s, x.2.1, x.2.2)) x.1)) /
        (layerImbalance S μ : ℂ)

/-- Coefficients of all weights below `w`, and zero above. -/
def layerStage : ℕ → LayerFormalArray S × LayerFormalArray S
  | 0 => (fun _ _ _ => 0, fun _ _ _ => 0)
  | w + 1 =>
    ((fun j μ => if j + additiveFastDegree μ = w then
        layerNewTransform R (layerStage w).1 (layerStage w).2 j μ else (layerStage w).1 j μ),
     (fun j μ => if j + additiveFastDegree μ = w then
        layerNewDrift R (layerStage w).1 j μ else (layerStage w).2 j μ))

/-- The canonical transform. -/
def layerCanonicalTransform : LayerFormalArray S := fun j μ =>
  (layerStage R (j + additiveFastDegree μ + 1)).1 j μ

/-- The canonical drift. -/
def layerCanonicalDrift : LayerFormalArray S := fun j μ =>
  (layerStage R (j + additiveFastDegree μ + 1)).2 j μ

theorem layerStage_stable : ∀ w j μ, j + additiveFastDegree μ < w →
    (layerStage R w).1 j μ = layerCanonicalTransform R j μ ∧
      (layerStage R w).2 j μ = layerCanonicalDrift R j μ := by
  intro w
  induction w with
  | zero => intro j μ h; omega
  | succ w ih =>
    intro j μ h
    by_cases hw : j + additiveFastDegree μ = w
    · simp [layerCanonicalTransform, layerCanonicalDrift, hw]
    · have hlt : j + additiveFastDegree μ < w := by omega
      simp only [layerStage, hw, if_false]
      exact ih j μ hlt

theorem layerCanonicalTransform_eq (j : ℕ) (μ : LayerFastIndex S) :
    layerCanonicalTransform R j μ = layerNewTransform R
      (layerStage R (j + additiveFastDegree μ)).1 (layerStage R (j + additiveFastDegree μ)).2 j μ := by
  simp [layerCanonicalTransform, layerStage]

theorem layerCanonicalDrift_eq (j : ℕ) (μ : LayerFastIndex S) :
    layerCanonicalDrift R j μ = layerNewDrift R (layerStage R (j + additiveFastDegree μ)).1 j μ := by
  simp [layerCanonicalDrift, layerStage]

theorem layerStage_zero_index : ∀ w j, (layerStage R w).1 j 0 = (fun _ => 0) ∧
    (layerStage R w).2 j 0 = (fun _ => 0) := by
  intro w
  induction w with
  | zero => intro j; exact ⟨rfl, rfl⟩
  | succ w ih =>
    intro j
    by_cases hw : j + additiveFastDegree (0 : LayerFastIndex S) = w
    · simp only [layerStage, hw, if_true]
      refine ⟨?_, ?_⟩
      · funext x; simp [layerNewTransform, layerImbalance_zero]
      · funext x; simp [layerNewDrift, layerLeftCharge_zero]
    · simp only [layerStage, hw, if_false]
      exact ih j

theorem layerCanonical_zero_index (j : ℕ) :
    layerCanonicalTransform R j 0 = (fun _ => 0) ∧ layerCanonicalDrift R j 0 = (fun _ => 0) :=
  layerStage_zero_index R _ j

theorem layerStateDeriv_of_zero {t : LayerFormalArray S} {j : ℕ} {μ : LayerFastIndex S}
    (h : t j μ = fun _ => 0) (x : OneRatePoint S.ordinaryDimension) :
    layerStateDeriv t j μ x = 0 := by
  simp [layerStateDeriv, h]

/-! ### The canonical coefficients solve the equations -/

theorem layerCanonical_equations :
    LayerFormalEquations R (layerFormalRoom R) (layerCanonicalTransform R)
      (layerCanonicalDrift R) := by
  -- agreement of the stage with the canonical arrays at lower weights
  have hlow : ∀ (j : ℕ) (μ : LayerFastIndex S) (j' : ℕ) (μ' : LayerFastIndex S), j' ≤ j →
      additiveFastDegree μ' < additiveFastDegree μ →
      (layerStage R (j + additiveFastDegree μ)).1 j' μ' = layerCanonicalTransform R j' μ' ∧
      (layerStage R (j + additiveFastDegree μ)).2 j' μ' = layerCanonicalDrift R j' μ' :=
    fun j μ j' μ' h1 h2 => layerStage_stable R _ j' μ' (by omega)
  -- the three ingredients evaluated on the stage agree with the canonical ones
  have hcomp : ∀ j μ x, x ∈ layerFormalRoom R →
      layerComposition R (layerStage R (j + additiveFastDegree μ)).1 j μ x =
        layerComposition R (layerCanonicalTransform R) j μ x := fun j μ x hx =>
    layerComposition_congr R hx fun j' μ' h1 h2 => by rw [(hlow j μ j' μ' h1 h2).1]
  have hdrift : ∀ j μ x,
      layerDriftProduct S (layerStage R (j + additiveFastDegree μ)).1
        (layerStage R (j + additiveFastDegree μ)).2 j μ x =
      layerDriftProduct S (layerCanonicalTransform R) (layerCanonicalDrift R) j μ x := by
    intro j μ x
    apply layerDriftProduct_congr
    · intro j' μ' h1 h2; simp only [layerStateDeriv]; rw [(hlow j μ j' μ' h1 h2).1]
    · intro j' μ' h1 h2; rw [(hlow j μ j' μ' h1 h2).2]
    · intro j'; exact layerStateDeriv_of_zero (layerStage_zero_index R _ j').1 x
    · intro j'; exact layerStateDeriv_of_zero (layerCanonical_zero_index R j').1 x
    · intro j'; rw [(layerStage_zero_index R _ j').2]
    · intro j'; rw [(layerCanonical_zero_index R j').2]
  have hslow : ∀ (j : ℕ) (μ : LayerFastIndex S), j ≠ 0 →
      (layerStage R (j + additiveFastDegree μ)).1 (j - 1) μ = layerCanonicalTransform R (j - 1) μ :=
    fun j μ hj => (layerStage_stable R _ (j - 1) μ (by omega)).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j μ x _ hb
    rw [layerCanonicalTransform_eq]
    simp [layerNewTransform, hb]
  · intro j μ x _ h
    rw [layerCanonicalDrift_eq]
    simp only [layerNewDrift]
    rw [if_neg]
    rintro ⟨hb, hl⟩
    rcases h with h | h
    · exact hl h
    · exact h hb
  · intro j μ x hx
    rw [layerCanonicalDrift_eq]
    simp only [layerNewDrift]
    by_cases hb : layerImbalance S μ = 0
    · by_cases hl : layerLeftCharge S μ = 0
      · have hμ := eq_zero_of_balanced_leftCharge hb hl
        subst hμ
        simp [hl, layerComposition_zero_index R hx]
      · rw [if_pos ⟨hb, hl⟩, if_pos hb, hcomp j μ x hx]
    · rw [if_neg (fun h => hb h.1), if_neg hb]
  · intro j μ x hx hb
    rw [layerCanonicalTransform_eq]
    simp only [layerNewTransform, if_neg hb]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hb), hcomp j μ x hx, hdrift j μ x]
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, if_false]
      rw [hslow j μ hj]

/-! ### Analyticity -/

theorem layerStage_analytic : ∀ w j μ,
    AnalyticOnNhd ℂ ((layerStage R w).1 j μ) (layerFormalRoom R) ∧
      AnalyticOnNhd ℂ ((layerStage R w).2 j μ) (layerFormalRoom R) := by
  have hVo : IsOpen (layerFormalRoom R) := oneRateBox_isOpen _ _ _ _ _
  intro w
  induction w with
  | zero => intro j μ; exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩
  | succ w ih =>
    intro j μ
    have hcomp : AnalyticOnNhd ℂ (fun x => layerComposition R (layerStage R w).1 j μ x)
        (layerFormalRoom R) := by
      have := analyticOnNhd_coeff_eval₂_lastSubst (V := layerFormalRoom R)
        (j + additiveFastDegree μ) (j + additiveFastDegree μ) (fun ν x => layerFieldTaylor R x ν)
        (fun ν x => (layerStage R w).1 (ν (Fin.last _)) (fun i => ν (Fin.castAdd 1 i)) x)
        (fun ν => layerFieldTaylor_analytic R ν) (fun ν => (ih _ _).1)
        (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ))
      exact this
    have hprod : AnalyticOnNhd ℂ (fun x => layerDriftProduct S (layerStage R w).1
        (layerStage R w).2 j μ x) (layerFormalRoom R) := by
      have := analyticOnNhd_coeff_mul_finiteFast (V := layerFormalRoom R)
        (j + additiveFastDegree μ)
        (fun ν x => deriv (fun z => (layerStage R w).1 (ν (Fin.last _))
          (fun i => ν (Fin.castAdd 1 i)) (x.1, z, x.2.2)) x.2.1)
        (fun ν x => (layerStage R w).2 (ν (Fin.last _)) (fun i => ν (Fin.castAdd 1 i)) x)
        (fun ν => analyticOnNhd_stateDeriv hVo (ih _ _).1) (fun ν => (ih _ _).2)
        (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ))
      exact this
    have hslow : AnalyticOnNhd ℂ (fun x : OneRatePoint S.ordinaryDimension =>
        if j = 0 then (0 : ℂ) else deriv (fun s => (layerStage R w).1 (j - 1) μ (s, x.2.1, x.2.2)) x.1)
        (layerFormalRoom R) := by
      by_cases hj : j = 0
      · simp only [hj, if_true]; exact analyticOnNhd_const
      · simp only [hj, if_false]; exact analyticOnNhd_timeDeriv hVo (ih _ _).1
    by_cases hw : j + additiveFastDegree μ = w
    · simp only [layerStage, hw, if_true]
      refine ⟨?_, ?_⟩
      · by_cases hb : layerImbalance S μ = 0
        · have : layerNewTransform R (layerStage R w).1 (layerStage R w).2 j μ = fun _ => 0 := by
            funext x; simp [layerNewTransform, hb]
          rw [this]; exact analyticOnNhd_const
        · have : layerNewTransform R (layerStage R w).1 (layerStage R w).2 j μ = fun x =>
              (layerComposition R (layerStage R w).1 j μ x -
                layerDriftProduct S (layerStage R w).1 (layerStage R w).2 j μ x -
                (if j = 0 then 0 else deriv (fun s => (layerStage R w).1 (j - 1) μ
                  (s, x.2.1, x.2.2)) x.1)) / (layerImbalance S μ : ℂ) := by
            funext x; simp [layerNewTransform, hb]
          rw [this]
          intro x hx
          exact (((hcomp x hx).sub (hprod x hx)).sub (hslow x hx)).div_const
      · by_cases hc : layerImbalance S μ = 0 ∧ layerLeftCharge S μ ≠ 0
        · have : layerNewDrift R (layerStage R w).1 j μ = fun x =>
              layerComposition R (layerStage R w).1 j μ x := by
            funext x; simp only [layerNewDrift, if_pos hc]
          rw [this]; exact hcomp
        · have : layerNewDrift R (layerStage R w).1 j μ = fun _ => 0 := by
            funext x; simp only [layerNewDrift, if_neg hc]
          rw [this]; exact analyticOnNhd_const
    · simp only [layerStage, hw, if_false]
      exact ih j μ

/-! ### Uniqueness on open parts of the room -/

theorem stateDeriv_congr_of_eqOn {U : Set (OneRatePoint S.ordinaryDimension)} (hU : IsOpen U)
    {f g : OneRatePoint S.ordinaryDimension → ℂ} (hfg : EqOn f g U)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ U) :
    deriv (fun z => f (x.1, z, x.2.2)) x.2.1 = deriv (fun z => g (x.1, z, x.2.2)) x.2.1 := by
  have hc : Continuous fun z : ℂ => (x.1, z, x.2.2) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hmem : (fun z : ℂ => (x.1, z, x.2.2)) ⁻¹' U ∈ 𝓝 x.2.1 :=
    (hU.preimage hc).mem_nhds (by simpa using hx)
  exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset hmem fun z hz => hfg hz)

theorem timeDeriv_congr_of_eqOn {U : Set (OneRatePoint S.ordinaryDimension)} (hU : IsOpen U)
    {f g : OneRatePoint S.ordinaryDimension → ℂ} (hfg : EqOn f g U)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ U) :
    deriv (fun s => f (s, x.2.1, x.2.2)) x.1 = deriv (fun s => g (s, x.2.1, x.2.2)) x.1 := by
  have hc : Continuous fun s : ℂ => (s, x.2.1, x.2.2) :=
    continuous_id.prodMk continuous_const
  have hmem : (fun s : ℂ => (s, x.2.1, x.2.2)) ⁻¹' U ∈ 𝓝 x.1 :=
    (hU.preimage hc).mem_nhds (by simpa using hx)
  exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset hmem fun z hz => hfg hz)

theorem layerCanonical_unique {U : Set (OneRatePoint S.ordinaryDimension)} (hU : IsOpen U)
    (hUV : U ⊆ layerFormalRoom R) (t C : LayerFormalArray S) (h : LayerFormalEquations R U t C) :
    ∀ j μ x, x ∈ U → t j μ x = layerCanonicalTransform R j μ x ∧
      C j μ x = layerCanonicalDrift R j μ x := by
  have hcan := layerCanonical_equations R
  suffices H : ∀ w, ∀ j μ, j + additiveFastDegree μ = w → ∀ x ∈ U,
      t j μ x = layerCanonicalTransform R j μ x ∧ C j μ x = layerCanonicalDrift R j μ x from
    fun j μ x hx => H _ j μ rfl x hx
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro j μ hw x hx
    have hxV := hUV hx
    have hlow : ∀ j' μ', j' ≤ j → additiveFastDegree μ' < additiveFastDegree μ →
        EqOn (t j' μ') (layerCanonicalTransform R j' μ') U ∧
          EqOn (C j' μ') (layerCanonicalDrift R j' μ') U := fun j' μ' h1 h2 =>
      ⟨fun y hy => (ih _ (by omega) j' μ' rfl y hy).1, fun y hy => (ih _ (by omega) j' μ' rfl y hy).2⟩
    have hcomp : layerComposition R t j μ x = layerComposition R (layerCanonicalTransform R) j μ x :=
      layerComposition_congr R hxV fun j' μ' h1 h2 => (hlow j' μ' h1 h2).1 hx
    have hCeq : C j μ x = layerCanonicalDrift R j μ x := by
      rw [h.drift_equation j μ x hx, hcan.drift_equation j μ x hxV, hcomp]
    refine ⟨?_, hCeq⟩
    by_cases hb : layerImbalance S μ = 0
    · rw [h.transform_balanced j μ x hx hb, hcan.transform_balanced j μ x hxV hb]
    · have hΔ : (layerImbalance S μ : ℂ) ≠ 0 := by exact_mod_cast hb
      have e1 := h.transform_equation j μ x hx hb
      have e2 := hcan.transform_equation j μ x hxV hb
      have hdrift : layerDriftProduct S t C j μ x =
          layerDriftProduct S (layerCanonicalTransform R) (layerCanonicalDrift R) j μ x := by
        apply layerDriftProduct_congr
        · intro j' μ' h1 h2
          exact stateDeriv_congr_of_eqOn hU (hlow j' μ' h1 h2).1 hx
        · intro j' μ' h1 h2
          exact (hlow j' μ' h1 h2).2 hx
        · intro j'
          unfold layerStateDeriv
          rw [stateDeriv_congr_of_eqOn hU (g := fun _ => 0)
            (fun y hy => h.transform_balanced j' 0 y hy layerImbalance_zero) hx]
          simp
        · intro j'; exact layerStateDeriv_of_zero (layerCanonical_zero_index R j').1 x
        · intro j'; exact h.drift_support j' 0 x hx (Or.inl layerLeftCharge_zero)
        · intro j'; rw [(layerCanonical_zero_index R j').2]
      have hslow : (if j = 0 then 0 else deriv (fun s => t (j - 1) μ (s, x.2.1, x.2.2)) x.1) =
          (if j = 0 then 0 else deriv (fun s => layerCanonicalTransform R (j - 1) μ
            (s, x.2.1, x.2.2)) x.1) := by
        by_cases hj : j = 0
        · simp [hj]
        · simp only [hj, if_false]
          exact timeDeriv_congr_of_eqOn hU
            (fun y hy => (ih _ (by omega) (j - 1) μ rfl y hy).1) hx
      rw [hcomp, hdrift, hslow, ← e2] at e1
      exact mul_left_cancel₀ hΔ e1

/-- The balanced/imbalance equations of the actual rectified field have a
canonical analytic solution on the fixed room: induct on the total fast
degree, then on the slow order; every field monomial has a fast factor and
nonzero imbalances are nonzero integers. Source: `07-regular.tex:184–236`. -/
theorem exists_layerFormalSolution (R : LayerRectification S) : Nonempty (LayerFormalSolution R) :=
  ⟨{ transform := layerCanonicalTransform R
     drift := layerCanonicalDrift R
     equations := layerCanonical_equations R
     analytic := fun kind j μ => by
       cases kind
       · exact (layerStage_analytic R _ j μ).2
       · exact (layerStage_analytic R _ j μ).1
     unique := fun U hU hUV t C h => layerCanonical_unique R hU hUV t C h }⟩

end Hilbert16.OneRateLayers
