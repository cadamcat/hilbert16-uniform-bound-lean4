import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
/-! # Formulas read through a selection of coordinates

Re-indexing the ordinary and free inputs of a formula into a larger
chart evaluates the original formula on the selected coordinates,
including every derivative node. Source: `05-elimination.tex:241–245,
264–293,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {count n n' m k k' : ℕ}

/-- The coordinates selected by an ordinary and a free embedding. -/
def selectIndex (σ : Fin n → Fin n') (τ : Fin k → Fin k') : Fin (n + k) → Fin (n' + k') :=
  Fin.addCases (fun j => Fin.castAdd k' (σ j)) (fun l => Fin.natAdd n' (τ l))

/-- Read the selected coordinates. -/
def select (σ : Fin n → Fin n') (τ : Fin k → Fin k') : Space (n' + k') →L[ℝ] Space (n + k) :=
  coordinateSelector (selectIndex σ τ)

@[simp] theorem select_ordinary (σ : Fin n → Fin n') (τ : Fin k → Fin k') (x : Space (n' + k'))
    (j : Fin n) : select σ τ x (Fin.castAdd k j) = x (Fin.castAdd k' (σ j)) := by
  simp only [select, coordinateSelector_apply, selectIndex, Fin.addCases_left]

@[simp] theorem select_free (σ : Fin n → Fin n') (τ : Fin k → Fin k') (x : Space (n' + k'))
    (l : Fin k) : select σ τ x (Fin.natAdd n l) = x (Fin.natAdd n' (τ l)) := by
  simp only [select, coordinateSelector_apply, selectIndex, Fin.addCases_right]

theorem selectIndex_injective {σ : Fin n → Fin n'} {τ : Fin k → Fin k'}
    (hσ : Function.Injective σ) (hτ : Function.Injective τ) :
    Function.Injective (selectIndex σ τ) := by
  intro i i'
  induction i using Fin.addCases with
  | left j =>
    induction i' using Fin.addCases with
    | left j' =>
      intro eq
      simp only [selectIndex, Fin.addCases_left] at eq
      exact congrArg _ (hσ (Fin.castAdd_injective _ _ eq))
    | right l' =>
      intro eq
      simp only [selectIndex, Fin.addCases_left, Fin.addCases_right] at eq
      have v := congrArg Fin.val eq
      have := (σ j).isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at v
      omega
  | right l =>
    induction i' using Fin.addCases with
    | left j' =>
      intro eq
      simp only [selectIndex, Fin.addCases_left, Fin.addCases_right] at eq
      have v := congrArg Fin.val eq
      have := (σ j').isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at v
      omega
    | right l' =>
      intro eq
      simp only [selectIndex, Fin.addCases_right] at eq
      exact congrArg _ (hτ (Fin.natAdd_injective _ _ eq))

/-- A selection of distinct coordinates maps a coordinate vector of a
selected coordinate to the corresponding coordinate vector. -/
theorem select_single {σ : Fin n → Fin n'} {τ : Fin k → Fin k'}
    (hσ : Function.Injective σ) (hτ : Function.Injective τ) (i : Fin (n + k)) :
    select σ τ (Pi.single (selectIndex σ τ i) 1) = Pi.single i 1 := by
  funext i'
  simp only [select, coordinateSelector_apply]
  by_cases h : i' = i
  · subst h
    simp
  · rw [Pi.single_eq_of_ne ((selectIndex_injective hσ hτ).ne h),
      Pi.single_eq_of_ne h]

/-- Fill the unselected coordinates by those of a fixed point. -/
def fill (σ : Fin n → Fin n') (τ : Fin k → Fin k') (x : Space (n' + k')) (y : Space (n + k)) :
    Space (n' + k') := fun i =>
  by classical exact if h : ∃ j, selectIndex σ τ j = i then y h.choose else x i

theorem select_fill {σ : Fin n → Fin n'} {τ : Fin k → Fin k'}
    (hσ : Function.Injective σ) (hτ : Function.Injective τ) (x : Space (n' + k'))
    (y : Space (n + k)) : select σ τ (fill σ τ x y) = y := by
  funext j
  have ex : ∃ j', selectIndex σ τ j' = selectIndex σ τ j := ⟨j, rfl⟩
  simp only [select, coordinateSelector_apply, fill, dif_pos ex]
  exact congrArg y (selectIndex_injective hσ hτ ex.choose_spec)

theorem fill_select (σ : Fin n → Fin n') (τ : Fin k → Fin k') (x : Space (n' + k')) :
    fill σ τ x (select σ τ x) = x := by
  funext i
  simp only [fill]
  split_ifs with h
  · simp only [select, coordinateSelector_apply]
    exact congrArg x h.choose_spec
  · rfl

theorem differentiable_fill (σ : Fin n → Fin n') (τ : Fin k → Fin k') (x : Space (n' + k')) :
    Differentiable ℝ (fill σ τ x) := by
  classical
  refine differentiable_pi.2 fun i => ?_
  by_cases h : ∃ j, selectIndex σ τ j = i
  · simp only [fill, dif_pos h]
    exact differentiable_apply _
  · simp only [fill, dif_neg h]
    exact differentiable_const _

/-- The derivative of a function read through a selection, in the
direction of a selected coordinate. -/
theorem fderiv_select {σ : Fin n → Fin n'} {τ : Fin k → Fin k'}
    (hσ : Function.Injective σ) (hτ : Function.Injective τ) (g : Space (n + k) → ℝ)
    (x : Space (n' + k')) (i : Fin (n + k)) :
    fderiv ℝ (g ∘ select σ τ) x (Pi.single (selectIndex σ τ i) 1) =
      fderiv ℝ g (select σ τ x) (Pi.single i 1) := by
  by_cases hg : DifferentiableAt ℝ g (select σ τ x)
  · rw [fderiv_comp x hg (select σ τ).differentiableAt, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.fderiv, select_single hσ hτ]
  · have not : ¬ DifferentiableAt ℝ (g ∘ select σ τ) x := by
      intro hc
      apply hg
      have eq : g = (g ∘ select σ τ) ∘ fill σ τ x := by
        funext y
        simp only [Function.comp_apply, select_fill hσ hτ]
      rw [eq]
      refine DifferentiableAt.comp _ ?_ (differentiable_fill σ τ x _)
      rwa [fill_select]
    rw [fderiv_zero_of_not_differentiableAt not, fderiv_zero_of_not_differentiableAt hg]
    rfl

/-- A formula re-indexed into a larger chart is the original formula
read through the selection. -/
theorem eval_select {σ : Fin n → Fin n'} {τ : Fin k → Fin k'}
    (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (base : Fin count → Space (n + k) → ℝ) (scale : Space (n + k) → Space m) :
    ∀ f : PacketFormula count n m k,
      PacketFormula.eval (fun l => base l ∘ select σ τ) (scale ∘ select σ τ) (f.map id σ τ id) =
        PacketFormula.eval base scale f ∘ select σ τ
  | .base _ => rfl
  | .ordinary j => by
      funext x
      simp only [PacketFormula.map, PacketFormula.eval, Function.comp_apply, select_ordinary]
  | .const _ => rfl
  | .monomial _ => rfl
  | .add f g => by
      funext x
      simp only [PacketFormula.map, PacketFormula.eval, Function.comp_apply]
      rw [congrFun (eval_select hσ hτ base scale f) x, congrFun (eval_select hσ hτ base scale g) x]
      rfl
  | .mul f g => by
      funext x
      simp only [PacketFormula.map, PacketFormula.eval, Function.comp_apply]
      rw [congrFun (eval_select hσ hτ base scale f) x, congrFun (eval_select hσ hτ base scale g) x]
      rfl
  | .deriv j f => by
      funext x
      simp only [PacketFormula.map, PacketFormula.eval, Function.comp_apply]
      rw [eval_select hσ hτ base scale f]
      have e := fderiv_select hσ hτ (PacketFormula.eval base scale f) x (Fin.castAdd k j)
      simp only [selectIndex, Fin.addCases_left] at e
      exact e
  | .freeDeriv l f => by
      funext x
      simp only [PacketFormula.map, PacketFormula.eval, Function.comp_apply]
      rw [eval_select hσ hτ base scale f]
      have e := fderiv_select hσ hτ (PacketFormula.eval base scale f) x (Fin.natAdd n l)
      simp only [selectIndex, Fin.addCases_right] at e
      exact e
  | .analytic _ G _ args => by
      funext x
      simp only [PacketFormula.map, PacketFormula.eval, Function.comp_apply]
      congr 2
      funext i
      rw [congrFun (eval_select hσ hτ base scale (args i)) x]
      rfl

#print axioms select_single
#print axioms select_fill
#print axioms fderiv_select
#print axioms eval_select

end Hilbert16.CleanRoom
