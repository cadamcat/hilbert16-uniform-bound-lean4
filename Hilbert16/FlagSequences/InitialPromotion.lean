import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.OrdinaryRemoval
import Hilbert16.FlagSequences.PromotionLog
import Hilbert16.FlagSequences.ScalarElimination
/-!
# Initial insertion of a vanishing ordinary coordinate

Linear elimination inserts its negative logarithm, and analytic exponential
substitution consumes the original ordinary slot. The insertion retains all
old free scales and creates no new dependent scale.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Actual promotion data before saturation of the newly inserted free
residual. Source: 02-flags.tex:159–188. -/
structure InitialOrdinaryPromotion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (coordinate : Fin n) extends FlagExtension A where
  old_free : ∀ i, i ∈ Set.range F.freeNode → oldNode i ∈ Set.range signature.freeNode
  dependent_origin : ∀ i, i ∉ Set.range signature.freeNode →
    ∃ a, a ∉ Set.range F.freeNode ∧ oldNode a = i
  dimension_balance : ordinaryCount + freeCount = n + k
  retainedOrdinary : {i : Fin n // i ≠ coordinate} ↪ Fin ordinaryCount
  retained_values : ∀ q i, flag.ordinary q (retainedOrdinary i) =
    A.ordinary (subsequence q) i.val
  exponent : Space scaleCount
  first : Fin scaleCount
  first_positive : 0 < exponent first
  before_first : ∀ i, i < first → exponent i = 0
  residualLinear : Space ordinaryCount →L[ℝ] ℝ
  residualConstant : ℝ
  logarithm : ∀ q, -Real.log |A.ordinary (subsequence q) coordinate| =
    (∑ i, exponent i * flag.sequence.scale q i) +
      (residualLinear (flag.ordinary q) + residualConstant)

/-- The logarithmic identity gives the exact signed exponential recovery. -/
theorem InitialOrdinaryPromotion.recovery {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {coordinate : Fin n}
    (E : InitialOrdinaryPromotion A coordinate) (sign : Bool)
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) (q : ℕ) :
    A.ordinary (E.subsequence q) coordinate = lateralSign sign * Real.exp
      (-(∑ i, E.exponent i * E.flag.sequence.scale q i) -
        (E.residualLinear (E.flag.ordinary q) + E.residualConstant)) := by
  rw [sub_eq_add_neg, ← neg_add, ← E.logarithm]
  exact (signed_exponential_recovery sign _ (hsign _)).symm

/-- The retained old ordinary slots embed after adding a residual slot and
removing the consumed slot. -/
def promotedRetainedOrdinary {n : ℕ} (coordinate : Fin (n + 1)) :
    {i : Fin (n + 1) // i ≠ coordinate} ↪ Fin (n + 1) where
  toFun i := otherOrdinaryEquiv coordinate.castSucc ⟨i.val.castSucc, by
    intro h
    exact i.property (Fin.ext (congrArg (fun j : Fin ((n + 1) + 1) => j.val) h))⟩
  inj' := by
    intro a b h
    have hab := (otherOrdinaryEquiv coordinate.castSucc).injective h
    exact Subtype.ext (Fin.ext (congrArg (fun i => i.val.val) hab))

@[simp] theorem promotedRetainedOrdinary_values {n : ℕ} (coordinate : Fin (n + 1))
    (i : {i : Fin (n + 1) // i ≠ coordinate}) :
    coordinate.castSucc.succAbove (promotedRetainedOrdinary coordinate i) = i.val.castSucc :=
  otherOrdinaryEquiv_values _ _

/-- A convergent scalar residual becomes one ordinary coordinate, replacing
the consumed old coordinate without increasing the dimension. -/
theorem initialPromotion_bounded {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F (n + 1)) (coordinate : Fin (n + 1)) (sign : Bool)
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (D : ScalarExpansion A.sequence.scale (fun q => -Real.log |A.ordinary q coordinate|))
    (L : ℝ) (hL : Tendsto D.residual atTop (𝓝 L)) :
    Nonempty (InitialOrdinaryPromotion A coordinate) := by
  classical
  let A0 := restrictFlag A D.subsequence D.strictMono
  let B := addOrdinary A0 (fun q => D.multiplier * D.residual q) (D.multiplier * L)
    (hL.const_mul D.multiplier)
  let slot : Fin ((n + 1) + 1) := coordinate.castSucc
  let last : {i : Fin ((n + 1) + 1) // i ≠ slot} :=
    ⟨Fin.last (n + 1), by
      intro h
      have hv := congrArg Fin.val h
      have hc := coordinate.isLt
      simp only [slot, Fin.val_last, Fin.val_castSucc] at hv
      omega⟩
  let residual : Space (n + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (otherOrdinaryEquiv slot last)
  let recovery := promotionRecovery sign D.coefficient residual 0
  have heval : ∀ q, residual (B.ordinary q ∘ slot.succAbove) = D.multiplier * D.residual q := by
    intro q
    simp only [residual, ContinuousLinearMap.proj_apply, Function.comp_apply,
      otherOrdinaryEquiv_values]
    simp only [last, B, addOrdinary, Fin.snoc_last]
  have hexact : ∀ q, recovery
      (Fin.append (B.ordinary q ∘ slot.succAbove) (B.sequence.scale q)) = B.ordinary q slot := by
    intro q
    simp only [recovery, promotionRecovery_append, heval, add_zero]
    simp only [B, addOrdinary, slot, Fin.snoc_castSucc, A0, restrictFlag, Function.comp_apply]
    rw [sub_eq_add_neg, ← neg_add, ← D.exact_value]
    exact signed_exponential_recovery sign _ (hsign _)
  let C := removeOrdinary B slot recovery (promotionRecovery_analytic _ _ _ _) hexact
  have hlog : ∀ q, -Real.log |A.ordinary (D.subsequence q) coordinate| =
      (∑ i, D.coefficient i * C.sequence.scale q i) + (residual (C.ordinary q) + 0) := by
    intro q
    change _ = (∑ i, D.coefficient i * A.sequence.scale (D.subsequence q) i) +
      (residual (B.ordinary q ∘ slot.succAbove) + 0)
    rw [heval, add_zero]
    exact D.exact_value q
  have hdiv := (vanishing_coordinate_log_diverges _ sign hzero hsign).comp D.strictMono.tendsto_atTop
  have hres : Tendsto (fun q => residual (C.ordinary q) + 0) atTop (𝓝 (D.multiplier * L)) := by
    change Tendsto (fun q => residual (B.ordinary q ∘ slot.succAbove) + 0) _ _
    simpa only [add_zero, heval] using hL.const_mul D.multiplier
  obtain ⟨first, hfirst, hbefore⟩ := divergent_affine_leading (orderedOfFlag C.sequence)
    _ hdiv D.coefficient _ _ hres hlog
  refine ⟨{
    scaleCount := m
    freeCount := k
    ordinaryCount := n + 1
    signature := F
    flag := C
    subsequence := D.subsequence
    strictMono := D.strictMono
    oldNode := (OrderIso.refl _).toOrderEmbedding
    old_scale := by intros; rfl
    old_dependent := by intros; assumption
    old_background := by intros; rfl
    old_coefficient := by intros; rfl
    no_new_old_terms := by intro i hi j hj; exact (hj ⟨j, rfl⟩).elim
    old_free := by intros; assumption
    dependent_origin := fun i hi => ⟨i, hi, rfl⟩
    dimension_balance := rfl
    retainedOrdinary := promotedRetainedOrdinary coordinate
    retained_values := ?_
    exponent := D.coefficient
    first := first
    first_positive := hfirst
    before_first := hbefore
    residualLinear := residual
    residualConstant := 0
    logarithm := hlog }⟩
  intro q i
  change B.ordinary q (slot.succAbove (promotedRetainedOrdinary coordinate i)) = _
  rw [promotedRetainedOrdinary_values]
  simp only [B, addOrdinary, Fin.snoc_castSucc, A0, restrictFlag, Function.comp_apply]

#print axioms InitialOrdinaryPromotion.recovery
#print axioms promotedRetainedOrdinary
#print axioms initialPromotion_bounded

end Hilbert16.FlagSequences
