import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.Tools.UnitResidualExpansion
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.FreeScaleInsertion
import Hilbert16.FlagSequences.HeightDecisions
import Hilbert16.FlagSequences.InitialPromotion
import Hilbert16.FlagSequences.OrdinaryRemoval
import Hilbert16.FlagSequences.PromotionLog
import Hilbert16.FlagSequences.PromotionResidual
import Hilbert16.FlagSequences.PromotionSelection
import Hilbert16.FlagSequences.ScalarElimination
import Hilbert16.PackageProofs.FiniteSaturation.ExactTransport
import Hilbert16.Separation.Flags
/-! # The initial normalized residual of a scalar promotion

The scalar promotion adds either one ordinary residual read by its
coordinate projection or one positive free residual with a unit
modulus coefficient. Source: `02-flags.tex:159–188`,
`05-elimination.tex:103–117,138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The selected residual of the initial scalar expansion. -/
def InitialOrdinaryPromotion.NormalizedResidual {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {coordinate : Fin n} (E : InitialOrdinaryPromotion A coordinate) : Prop :=
  (E.scaleCount = m ∧ E.ordinaryCount = n ∧ ∃ j : Fin E.ordinaryCount,
    j ∉ range E.retainedOrdinary ∧ E.residualLinear = ContinuousLinearMap.proj j ∧ E.residualConstant = 0) ∨
  (E.ordinaryCount+1 = n ∧ ∃ j : Fin E.scaleCount,
    j ∉ range E.oldNode ∧ (∀ l, l ∉ range E.oldNode → l = j) ∧
    j ∈ range E.signature.freeNode ∧ |E.exponent j| = 1 ∧
    E.residualLinear = 0 ∧ E.residualConstant = 0)

theorem initialPromotion_bounded_shape {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F (n + 1)) (coordinate : Fin (n + 1)) (sign : Bool)
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (D : ScalarExpansion A.sequence.scale (fun q => -Real.log |A.ordinary q coordinate|))
    (L : ℝ) (hL : Tendsto D.residual atTop (𝓝 L)) :
    ∃ E : InitialOrdinaryPromotion A coordinate, E.NormalizedResidual := by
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
    logarithm := hlog },?_⟩
  · intro q i
    change B.ordinary q (slot.succAbove (promotedRetainedOrdinary coordinate i)) = _
    rw [promotedRetainedOrdinary_values]
    simp only [B, addOrdinary, Fin.snoc_castSucc, A0, restrictFlag, Function.comp_apply]
  · refine Or.inl ⟨rfl,rfl,otherOrdinaryEquiv slot last,?_,rfl,rfl⟩
    rintro ⟨i,eq⟩
    change promotedRetainedOrdinary coordinate i = otherOrdinaryEquiv slot last at eq
    have e := promotedRetainedOrdinary_values coordinate i
    rw [eq,otherOrdinaryEquiv_values] at e
    have val := congrArg (fun z : Fin ((n+1)+1) => z.val) e
    change n+1 = i.val.val at val
    have := i.val.isLt
    omega

theorem initialPromotion_unbounded_shape {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F (n + 1)) (coordinate : Fin (n + 1)) (sign : Bool)
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (D : ScalarExpansion A.sequence.scale (fun q => -Real.log |A.ordinary q coordinate|))
    (hp : ∀ q, 0 < D.residual q) (hd : Tendsto D.residual atTop atTop)
    (cut : ℕ) (hcut : cut ≤ m)
    (hbefore : ∀ i : Fin m, i.val < cut → Tendsto
      (fun q => D.residual q / A.sequence.scale (D.subsequence q) i) atTop (𝓝 0))
    (hafter : ∀ i : Fin m, cut ≤ i.val → Tendsto
      (fun q => A.sequence.scale (D.subsequence q) i / D.residual q) atTop (𝓝 0))
    (unit : |D.multiplier| = 1) :
    ∃ E : InitialOrdinaryPromotion A coordinate, E.NormalizedResidual := by
  classical
  let p : Fin (m + 1) := ⟨cut, by omega⟩
  let A0 := restrictFlag A D.subsequence D.strictMono
  let B := insertFreeFlag A0 D.residual p hp hd hbefore hafter
  let c : Space (m + 1) := p.insertNth D.multiplier D.coefficient
  let recovery := promotionRecovery sign c (0 : Space n →L[ℝ] ℝ) 0
  have heq : ∀ q, -Real.log |A.ordinary (D.subsequence q) coordinate| =
      ∑ i, c i * B.sequence.scale q i := by
    intro q
    rw [Fin.sum_univ_succAbove _ p]
    simp only [c, B, insertFreeFlag, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have he := D.exact_value q
    change _ = _ + ∑ i, D.coefficient i * A.sequence.scale (D.subsequence q) i
    linarith
  have hexact : ∀ q, recovery
      (Fin.append (B.ordinary q ∘ coordinate.succAbove) (B.sequence.scale q)) =
        B.ordinary q coordinate := by
    intro q
    simp only [recovery, promotionRecovery_append, zero_apply, add_zero, sub_zero]
    rw [← heq]
    exact signed_exponential_recovery sign _ (hsign _)
  let C := removeOrdinary B coordinate recovery (promotionRecovery_analytic _ _ _ _) hexact
  have hlog : ∀ q, -Real.log |A.ordinary (D.subsequence q) coordinate| =
      (∑ i, c i * C.sequence.scale q i) +
        ((0 : Space n →L[ℝ] ℝ) (C.ordinary q) + 0) := by
    intro q
    simpa only [C, removeOrdinary_scale, zero_apply, add_zero] using heq q
  have hdiv := (vanishing_coordinate_log_diverges _ sign hzero hsign).comp D.strictMono.tendsto_atTop
  obtain ⟨first, hfirst, hlead⟩ := divergent_affine_leading (orderedOfFlag C.sequence)
    _ hdiv c (fun _ => 0) 0 tendsto_const_nhds (by
      intro q
      simpa only [C, removeOrdinary_scale, orderedOfFlag, Function.comp_apply, add_zero] using heq q)
  refine ⟨{
    scaleCount := m + 1
    freeCount := (insertedFreeSet F p).card
    ordinaryCount := n
    signature := insertedSignature F p
    flag := C
    subsequence := D.subsequence
    strictMono := D.strictMono
    oldNode := Fin.succAboveOrderEmb p
    old_scale := ?_
    old_dependent := ?_
    old_background := ?_
    old_coefficient := ?_
    no_new_old_terms := ?_
    old_free := ?_
    dependent_origin := ?_
    dimension_balance := ?_
    retainedOrdinary := (otherOrdinaryEquiv coordinate).toEmbedding
    retained_values := ?_
    exponent := c
    first := first
    first_positive := hfirst
    before_first := hlead
    residualLinear := 0
    residualConstant := 0
    logarithm := hlog },?_⟩
  · intro q i
    change C.sequence.scale q (p.succAbove i) = _
    simp only [C, removeOrdinary_scale, B, insertFreeFlag, Fin.insertNth_apply_succAbove,
      A0, restrictFlag, Function.comp_apply]
  · intro i hi hf
    exact hi ((insertedSignature_free_old F p i).mp hf)
  · intro q i hi
    change C.sequence.background q (p.succAbove i) = _
    simp only [C, removeOrdinary_scale, B, insertFreeFlag, Fin.insertNth_apply_succAbove,
      A0, restrictFlag, Function.comp_apply]
  · intro i hi j
    change (insertedSignature F p).coefficient (p.succAbove i) (p.succAbove j) = _
    simp only [insertedSignature_coefficient, insertedCoefficient, Fin.insertNth_apply_succAbove]
  · intro i hi j hj
    cases j using Fin.succAboveCases p with
    | x => simp [insertedCoefficient]
    | p j => exact (hj ⟨j, rfl⟩).elim
  · intro i hi
    exact (insertedSignature_free_old F p i).mpr hi
  · intro i hi
    cases i using Fin.succAboveCases p with
    | x => exact (hi (insertedSignature_free_new F p)).elim
    | p i => exact ⟨i, fun h => hi ((insertedSignature_free_old F p i).mpr h), rfl⟩
  · have hcount := inserted_free_card F p
    omega
  · intro q i
    change A.ordinary (D.subsequence q) (coordinate.succAbove (otherOrdinaryEquiv coordinate i)) = _
    rw [otherOrdinaryEquiv_values]

  · refine Or.inr ⟨rfl,p,?_,?_,?_,?_,rfl,rfl⟩
    · rintro ⟨i,eq⟩
      exact Fin.succAbove_ne p i eq
    · intro j fresh
      cases j using Fin.succAboveCases p with
      | x => rfl
      | p i => exact (fresh ⟨i,rfl⟩).elim
    · exact insertedSignature_free_new F p
    · change |c p| = 1
      rw [show c = p.insertNth D.multiplier D.coefficient from rfl,Fin.insertNth_apply_same]
      exact unit

/-- Height selection preserves the normalized residual data of the
actual initial scalar promotion. -/
theorem heightSelected_initial_normalized_promotion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (coordinate : Fin n) (sign : Bool)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
    ∃ E : InitialOrdinaryPromotion A coordinate, HeightSeparated E.flag.sequence ∧ E.NormalizedResidual := by
  obtain ⟨E,shape⟩ : ∃ E : InitialOrdinaryPromotion A coordinate, E.NormalizedResidual := by
    cases n with
    | zero => exact coordinate.elim0
    | succ n =>
      obtain ⟨D,unit⟩ := scalar_elimination_unit A.sequence.scale (fun q => -Real.log |A.ordinary q coordinate|)
        A.sequence.positive A.sequence.diverges A.sequence.hierarchy
      rcases D.residual_kind with ⟨L,hL⟩ | ⟨hp,hd,cut,hcut,hbefore,hafter⟩
      · exact initialPromotion_bounded_shape A coordinate sign hsign hzero D L hL
      · exact initialPromotion_unbounded_shape A coordinate sign hsign hzero D hp hd cut hcut hbefore hafter unit
  obtain ⟨σ,hσ,hselected⟩ := exists_heightSeparated_subsequence E.flag.sequence
  exact ⟨E.reindex σ hσ,hselected,shape⟩

#print axioms initialPromotion_bounded_shape
#print axioms initialPromotion_unbounded_shape
#print axioms heightSelected_initial_normalized_promotion

end Hilbert16.FlagSequences
