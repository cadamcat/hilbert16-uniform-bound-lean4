import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.FreeScaleInsertion
import Hilbert16.FlagSequences.InitialPromotion
import Hilbert16.FlagSequences.OrdinaryRemoval
import Hilbert16.FlagSequences.PromotionLog
import Hilbert16.FlagSequences.ScalarElimination
import Hilbert16.PackageProofs.FiniteSaturation.ExactTransport
import Hilbert16.Separation.Flags
/-!
# The divergent residual of an ordinary promotion

A positive unbounded residual is inserted at its actual ordered cut. The
consumed coordinate is recovered analytically and removed from the ordinary
chart, retaining every other coordinate and every old free scale.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- An unbounded scalar residual contributes a free scale, while the consumed
ordinary coordinate is removed by its signed exponential recovery formula.
Source: 02-flags.tex:159–188. -/
theorem initialPromotion_unbounded {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F (n + 1)) (coordinate : Fin (n + 1)) (sign : Bool)
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (D : ScalarExpansion A.sequence.scale (fun q => -Real.log |A.ordinary q coordinate|))
    (hp : ∀ q, 0 < D.residual q) (hd : Tendsto D.residual atTop atTop)
    (cut : ℕ) (hcut : cut ≤ m)
    (hbefore : ∀ i : Fin m, i.val < cut → Tendsto
      (fun q => D.residual q / A.sequence.scale (D.subsequence q) i) atTop (𝓝 0))
    (hafter : ∀ i : Fin m, cut ≤ i.val → Tendsto
      (fun q => A.sequence.scale (D.subsequence q) i / D.residual q) atTop (𝓝 0)) :
    Nonempty (InitialOrdinaryPromotion A coordinate) := by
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
    logarithm := hlog }⟩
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

/-- The actual initial promotion exists for every signed nonzero ordinary
coordinate tending to zero, with exact conservation of ordinary plus free
dimension. Source: 02-flags.tex:159–188. -/
theorem initial_ordinary_promotion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (coordinate : Fin n) (sign : Bool)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
    Nonempty (InitialOrdinaryPromotion A coordinate) := by
  cases n with
  | zero => exact coordinate.elim0
  | succ n =>
    obtain ⟨D⟩ := scalar_elimination A.sequence.scale
      (fun q => -Real.log |A.ordinary q coordinate|)
      A.sequence.positive A.sequence.diverges A.sequence.hierarchy
    rcases D.residual_kind with ⟨L, hL⟩ | ⟨hp, hd, cut, hcut, hbefore, hafter⟩
    · exact initialPromotion_bounded A coordinate sign hsign hzero D L hL
    · exact initialPromotion_unbounded A coordinate sign hsign hzero D hp hd cut hcut hbefore hafter

#print axioms initialPromotion_unbounded
#print axioms initial_ordinary_promotion

end Hilbert16.FlagSequences
