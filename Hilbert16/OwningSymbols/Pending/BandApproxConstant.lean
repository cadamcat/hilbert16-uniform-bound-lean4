import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.Pending.JetBoundConst
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.BandApproxCongr
import Hilbert16.OwningSymbols.Pending.BandApproxLater
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.PacketCalculus.BelowSideScale
/-!
# Band approximation of a constant

Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/- Proof sketch. `TailSeries.constant C D i hi κ = later (CoefTail.const _ _ _ 0 κ)`, whose function is
`liftedConstant _ _ κ` (representatives at every lift, domain everywhere; value `κ`). Apply
`bandApprox_later` (growth `JetBound` of a constant: `jetBound_const`, `G = ‖κ‖`), then
`BandApprox.congr`: `repValue` of `liftedConstant κ` is the constant function `κ`.
Tools: `Re Z_{i,i} ≥ 1` at ready fringe points from `displayedGrowth_point A a
(BandRoom.fringe_subset_belowSide _ hz) hr` with `displayedGrowthThreshold A`
(ExponentialMonomial/DisplayedFamilyGrowth.lean; provenance
`displayedGrowthThreshold_expressions`); thresholds are concatenations of comparison
lists; jet algebra `jetBound_add`, `jetBound_mul`, `jetBound_exp`, `jetBound_const_mul`
(ExponentialMonomial/Pending/JetBound*.lean), `JetBound.mono/of_le`; germ equality of jets
`complexIndependentJet_congr` (ImplicitRoots/Defects.lean) and `representative_jet_eq`
(PacketCalculus/LiftedEvaluation.lean); representatives of sums and products are
`AddRep`s (`liftedAdd`, PacketCalculus/ArithmeticCore.lean; `liftedMul`,
OwningSymbols/LiftedConstants.lean); jets of `W^a` with any loss `δ > 0`:
`transitionWeightJet_family_small_loss` (PacketCalculus/Pending/PolySourceAlgebra.lean),
after identifying `bandWeight` jets with `transitionWeightJet` (ExponentialMonomial/
MonomialEstimates.lean) through `representative_jet_eq` on the band logarithm (both
read `C.logarithm sign i i` at the lift of band `i`, `(E a).logarithm_lift`); a coefficient
outside the support vanishes on its domains (`TailSeries.absent_value`). -/
/-- Logarithms past `720 * commonBound + 1`, using only expressions of the family. -/
private def constantGrowthThreshold (A : ControlledPacketTests F b W ι) : RateThreshold m :=
  ⟨List.ofFn fun j : Fin m => (RateExpression.logarithm j, 720 * A.commonBound + 1)⟩

private theorem constantGrowthThreshold_family :
    FamilyThreshold A (constantGrowthThreshold A) := by
  intro e he
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  obtain ⟨t, ht, ht1⟩ := A.logarithm_comparisons j
  exact ⟨t, ht, ht1.symm⟩

private theorem constantGrowthThreshold_log {a : ι} {u : ℝ}
    (hr : (constantGrowthThreshold A).Ready (A.test a).path u) (j : Fin m) :
    720 * A.commonBound + 1 ≤ (A.test a).path.referenceLog j u := by
  have hmem : (RateExpression.logarithm j, 720 * A.commonBound + 1) ∈
      (constantGrowthThreshold A).comparisons := List.mem_ofFn.mpr ⟨j, rfl⟩
  simpa [RateExpression.eval] using hr _ hmem

/-- On the owning fringe, past that threshold, `Re Z_{i,i} ≥ 1`. -/
private theorem constantGrowth_scale {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i)
    (hr : (constantGrowthThreshold A).Ready (A.test a).path z.re) :
    1 ≤ (((A.test a).geometry.determination sign i).scale i z).re :=
  one_le_belowSide_scale (A.test a).geometry (BandRoom.fringe_subset_belowSide _ hz.1)
    (A.geometry_bound a) (constantGrowthThreshold_log hr i)

private theorem constant_coef_fn (κ : ℂ) (sign : Bool) :
    ((TailSeries.constant C D i hi κ).coef 0).fn sign = liftedConstant Tag (n + k) κ := by
  classical
  dsimp [TailSeries.constant, TailSeries.later]
  split
  · rw [CoefTail.cast_fn]
    rfl
  · rename_i h
    exact absurd rfl h

private theorem constant_value_eq (κ : ℂ) {g : LiftedFunction Tag (n + k)}
    (h : g = liftedConstant Tag (n + k) κ) (r : g.Representative) :
    g.value r = fun _ => κ := by
  cases h
  rfl

private theorem constant_mem_terms (κ : ℂ) (c₀ a : ℝ) :
    a ∈ (TailSeries.constant C D i hi κ).terms c₀ ↔ a = 0 ∧ a < c₀ := by
  rw [TailSeries.mem_terms]
  simp [TailSeries.constant, TailSeries.later, Set.mem_singleton_iff]

private theorem constant_terms_nonpos (κ : ℂ) {c₀ : ℝ} (h : ¬ 0 < c₀) :
    (TailSeries.constant C D i hi κ).terms c₀ = ∅ := by
  refine Finset.eq_empty_of_forall_notMem ?_
  intro a ha
  have hmem := (constant_mem_terms κ c₀ a).mp ha
  exact h (hmem.1 ▸ hmem.2)

private theorem bandWeight_zero {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) lift x) (y : ComplexSpace (n + k)) :
    bandWeight ρ (0 : ℝ) y = 1 := by
  unfold bandWeight
  rw [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]

/-- A constant is approximated by the constant series. -/
theorem bandApprox_constant (κ : ℂ) {N : ℕ} {η c : ℝ} (hη : 0 ≤ η) :
    BandApprox A E (fun _ _ _ _ => κ) (TailSeries.constant C D i hi κ) N η c := by
  refine {
    smooth := ?_
    reps := ?_
    coef_growth := ?_
    approx := ?_ }
  · intro _ _ _ _
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, contDiffOn_const⟩
  · intro c' hc' _hlt a sign z _hz
    have hc0 : c' = 0 := by
      simpa [TailSeries.constant, TailSeries.later, Set.mem_singleton_iff] using hc'
    subst hc0
    exact ⟨RepresentativeAt.cast (constant_coef_fn κ sign).symm
      { representative := (E a).lift sign ⟨i.val + 1, hi⟩
        contains := by simp [liftedConstant]
        same_lift := by simp [liftedConstant] }⟩
  · intro c' hc' _hlt
    refine ⟨‖κ‖, constantGrowthThreshold A, constantGrowthThreshold_family, ?_⟩
    intro a sign z hz hr r
    have hc0 : c' = 0 := by
      simpa [TailSeries.constant, TailSeries.later, Set.mem_singleton_iff] using hc'
    subst hc0
    set Y := (((A.test a).geometry.determination sign i).scale i z).re
    have hY : 1 ≤ Y := constantGrowth_scale hz hr
    have hfun := constant_value_eq κ (constant_coef_fn κ sign) r.representative
    rw [hfun]
    refine (jetBound_const κ ((A.test a).input z) N).mono ?_
    calc ‖κ‖ = ‖κ‖ * 1 := (mul_one _).symm
      _ ≤ ‖κ‖ * Real.exp (η * Y) :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hη (zero_le_one.trans hY)))
          (norm_nonneg _)
  · intro c₀ _hc₀
    refine ⟨‖κ‖, constantGrowthThreshold A, constantGrowthThreshold_family, ?_⟩
    intro a sign z hz hr ρ r
    set Y := (((A.test a).geometry.determination sign i).scale i z).re
    have hY : 1 ≤ Y := constantGrowth_scale hz hr
    have hrem : (fun y => κ - ∑ c' ∈ ((TailSeries.constant C D i hi κ).terms c₀).attach,
        bandWeight ρ c'.1 y *
          (((TailSeries.constant C D i hi κ).coef c'.1).fn sign).value
            (r c'.1 c'.2).representative y) =
        fun _ => if 0 < c₀ then 0 else κ := by
      funext y
      by_cases hlt : 0 < c₀
      · rw [ite_eq_left hlt]
        have hmem : (0 : ℝ) ∈ (TailSeries.constant C D i hi κ).terms c₀ :=
          (constant_mem_terms κ c₀ 0).mpr ⟨rfl, hlt⟩
        let term : {x // x ∈ (TailSeries.constant C D i hi κ).terms c₀} → ℂ :=
          fun c' => bandWeight ρ c'.1 y *
            (((TailSeries.constant C D i hi κ).coef c'.1).fn sign).value
              (r c'.1 c'.2).representative y
        have hsum : ∑ c' ∈ ((TailSeries.constant C D i hi κ).terms c₀).attach, term c' =
            term ⟨0, hmem⟩ :=
          Finset.sum_eq_single_of_mem ⟨0, hmem⟩ (Finset.mem_attach _ _) fun b _hb hbne => by
            have hb0 : b.1 = 0 := ((constant_mem_terms κ c₀ b.1).mp b.2).1
            exact (hbne (Subtype.ext hb0)).elim
        have hv : (((TailSeries.constant C D i hi κ).coef 0).fn sign).value
            (r 0 hmem).representative y = κ :=
          congrFun (constant_value_eq κ (constant_coef_fn κ sign) (r 0 hmem).representative) y
        have hterm : term ⟨0, hmem⟩ =
            bandWeight ρ (0 : ℝ) y *
              (((TailSeries.constant C D i hi κ).coef 0).fn sign).value
                (r 0 hmem).representative y := rfl
        rw [show ∑ c' ∈ ((TailSeries.constant C D i hi κ).terms c₀).attach,
              bandWeight ρ c'.1 y *
                (((TailSeries.constant C D i hi κ).coef c'.1).fn sign).value
                  (r c'.1 c'.2).representative y = term ⟨0, hmem⟩ from hsum,
          hterm, bandWeight_zero ρ y, hv, one_mul, sub_self]
      · rw [ite_eq_right hlt]
        have hsum0 : ∑ c' ∈ ((TailSeries.constant C D i hi κ).terms c₀).attach,
            bandWeight ρ c'.1 y *
              (((TailSeries.constant C D i hi κ).coef c'.1).fn sign).value
                (r c'.1 c'.2).representative y = (0 : ℂ) := by
          refine Finset.sum_eq_zero ?_
          intro c' _
          exact (Finset.notMem_empty c'.1 ((constant_terms_nonpos κ hlt) ▸ c'.2)).elim
        rw [hsum0, sub_zero]
    rw [hrem]
    by_cases hlt : 0 < c₀
    · have hfun : (fun _ : ComplexSpace (n + k) => if 0 < c₀ then (0 : ℂ) else κ) =
          fun _ => 0 := funext fun _ => ite_eq_left hlt
      rw [hfun]
      refine (jetBound_const (0 : ℂ) ((A.test a).input z) N).mono ?_
      calc ‖(0 : ℂ)‖ = 0 := norm_zero
        _ ≤ ‖κ‖ * Real.exp (-(c₀ - η) * Y) :=
          mul_nonneg (norm_nonneg κ) (Real.exp_nonneg _)
    · have hfun : (fun _ : ComplexSpace (n + k) => if 0 < c₀ then (0 : ℂ) else κ) =
          fun _ => κ := funext fun _ => ite_eq_right hlt
      rw [hfun]
      refine (jetBound_const κ ((A.test a).input z) N).mono ?_
      have hc₀ : c₀ ≤ 0 := not_lt.mp hlt
      have hfac : 0 ≤ -(c₀ - η) := by
        rw [neg_sub]
        exact add_nonneg hη (neg_nonneg.mpr hc₀)
      calc ‖κ‖ = ‖κ‖ * 1 := (mul_one _).symm
        _ ≤ ‖κ‖ * Real.exp (-(c₀ - η) * Y) :=
          mul_le_mul_of_nonneg_left
            (Real.one_le_exp (mul_nonneg hfac (zero_le_one.trans hY))) (norm_nonneg _)

end Hilbert16.OwningSymbols
