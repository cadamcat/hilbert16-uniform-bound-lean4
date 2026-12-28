import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.Pending.FastSeriesAnalytic
import Hilbert16.AdditiveB.Pending.FastSeriesBound
import Hilbert16.AdditiveB.Pending.FormalCoeffsAnalytic
import Hilbert16.AdditiveB.Pending.FormalDerivAnalytic
import Hilbert16.AdditiveB.Pending.FormalEntryAnalytic
import Hilbert16.AdditiveB.Pending.FormalSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal series record from the fixed-side tail bounds -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem additiveBFormalBox_subset (S : AdditiveBSpec) {ρ₁ ρ₂ o₁ o₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (ho : o₁ ≤ o₂) :
    additiveBFormalBox S ρ₁ o₁ ⊆ additiveBFormalBox S ρ₂ o₂ := fun _ hx =>
  ⟨hx.1.trans_le hρ, hx.2.trans_le ho⟩

private theorem additiveBFormalBox_isOpen (S : AdditiveBSpec) (r₁ r₂ : ℝ) :
    IsOpen (additiveBFormalBox S r₁ r₂) := by
  have hprofiles : Continuous (fun x : AdditiveBSlowArguments S =>
      ‖fun i : Fin (S.slow.count + 1) =>
        x (Fin.castAdd (1 + S.ordinaryDimension) i)‖) := by
    fun_prop
  have hordinary : Continuous (fun x : AdditiveBSlowArguments S =>
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖) := by
    fun_prop
  rw [additiveBFormalBox]
  exact (hprofiles.isOpen_preimage (Iio r₁) isOpen_Iio).inter
    (hordinary.isOpen_preimage (Iio r₂) isOpen_Iio)

private theorem single_tail_coeff_le {k : ℕ} {M : (Fin k → ℕ) → ℝ} {ρ K : ℝ} {n : Fin k → ℕ}
    (hρ : 0 < ρ) (hM : ∀ ν, 0 ≤ M ν)
    (hsum : Summable fun ν => M ν * ρ ^ additiveFastDegree ν)
    (hK : (∑' ν, M ν * ρ ^ additiveFastDegree ν) ≤ K) :
    M n ≤ K / ρ ^ additiveFastDegree n := by
  have hw : 0 < ρ ^ additiveFastDegree n := pow_pos hρ _
  have hterm : M n * ρ ^ additiveFastDegree n ≤ ∑' ν, M ν * ρ ^ additiveFastDegree ν :=
    hsum.le_tsum n fun ν _ => mul_nonneg (hM ν) (pow_nonneg hρ.le _)
  exact (le_div_iff₀ hw).2 (hterm.trans hK)

private theorem gevrey_single_bound {K w : ℝ} {j : ℕ} (hK : 0 ≤ K) :
    (K ^ (j + 1) * (j.factorial : ℝ)) / w ≤ (K * max 1 w⁻¹) ^ (j + 1) * (j.factorial : ℝ) := by
  let t : ℝ := max 1 w⁻¹
  have ht1 : 1 ≤ t := le_max_left _ _
  have htw : w⁻¹ ≤ t := le_max_right _ _
  have hpow : t ≤ t ^ (j + 1) := le_self_pow₀ ht1 (Nat.succ_ne_zero j)
  have hKpow : 0 ≤ K ^ (j + 1) := pow_nonneg hK _
  have hmul : K ^ (j + 1) / w ≤ (K * t) ^ (j + 1) := by
    calc
      K ^ (j + 1) / w = K ^ (j + 1) * w⁻¹ := div_eq_mul_inv _ _
      _ ≤ K ^ (j + 1) * t ^ (j + 1) := mul_le_mul_of_nonneg_left (htw.trans hpow) hKpow
      _ = (K * t) ^ (j + 1) := (mul_pow K t (j + 1)).symm
  calc
    (K ^ (j + 1) * (j.factorial : ℝ)) / w
      = (K ^ (j + 1) / w) * (j.factorial : ℝ) := mul_div_right_comm _ _ _
    _ ≤ (K * t) ^ (j + 1) * (j.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)

private def entryConstant (S : AdditiveBSpec) (K : Bool → AdditiveBTailRequest S → ℕ → ℝ)
    (f₀ : ℝ) (e : AdditiveBSlowEntry S) : ℝ :=
  let m : Fin S.left.count → ℕ := fun i => e.index (Fin.castAdd S.right.count i)
  let n : Fin S.right.count → ℕ := fun i => e.index (Fin.natAdd S.left.count i)
  let w₀ : ℝ := f₀ ^ additiveFastDegree n
  K e.transform (.left m) e.stateOrder * max 1 w₀⁻¹

/- Proof sketch. Radii `ρ, o, f`; coefficient `residualFormalCoeffs S`; supports from
`residualFormalCoeffs_support`. The box `additiveBFormalBox S (4ρ) (4o)` is open and lies in
`additiveBFormalBox S (4ρ₀) (4o₀)`, which lies in the field box (`hbox`, `hobox`; boxes are
monotone in both radii). `analytic`: `analyticOnNhd_additiveBFormalEntry` on the field box with
`analyticOnNhd_residualFormalCoeffs`, restricted (`AnalyticOnNhd.mono`). Tails: `choose` the data
of `htail` as functions `K kind r d`, `M kind r d`; `tailConstant := K`, `formalMajorant := M`;
`formal_majorizes` by box monotonicity; `formal_summable` and `formal_tail_gevrey` at `f ≤ f₀` by
comparison (`f ^ |ν| ≤ f₀ ^ |ν|`, `Summable.of_nonneg_of_le`, `tsum_le_tsum`).
`formalTail kind r d j y := ∑' ν, entry(ν) y.1 * fastMonomial y.2 ν`; `formal_tail_sum` from
`fastSeries_bound` (summable, `Summable.hasSum`); `formal_tail_analytic` from `fastSeries_analytic`
(open box, analytic terms, bound `M`, summability at `f`; note its `ρ ^ |ν| * M ν` order).
`gevrey`/`constant`: an entry `⟨kind, μ, d⟩` is the term `ν = residualRightPart`-style split of the
row request `.left m` with `m` the left part of `μ` (`Fin.append_castAdd_natAdd`), so
`‖entry‖ ≤ M j ν ≤ (Σ_ν' M j ν' f₀^{|ν'|}) / f₀^{|ν|} ≤ (K · max 1 f₀⁻¹ ^ |ν|)^{j+1} j!`;
`constant length entries := 1 + Σ_e K_e · max 1 (f₀⁻¹) ^ |ν_e|` over the finite list. -/
/-- Fixed-side tail majorants with Gevrey sums on larger rooms inside the field box give the
formal series record on any smaller rooms, with the formal residual coefficients.
Source: `06-additive.tex:285–316,416–560`. -/
theorem residual_formal_series_of_tails (S : AdditiveBSpec) {ρ o f ρ₀ o₀ f₀ : ℝ}
    (hρ : 0 < ρ) (ho : 0 < o) (hf : 0 < f) (hρρ : ρ ≤ ρ₀) (hoo : o ≤ o₀) (hff : f ≤ f₀)
    (hbox : 4 * ρ₀ ≤ min S.profileRadius (1 / 2))
    (hobox : 4 * o₀ ≤ min S.parameterRadius S.stateRadius)
    (htail : ∀ (kind : Bool) (r : AdditiveBTailRequest S) (d : ℕ),
      ∃ (K : ℝ) (M : ℕ → (Fin r.dimension → ℕ) → ℝ), 0 < K ∧ (∀ j ν, 0 ≤ M j ν) ∧
        (∀ j ν x, x ∈ additiveBFormalBox S (4 * ρ₀) (4 * o₀) →
          ‖additiveBFormalEntry (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ j x‖ ≤ M j ν) ∧
        (∀ j, Summable (fun ν => M j ν * f₀ ^ additiveFastDegree ν)) ∧
        (∀ j, (∑' ν, M j ν * f₀ ^ additiveFastDegree ν) ≤ K ^ (j + 1) * (j.factorial : ℝ))) :
    ∃ F : ResidualFormalSeries S, F.profileRadius = ρ ∧ F.ordinaryRadius = o ∧
      F.fastRadius = f ∧ F.coefficient = residualFormalCoeffs S := by
  choose K M hK_pos hM_nonneg hM_maj hM_sum hM_gev using htail
  have hf₀ : 0 < f₀ := lt_of_lt_of_le hf hff
  have hρ_le_ρ₀ : 4 * ρ ≤ 4 * ρ₀ := by linarith
  have ho_le_o₀ : 4 * o ≤ 4 * o₀ := by linarith
  have hbox_sub : additiveBFormalBox S (4 * ρ) (4 * o) ⊆ additiveBFormalBox S (4 * ρ₀) (4 * o₀) :=
    additiveBFormalBox_subset S hρ_le_ρ₀ ho_le_o₀
  have hfield_sub : additiveBFormalBox S (4 * ρ₀) (4 * o₀) ⊆ residualFormalFieldBox S :=
    additiveBFormalBox_subset S hbox hobox
  have hbox_field : additiveBFormalBox S (4 * ρ) (4 * o) ⊆ residualFormalFieldBox S :=
    hbox_sub.trans hfield_sub
  have hanalytic_coeffs : ∀ kind μ j,
      AnalyticOnNhd ℂ (residualFormalCoeffs S kind μ j) (additiveBFormalBox S (4 * ρ) (4 * o)) :=
    fun kind μ j => (analyticOnNhd_residualFormalCoeffs S kind μ j).mono hbox_field
  have hanalytic_entries : ∀ e j,
      AnalyticOnNhd ℂ (additiveBFormalEntry (residualFormalCoeffs S) e j)
        (additiveBFormalBox S (4 * ρ) (4 * o)) :=
    fun e j => analyticOnNhd_additiveBFormalEntry S (residualFormalCoeffs S) (4 * ρ) (4 * o)
      hanalytic_coeffs e j
  have hsummable : ∀ kind (r : AdditiveBTailRequest S) d j,
      Summable (fun ν => M kind r d j ν * f ^ additiveFastDegree ν) := by
    intro kind r d j
    refine Summable.of_nonneg_of_le (fun ν => ?_) (fun ν => ?_) (hM_sum kind r d j)
    · exact mul_nonneg (hM_nonneg kind r d j ν) (pow_nonneg hf.le _)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le hff _) (hM_nonneg kind r d j ν)
  have hgevrey_tails : ∀ kind (r : AdditiveBTailRequest S) d j,
      (∑' ν, M kind r d j ν * f ^ additiveFastDegree ν) ≤
        K kind r d ^ (j + 1) * (j.factorial : ℝ) := by
    intro kind r d j
    have hle_ptwise : ∀ ν, M kind r d j ν * f ^ additiveFastDegree ν ≤
        M kind r d j ν * f₀ ^ additiveFastDegree ν :=
      fun ν => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le hff _) (hM_nonneg kind r d j ν)
    have htsum_le := Summable.tsum_le_tsum hle_ptwise (hsummable kind r d j) (hM_sum kind r d j)
    exact htsum_le.trans (hM_gev kind r d j)
  let tailFunc := fun kind (r : AdditiveBTailRequest S) d j
      (y : AdditiveBSlowArguments S × ComplexSpace r.dimension) =>
    ∑' ν, additiveBFormalEntry (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ j y.1 *
      fastMonomial y.2 ν
  have htail_analytic : ∀ kind (r : AdditiveBTailRequest S) d j,
      AnalyticOnNhd ℂ (tailFunc kind r d j)
        {y | y.1 ∈ additiveBFormalBox S (4 * ρ) (4 * o) ∧ ‖y.2‖ < f} := by
    intro kind r d j
    have hUopen : IsOpen (additiveBFormalBox S (4 * ρ) (4 * o)) :=
      additiveBFormalBox_isOpen S (4 * ρ) (4 * o)
    have hf_an : ∀ ν, AnalyticOnNhd ℂ
        (fun x => additiveBFormalEntry (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ j x)
        (additiveBFormalBox S (4 * ρ) (4 * o)) :=
      fun ν => hanalytic_entries ⟨kind, r.index ν, d⟩ j
    have hM_maj_ρ : ∀ ν x, x ∈ additiveBFormalBox S (4 * ρ) (4 * o) →
        ‖additiveBFormalEntry (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ j x‖ ≤
          M kind r d j ν :=
      fun ν x hx => hM_maj kind r d j ν x (hbox_sub hx)
    have hs : Summable (fun ν => f ^ (∑ i, ν i) * M kind r d j ν) := by
      have hs' := hsummable kind r d j
      change Summable (fun ν => M kind r d j ν * f ^ (∑ i, ν i)) at hs'
      have heq : (fun ν => f ^ (∑ i, ν i) * M kind r d j ν) =
          (fun ν => M kind r d j ν * f ^ (∑ i, ν i)) := by
        funext ν
        rw [mul_comm]
      rw [heq]
      exact hs'
    exact fastSeries_analytic hUopen _ hf_an (M kind r d j) f hM_maj_ρ hs
  have htail_sum : ∀ kind (r : AdditiveBTailRequest S) d j x v,
      x ∈ additiveBFormalBox S (4 * ρ) (4 * o) → ‖v‖ < f →
      HasSum (fun ν => additiveBFormalEntry (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ j x *
        fastMonomial v ν) (tailFunc kind r d j (x, v)) := by
    intro kind r d j x v hx hv
    have hM_pt : ∀ ν, ‖additiveBFormalEntry (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ j x‖ ≤
        M kind r d j ν :=
      fun ν => hM_maj kind r d j ν x (hbox_sub hx)
    have hs : Summable (fun ν => f ^ (∑ i, ν i) * M kind r d j ν) := by
      have hs' := hsummable kind r d j
      change Summable (fun ν => M kind r d j ν * f ^ (∑ i, ν i)) at hs'
      have heq : (fun ν => f ^ (∑ i, ν i) * M kind r d j ν) =
          (fun ν => M kind r d j ν * f ^ (∑ i, ν i)) := by
        funext ν
        rw [mul_comm]
      rw [heq]
      exact hs'
    have hbound := fastSeries_bound
      (f := fun ν => additiveBFormalEntry (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ j x)
      (M := M kind r d j) (ρ := f) hM_pt hs v hv
    exact hbound.1.hasSum
  let constFunc := fun (length : ℕ) (entries : Fin length → AdditiveBSlowEntry S) =>
    1 + ∑ i : Fin length, entryConstant S K f₀ (entries i)
  have hconst_pos : ∀ length entries, 0 < constFunc length entries := by
    intro length entries
    dsimp [constFunc]
    have hsum_nonneg : 0 ≤ ∑ i : Fin length, entryConstant S K f₀ (entries i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      dsimp [entryConstant]
      refine mul_nonneg (hK_pos _ _ _).le (le_trans zero_le_one (le_max_left (1 : ℝ) _))
    linarith
  have hgevrey : ∀ length entries (e : Fin length) j x,
      x ∈ additiveBFormalBox S (4 * ρ) (4 * o) →
      ‖additiveBFormalEntry (residualFormalCoeffs S) (entries e) j x‖ ≤
        constFunc length entries ^ (j + 1) * (j.factorial : ℝ) := by
    intro length entries e j x hx
    let ent := entries e
    let m : Fin S.left.count → ℕ := fun i => ent.index (Fin.castAdd S.right.count i)
    let n : Fin S.right.count → ℕ := fun i => ent.index (Fin.natAdd S.left.count i)
    let r : AdditiveBTailRequest S := .left m
    have hindex : r.index n = ent.index := by
      unfold AdditiveBTailRequest.index
      simpa [m, n, r] using Fin.append_castAdd_natAdd (f := ent.index)
    have hentry : (⟨ent.transform, r.index n, ent.stateOrder⟩ : AdditiveBSlowEntry S) = ent := by
      rcases ent with ⟨t, idx, ord⟩
      dsimp only
      rw [hindex]
    have hx₀ : x ∈ additiveBFormalBox S (4 * ρ₀) (4 * o₀) := hbox_sub hx
    have hmaj_le : ‖additiveBFormalEntry (residualFormalCoeffs S) ent j x‖ ≤
        M ent.transform r ent.stateOrder j n := by
      rw [← hentry]
      exact hM_maj ent.transform r ent.stateOrder j n x hx₀
    let w₀ : ℝ := f₀ ^ additiveFastDegree n
    have hM_div : M ent.transform r ent.stateOrder j n ≤
        (K ent.transform r ent.stateOrder ^ (j + 1) * (j.factorial : ℝ)) / w₀ :=
      single_tail_coeff_le hf₀ (hM_nonneg ent.transform r ent.stateOrder j)
        (hM_sum ent.transform r ent.stateOrder j) (hM_gev ent.transform r ent.stateOrder j)
    have hsingle := gevrey_single_bound (hK_pos ent.transform r ent.stateOrder).le
      (j := j) (w := w₀)
    have hM_entry : M ent.transform r ent.stateOrder j n ≤
        (entryConstant S K f₀ ent) ^ (j + 1) * (j.factorial : ℝ) :=
      hM_div.trans hsingle
    have hle_sum : entryConstant S K f₀ ent ≤ ∑ i : Fin length, entryConstant S K f₀ (entries i) :=
      Finset.single_le_sum (f := fun i => entryConstant S K f₀ (entries i))
        (fun i _ => mul_nonneg (hK_pos _ _ _).le (le_trans zero_le_one (le_max_left (1 : ℝ) _)))
        (Finset.mem_univ e)
    have hle_const : entryConstant S K f₀ ent ≤ constFunc length entries := by
      dsimp [constFunc]
      linarith
    have hent_nonneg : 0 ≤ entryConstant S K f₀ ent := by
      dsimp [entryConstant]
      exact mul_nonneg (hK_pos _ _ _).le (le_trans zero_le_one (le_max_left (1 : ℝ) _))
    have hpow_le : (entryConstant S K f₀ ent) ^ (j + 1) ≤ (constFunc length entries) ^ (j + 1) :=
      pow_le_pow_left₀ hent_nonneg hle_const (j + 1)
    have hfinal : (entryConstant S K f₀ ent) ^ (j + 1) * (j.factorial : ℝ) ≤
        (constFunc length entries) ^ (j + 1) * (j.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
    exact (hmaj_le.trans hM_entry).trans hfinal
  refine ⟨{
    profileRadius := ρ
    profileRadius_positive := hρ
    ordinaryRadius := o
    ordinaryRadius_positive := ho
    fastRadius := f
    fastRadius_positive := hf
    coefficient := residualFormalCoeffs S
    transform_support := (residualFormalCoeffs_support S).1
    drift_support := (residualFormalCoeffs_support S).2
    analytic := hanalytic_entries
    constant := constFunc
    constant_positive := hconst_pos
    gevrey := hgevrey
    tailConstant := K
    tailConstant_positive := hK_pos
    formalMajorant := M
    formalMajorant_nonnegative := hM_nonneg
    formal_majorizes := fun kind r d j ν x hx => hM_maj kind r d j ν x (hbox_sub hx)
    formal_summable := hsummable
    formal_tail_gevrey := hgevrey_tails
    formalTail := tailFunc
    formal_tail_analytic := htail_analytic
    formal_tail_sum := htail_sum
  }, rfl, rfl, rfl, rfl⟩

end Hilbert16.AdditiveB
