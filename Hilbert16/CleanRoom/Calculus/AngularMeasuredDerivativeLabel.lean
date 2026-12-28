import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredDerivativeTerms
import Hilbert16.CleanRoom.Calculus.AngularMeasuredProductSource
import Hilbert16.CleanRoom.Calculus.AngularMeasuredTailFloor
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeContributions
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeMultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RetainedProductTerm
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.Pending.DerivLabelBounds
import Hilbert16.OwningSymbols.Pending.DerivOccurrences
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # Derivative label bounds with a common measured source rate

At each Leibniz split the same supported source is used for the loss
estimate and for its measured rate. The largest input reserve determines
the common output reserve, leaving a fixed lower bound on the physical
rates of both the cutoff and the join terms.
Source: 03-separation.tex:174–205; 04-calculus.tex:245–268,356–402,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom
  Hilbert16.IndependentDerivatives
open Set Filter
open scoped Topology

open private ready_of_superset from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private enteringExceptional_nonneg from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private derivBands from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private mem_derivBands from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private pairLeibniz from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private bandJet from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private le_foldr_max from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private derivative_cover from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private slot_derivative_mem from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private sub_derivative_tail from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private sub_derivative_symbol from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private coord_abs_le_extra from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private logPlusNorm_of_abs_le from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private extra_one_le from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private lambdaBudget from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private lambdaBudget_nonneg from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private derivBands_length_nat from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private derivLogAdd from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private derivLogCoeff from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private derivLogConstant from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private derivLogAdd_nonneg from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private symbolConstant from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private symbolConstant_nonneg from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private symbolConstant_le from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private scaled_pair_le from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private output_below_log_le from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private output_scale_log_le from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private symbolComparisons from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private symbolComparisons_mem from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private symbolComparisons_expressions from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private outputComparisons from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private outputComparisons_tail from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private outputComparisons_sym from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private outputComparisons_packet from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private outputComparisons_floor from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private outputComparisons_loss from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private scale_of_floor from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private derivLogCoeff_nonneg from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private output_loss_log_le from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private output_join_loss_log_le from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private foldr_max_lt from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private foldr_min_le_init from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private foldr_min_le_mem from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private foldr_min_pos from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private le_foldr_nat_max_mem from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private deriv_indep_eq from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private deriv_path_eq from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private band_indep_eq from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private band_path_eq from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private pair_indep_dead from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private pair_path_dead from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private slot_indep_shift from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private lifted_eq_indep from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private lifted_eq_path from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private pair_split_sum from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private deriv_indep_unreach from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private deriv_path_unreach from Hilbert16.OwningSymbols.Pending.DerivLabelBounds
open private wordDefect indepDefect pathDefectFun from Hilbert16.OwningSymbols.Pending.DerivLabelBounds

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

set_option maxHeartbeats 5000000 in
/-- Select the derivative bounds and the measured floor on the same
finite sums. The product allowance is chosen after the finite inputs
and before its loss thresholds. -/
theorem derivLabelBounds_with_measuredLabelSources_and_count_exists (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (L : ∀ a, TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (hD : ∀ a, DerivEvalDomains π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B (fun a => Ls a q h))
    (paid : ∀ q hq, DerivativeMultiplierControl (symAtlas T.atlas σ) p π q (tailRequested p π R)
      TB.toTailLabelBoundsOn (TBs q hq))
    {rate : Bool → (j : Fin m) → Space j.val → ℝ} {symbolRate : ℝ}
    (measuredTail : ∃ r, r < 1 ∧ TailSourceFloorsByLabel TB.toTailLabelBoundsOn r rate)
    (measuredSymbols : ∀ q hq, ∃ r, r < 1 ∧
      TailSourceFloor (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise) r symbolRate)
    (symbolBudget : ∀ sign j α, rate sign j α ≤ symbolRate)
    (mixedBudget : ∀ sign (j : Fin m) (α a b' : Space j.val) (q : Fin m) (depth : q.val < j.val),
      (a, b') ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α →
      UnderPrefix p π ⟨j.castSucc, a⟩ → UnderPrefix q 0 ⟨j.castSucc, b'⟩ →
      a ⟨q.val, depth⟩ ≠ 0 → rate sign j α ≤ rate sign j a) :
    ∃ LB : TailLabelBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B L',
      (TB.sourceCount = 0 → (∀ q hq, (TBs q hq).sourceCount = 0) → LB.sourceCount = 0) ∧
      (∃ r, B.joinReserve ≤ r ∧ r < 1 ∧ TailSourceFloorsByLabel LB r rate) ∧
      ∀ theta : ℝ,
        TailSourceFactorOutput B TB.toTailLabelBoundsOn theta →
        (∀ q hq, SharedTailSourceFactorOutput B (TBs q hq) theta) →
        TailSourceFactorOutput B LB (theta * B.joinReserve) := by
  let c : ∀ q : Fin m, p ≤ q → ℝ := fun q h => (TBs q h).constant
  let K : ℝ := TB.constant + symbolConstant c
  let growthC : ℝ := derivLogConstant T slot σ R K
  let lossF : ℝ := TB.lossFactor + symbolConstant (fun q h => (TBs q h).lossFactor)
  let lossO : ℝ := TB.lossOffset + symbolConstant (fun q h => (TBs q h).lossOffset)
  let precList : List ℝ := List.ofFn (fun q : Fin m =>
    if h : p ≤ q then (TBs q h).sourcePrecision else TB.sourcePrecision)
  let sp0 : ℝ := precList.foldr min TB.sourcePrecision
  obtain ⟨rTj, hrTj, hrTj1, joinTj⟩ := exists_selected_join_reserve TB.toTailLabelBoundsOn
  obtain ⟨rTm, hrTm, costTm⟩ := measuredTail
  let rT := max rTj rTm
  have hrT : B.joinReserve ≤ rT := hrTj.trans (le_max_left _ _)
  have hrT1 : rT < 1 := max_lt hrTj1 hrTm
  have joinT : ∀ θ, TailSourceFactorOutput B TB.toTailLabelBoundsOn θ →
      SelectedJoinReserve TB.toTailLabelBoundsOn rT :=
    fun θ tracked => selectedJoinReserve_raise (joinTj θ tracked) (le_max_left _ _)
  have costT : TailSourceFloorsByLabel TB.toTailLabelBoundsOn rT rate := costTm.raise (le_max_right _ _)
  choose rSj hSj using fun q hq => exists_selected_join_reserve
    (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise)
  choose rSm hSm0 costSm using measuredSymbols
  let rS q hq := max (rSj q hq) (rSm q hq)
  have hSspec : ∀ q hq, B.joinReserve ≤ rS q hq ∧ rS q hq < 1 ∧
      ∀ θ, TailSourceFactorOutput B (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise) θ →
        SelectedJoinReserve (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise) (rS q hq) :=
    fun q hq => ⟨(hSj q hq).1.trans (le_max_left _ _), max_lt (hSj q hq).2.1 (hSm0 q hq),
      fun θ tracked => selectedJoinReserve_raise ((hSj q hq).2.2 θ tracked) (le_max_left _ _)⟩
  have costS : ∀ q hq, TailSourceFloor (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise) (rS q hq) symbolRate :=
    fun q hq => (costSm q hq).raise (le_max_right _ _)
  let joinList : List ℝ := rT :: List.ofFn (fun q : Fin m =>
    if h : p ≤ q then rS q h else 0)
  let Jmax : ℝ := joinList.foldr max 0
  have hsp : 0 < sp0 := by
    refine foldr_min_pos TB.sourcePrecision_positive ?_
    intro a ha
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ha
    by_cases hq : p ≤ q
    · rw [dite_eq_left hq]
      exact (TBs q hq).sourcePrecision_positive
    · rw [dite_eq_right hq]
      exact TB.sourcePrecision_positive
  have hJT : rT ≤ Jmax := le_foldr_max (List.mem_cons_self : rT ∈ joinList)
  have hJS : ∀ q hq, rS q hq ≤ Jmax := by
    intro q hq
    have mem : (if h : p ≤ q then rS q h else 0) ∈ joinList :=
      List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨q, rfl⟩)
    rw [dite_eq_left hq] at mem
    exact le_foldr_max mem
  have hJpos : 0 < Jmax := B.joinReserve_positive.trans_le (hrT.trans hJT)
  have hJlt : Jmax < 1 := by
    refine foldr_max_lt zero_lt_one ?_
    intro a ha
    simp only [joinList, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hrT1
    · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ha
      by_cases hq : p ≤ q
      · rw [dite_eq_left hq]
        exact (hSspec q hq).2.1
      · rw [dite_eq_right hq]
        exact zero_lt_one
  let rho : ℝ := (1 + Jmax) / 2
  have hrho_pos : 0 < rho := div_pos (by linarith) (by norm_num)
  have hrho_lt : rho < 1 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hrho_gt : Jmax < rho := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ rho := by dsimp only [rho]; linarith
  have reserveKeep : B.joinReserve ≤ rho := (hrT.trans hJT).trans hrho_gt.le
  let outJoin := Jmax / rho
  have hout_lt : outJoin < 1 := (div_lt_one hrho_pos).mpr hrho_gt
  have hout : B.joinReserve ≤ outJoin :=
    (hrT.trans hJT).trans ((le_div_iff₀ hrho_pos).mpr
      (mul_le_of_le_one_right hJpos.le hrho_lt.le))
  have hbudget : outJoin * rho = Jmax := div_mul_cancel₀ Jmax hrho_pos.ne'
  choose KL cutLeft payL using fun q hq => (paid q hq).left rho hrho_pos hrho_lt
  choose KR cutRight payR using fun q hq => (paid q hq).right rho hrho_pos hrho_lt
  let sumK := symbolConstant (fun q h => KL q h + KR q h)
  have sumKpos : ∀ q hq, 0 ≤ KL q hq + KR q hq :=
    fun q hq => add_nonneg (payL q hq).1 (payR q hq).1
  let cAdd := lambdaBudget T slot σ R + sumK
  have hc0 : 0 ≤ cAdd := add_nonneg (lambdaBudget_nonneg T slot σ R)
    (symbolConstant_nonneg sumKpos)
  have leftK (q) (h : p ≤ q) : KL q h ≤ sumK :=
    (le_add_of_nonneg_right (payR q h).1).trans (symbolConstant_le sumKpos q h)
  have rightK (q) (h : p ≤ q) : KR q h ≤ sumK :=
    (le_add_of_nonneg_left (payL q h).1).trans (symbolConstant_le sumKpos q h)
  let prefBound : ℝ := K * Real.exp cAdd
  let outC : ℝ := max growthC (max prefBound 1)
  let symCs : List (RateExpression m × ℝ) :=
    symbolComparisons (fun q h => (TBs q h).threshold.comparisons)
  let lossCmps := symbolComparisons (p := p) (fun q h =>
    (cutLeft q h).comparisons ++ (cutRight q h).comparisons)
  have hLossExpressions : ∀ e ∈ lossCmps, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    obtain ⟨q, hq, h⟩ := symbolComparisons_expressions he
    rcases List.mem_append.mp h with h | h
    · exact (payL q hq).2.1 e h
    · exact (payR q hq).2.1 e h
  let comps : List (RateExpression m × ℝ) :=
    outputComparisons TB.threshold.comparisons symCs B.threshold.comparisons A.bufferBound
      lossCmps
  let H : RateThreshold m := { comparisons := comps }
  have hgrowLe : growthC ≤ outC := le_max_left _ _
  have hrho1 : rho ≤ 1 := le_of_lt hrho_lt
  have hKexp : K * Real.exp cAdd ≤ outC :=
    le_trans (le_max_left prefBound (1 : ℝ)) (le_max_right growthC _)
  have hKT : TB.constant ≤ K := le_add_of_nonneg_right
    (symbolConstant_nonneg (fun q h => le_of_lt (TBs q h).constant_positive))
  have hprefTe : TB.constant * Real.exp cAdd ≤ outC :=
    (mul_le_mul_of_nonneg_right hKT (le_of_lt (Real.exp_pos _))).trans hKexp
  have hconstS : ∀ q (hq : p ≤ q), 0 ≤ (TBs q hq).constant :=
    fun q hq => le_of_lt (TBs q hq).constant_positive
  have hKS : ∀ q (hq : p ≤ q), (TBs q hq).constant ≤ K :=
    fun q hq => (symbolConstant_le hconstS q hq).trans
      (le_add_of_nonneg_left (le_of_lt TB.constant_positive))
  have hprefSe : ∀ q (hq : p ≤ q), (TBs q hq).constant * Real.exp cAdd ≤ outC :=
    fun q hq => (mul_le_mul_of_nonneg_right (hKS q hq) (le_of_lt (Real.exp_pos _))).trans hKexp
  have hspT : sp0 ≤ TB.sourcePrecision := foldr_min_le_init
  have hspS : ∀ q (hq : p ≤ q), sp0 ≤ (TBs q hq).sourcePrecision := by
    intro q hq
    have hmem : (TBs q hq).sourcePrecision ∈ precList := by
      have hdit : (if h : p ≤ q then (TBs q h).sourcePrecision else TB.sourcePrecision) ∈
          precList := List.mem_ofFn.mpr ⟨q, rfl⟩
      rwa [dite_eq_left hq] at hdit
    exact foldr_min_le_mem hmem
  have hreadyT : ∀ i u, H.Ready (A.test i).path u → TB.threshold.Ready (A.test i).path u :=
    fun i u hr => ready_of_superset (fun e he => outputComparisons_tail he) hr
  have hreadyS : ∀ i q (hq : p ≤ q) u, H.Ready (A.test i).path u →
      (TBs q hq).threshold.Ready (A.test i).path u :=
    fun i q hq u hr => ready_of_superset (fun e he =>
      outputComparisons_sym (symbolComparisons_mem hq he)) hr
  have readyL : ∀ i q (hq : p ≤ q) u, H.Ready (A.test i).path u →
      (cutLeft q hq).Ready (A.test i).path u :=
    fun _ _ hq _ hr e he => hr e
      (outputComparisons_loss (symbolComparisons_mem hq (List.mem_append_left _ he)))
  have readyR : ∀ i q (hq : p ≤ q) u, H.Ready (A.test i).path u →
      (cutRight q hq).Ready (A.test i).path u :=
    fun _ _ hq _ hr e he => hr e
      (outputComparisons_loss (symbolComparisons_mem hq (List.mem_append_right _ he)))
  let P := tailRequested p π R
  let Rt := tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)
  let Rs := fun q => requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
  have cover : ∀ i sign x (z : ℂ), ((A.test i).onTail P (L' i).room).InWindow H z.re →
      (A.test i).MainDemandAt P sign x z → z ∈ (L' i).domain sign x := by
    intro i sign x z hw used
    exact derivative_cover T slot σ R L Ls L' hD TB TBs i hw.1 (hreadyT i _ hw.2)
      (fun q hq => hreadyS i q hq _ hw.2) used
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (L' i).room
  have oldDemand {i : ι} {s : Bool} {x : PacketLabel m} {z : ℂ}
      (h : ((A.test i).onTail P (L' i).room).MainDemandAt P s x z) :
      (A.test i).MainDemandAt P s x z := PacketTest.mainDemandAt_mono (orig i) h
  let track (θ : ℝ) := TailSourceFactorOutput B TB.toTailLabelBoundsOn θ ∧
    ∀ q hq, SharedTailSourceFactorOutput B (TBs q hq) θ
  let countList : List ℕ := TB.sourceCount :: List.ofFn (fun q : Fin m =>
    if h : p ≤ q then (TBs q h).sourceCount else 0)
  let nSrc : ℕ := countList.foldr Nat.max 0
  have hSrcT : TB.sourceCount ≤ nSrc :=
    le_foldr_nat_max_mem (List.mem_cons_self : TB.sourceCount ∈ countList)
  have hSrcS : ∀ q (hq : p ≤ q), (TBs q hq).sourceCount ≤ nSrc := by
    intro q hq
    have hdit : (if h : p ≤ q then (TBs q h).sourceCount else 0) ∈ countList :=
      List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨q, rfl⟩)
    rw [dite_eq_left hq] at hdit
    exact le_foldr_nat_max_mem hdit
  let nSplit : ℕ := 2 ^ (R.derivatives.sup List.length)
  have hSplit : ∀ w ∈ R.derivatives, (wordSplits w).length ≤ nSplit := by
    intro w hw
    rw [wordSplits_card]
    exact Nat.pow_le_pow_right (by decide : (1 : ℕ) ≤ 2)
      (Finset.le_sup (f := List.length) hw)
  let nFiber : ℕ := (tailGrowthLabels P).sup (fun lab =>
    (Finset.univ : Finset (Fin m)).sup (fun q =>
      (mixedFiber T.atlas (symAtlas T.atlas σ) p π q lab.1 lab.2.1 lab.2.2).card))
  let nPair := nSplit * (nSrc + nSrc)
  let nBand := nFiber * nPair
  let sourceBound := nSrc + m * nBand
  have contributions : ∀ i sign (j : Fin m) (α : Space j.val),
      P.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ word ∈ P.derivatives, ∀ direction,
      MeasuredDerivativeTerms B i sign j H (rho * sp0) outC outJoin (rate sign j α) track
        (((A.test i).onTail P (L' i).room).mainRegion P H sign j α) sourceBound
        (liftedDefect ((L' i).raw sign ⟨j.castSucc, α⟩) word direction) := by
    intro i sign j α ha word hw dir
    let D := ((A.test i).onTail P (L' i).room).mainRegion P H sign j α
    let terms := MeasuredDerivativeTerms B i sign j H (rho * sp0) outC outJoin (rate sign j α) track D
    let sym := fun q h => Ls i q h
    let oneBand := fun q => wordDefect
      (fun w z => bandJet T slot σ (L i) sym sign j α q w z) word dir
    have dom (z) (hz : z ∈ D) := cover i sign ⟨j.castSucc, α⟩ z hz.1.2 (oldDemand hz.2)
    have bands : ∀ q ∈ derivBands (p := p) j, terms nBand (oneBand q) := by
      intro q hqj
      obtain ⟨hq, hl⟩ := mem_derivBands hqj
      let J := RawProductIndex (weightFamily T.atlas p π q)
        (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc α
      let pair := fun pr : J => wordDefect
        (fun w z => pairLeibniz T slot σ (sign := sign) (L i) sym hq hl pr.val.1 pr.val.2 w z)
        word dir
      have perPair : ∀ pr : J, terms nPair (pair pr) := by
        intro pr
        let a := pr.val.1
        let b' := pr.val.2
        have hpr : (a,b') ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α :=
          pr.property
        by_cases live : UnderPrefix p π ⟨j.castSucc, a⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, b'⟩
        · have occL := deriv_left_occurrence (x := ⟨j.castSucc, α⟩) (pr := (a,b')) (π := π)
            T.atlas (symAtlas T.atlas σ) slot R hq hl hpr live.1
          have occR := deriv_right_occurrence (x := ⟨j.castSucc, α⟩) (pr := (a,b')) (π := π)
            T.atlas (symAtlas T.atlas σ) R hq hl hpr live.2
          have dL : D ⊆ ((A.test i).onTail Rt (L i).room).mainRegion Rt TB.threshold sign j a :=
            fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hreadyT i _ hz.1.2.2⟩, occL.main hz.2⟩
          have dR : D ⊆ ((A.test i).onTail (Rs q) (Ls i q hq).room).mainRegion (Rs q)
              (TBs q hq).threshold sign j b' :=
            fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hreadyS i q hq _ hz.1.2.2⟩, occR.main hz.2⟩
          let lam : ℂ := a ⟨q.val, hl⟩
          by_cases hweight : a ⟨q.val, hl⟩ = 0
          · have jetsZero : (fun w z =>
                  pairLeibniz T slot σ (sign := sign) (L i) sym hq hl a b' w z) = fun _ _ => 0 := by
              funext w z
              simp [pairLeibniz, hweight]
            apply MeasuredDerivativeTerms.zero
            intro z _
            unfold pair
            change wordDefect
              (fun w t => pairLeibniz T slot σ (sign := sign) (L i) sym hq hl a b' w t) word dir z = 0
            rw [jetsZero]
            cases dir <;> simp [wordDefect, indepDefect, pathDefectFun]
          have keepPrice := mixedBudget sign j α a b' q hl hpr live.1 live.2 hweight
          have high : p.val < j.castSucc.val := lt_of_le_of_lt (Fin.le_def.mp hq) hl
          have haR : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ tailGrowthLabels R :=
            mem_tailGrowthLabels ((deriv_above_root (x := ⟨j.castSucc, α⟩) high).requested ha)
          have hlam : logPlusNorm lam ≤ lambdaBudget T slot σ R :=
            logPlusNorm_of_abs_le (zero_le_one.trans (extra_one_le T slot σ R))
              (coord_abs_le_extra T slot σ R haR (a,b') hpr ⟨q.val, hl⟩)
          let left := (L i).raw sign ⟨j.castSucc, a⟩
          let right := (Ls i q hq).raw sign ⟨j.castSucc, b'⟩
          let split := fun uv : List (ComplexDerivativeSlot (n+k)) ×
              List (ComplexDerivativeSlot (n+k)) => fun z : ℂ =>
            (lam * right.jet uv.2 z) * liftedDefect left uv.1 dir z +
            (lam * left.jet uv.1 z) * liftedDefect right uv.2 dir z
          have perSplit : ∀ uv ∈ wordSplits word, terms (nSrc + nSrc) (split uv) := by
            intro uv huv
            obtain ⟨hu, hv⟩ := wordSplits_sublist word uv huv
            have hwL := sub_derivative_tail T slot σ R hw hu
            have hwR := sub_derivative_symbol (q := q) T slot σ R hw hv
            have used : ∀ z ∈ D, DerivativeJetAt A T.atlas (symAtlas T.atlas σ) p π q P
                i sign j a b' uv.1 uv.2 z :=
              fun _ hz => ⟨α, word, (oldDemand hz.2), hw, hl, hpr, live.1, live.2, huv⟩
            have tL : terms TB.sourceCount
                (fun z => (lam * right.jet uv.2 z) * liftedDefect left uv.1 dir z) := by
              refine MeasuredDerivativeTerms.multiplied TB.toTailLabelBoundsOn (occL.requested ha)
                uv.1 hwL dir dL (fun z => lam * right.jet uv.2 z) hhalf hrho1 reserveKeep
                (mul_le_mul_of_nonneg_left hspT hrho_pos.le) hprefTe ?_
                (hreadyT i) (fun _ h => h.1) (hJT.trans_eq hbudget.symm) joinT
                (fun idx => keepPrice.trans (costT i sign j a (occL.requested ha) uv.1 hwL dir idx))
              intro idx
              exact derivative_weighted_bound
                ((payL q hq).2.2 i sign j a (occL.requested ha) uv.1 hwL dir idx b' uv.2 hwR
                  D dL dR (fun _ hz => readyL i q hq _ hz.1.2.2) used)
                (add_le_add hlam (leftK q hq))
            have tR : terms (TBs q hq).sourceCount
                (fun z => (lam * left.jet uv.1 z) * liftedDefect right uv.2 dir z) := by
              refine MeasuredDerivativeTerms.multiplied (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise)
                (occR.requested ha) uv.2 hwR dir dR (fun z => lam * left.jet uv.1 z) hhalf hrho1 reserveKeep
                (mul_le_mul_of_nonneg_left (hspS q hq) hrho_pos.le) (hprefSe q hq) ?_
                (hreadyS i q hq) (fun _ h => (h.2 q hq).derivativeLabels)
                ((hJS q hq).trans_eq hbudget.symm) (hSspec q hq).2.2
                (fun idx => (symbolBudget sign j α).trans (costS q hq i sign j b' (occR.requested ha) uv.2 hwR dir idx))
              intro idx
              exact derivative_weighted_bound
                ((payR q hq).2.2 i sign j b' (occR.requested ha) uv.2 hwR dir idx a uv.1 hwL
                  D dR dL (fun _ hz => readyR i q hq _ hz.1.2.2) used)
                (add_le_add hlam (rightK q hq))
            exact MeasuredDerivativeTerms.add (MeasuredDerivativeTerms.mono tL hSrcT)
              (MeasuredDerivativeTerms.mono tR (hSrcS q hq))
          have hlist := MeasuredDerivativeTerms.list (wordSplits word) split perSplit
          refine MeasuredDerivativeTerms.congr (hlist.mono (Nat.mul_le_mul_right _ (hSplit word hw))) ?_
          intro z hz
          have eq := pair_split_sum T slot σ (L i) sym (L' i) (hL i)
            sign j α q hq hl a b' hpr live (dom z hz) word dir ((orig i sign j .band hz.1.1).1)
          cases dir <;> exact eq.symm
        · apply MeasuredDerivativeTerms.zero
          intro z _
          cases dir with
          | independent m0 =>
            exact pair_indep_dead T slot σ (sign := sign) (L i) sym hq hl a b' live m0 word z
          | path => exact pair_path_dead T slot σ (sign := sign) (L i) sym hq hl a b' live word z
      have card : Fintype.card J ≤ nFiber := by
        have e : Fintype.card J =
            (mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α).card :=
          Fintype.card_coe _
        rw [e]
        exact le_trans (Finset.le_sup (f := fun q : Fin m =>
          (mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α).card)
          (Finset.mem_univ q))
          (Finset.le_sup (f := fun lab : Bool × PacketLabel m =>
            (Finset.univ : Finset (Fin m)).sup (fun q =>
              (mixedFiber T.atlas (symAtlas T.atlas σ) p π q lab.1 lab.2.1 lab.2.2).card))
            (mem_tailGrowthLabels ha))
      refine MeasuredDerivativeTerms.congr ((MeasuredDerivativeTerms.sum pair perPair).mono
        (Nat.mul_le_mul_right _ card)) ?_
      intro z hz
      cases dir with
      | independent m0 =>
        exact band_indep_eq T slot σ (sign := sign) (α := α) (L i) sym hq hl m0 word z
      | path =>
        exact band_path_eq T slot σ (L i) sym (L' i) (hL i)
          (dom z hz) hq hl word ((orig i sign j .band hz.1.1).1)
    have mixed := (MeasuredDerivativeTerms.list (derivBands (p := p) j) oneBand bands).mono
      (Nat.mul_le_mul_right nBand (derivBands_length_nat (p := p) j))
    by_cases reach : reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt j.isLt) α
    · have occ := deriv_direct_occurrence (p := p) (π := π) (x := ⟨j.castSucc, α⟩)
        (sign := sign) T.atlas (symAtlas T.atlas σ) slot R
      have dT : D ⊆ ((A.test i).onTail Rt (L i).room).mainRegion Rt TB.threshold sign j α :=
        fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hreadyT i _ hz.1.2.2⟩, occ.main hz.2⟩
      have direct : terms TB.sourceCount (fun z =>
          1 * liftedDefect ((L i).raw sign ⟨j.castSucc, α⟩) (word ++ [slot]) dir z) := by
        refine MeasuredDerivativeTerms.multiplied TB.toTailLabelBoundsOn (occ.requested ha)
          (word ++ [slot]) (slot_derivative_mem T slot σ R hw) dir dT (fun _ => 1)
          hhalf hrho1 reserveKeep (mul_le_mul_of_nonneg_left hspT hrho_pos.le) hprefTe ?_
          (hreadyT i) (fun _ h => h.1) (hJT.trans_eq hbudget.symm) joinT
          (fun idx => costT i sign j α (occ.requested ha) (word ++ [slot])
            (slot_derivative_mem T slot σ R hw) dir idx)
        intro idx z hz hr hv
        let s := sourceOnUse D ((TB.sources i sign j α (occ.requested ha)
          (word ++ [slot]) (slot_derivative_mem T slot σ R hw) dir).source idx)
        have hnon := add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hrho1)
          s.precision_positive.le) (s.cost_positive z hz hr hv).le) hc0
        exact (show logPlusNorm (1 : ℂ) = 0 by simp [logPlusNorm]).le.trans hnon
      refine MeasuredDerivativeTerms.congr (MeasuredDerivativeTerms.add (MeasuredDerivativeTerms.mono direct hSrcT) mixed) ?_
      intro z hz
      rw [one_mul]
      cases dir with
      | independent m0 =>
        rw [lifted_eq_indep, lifted_eq_indep]
        have e := deriv_indep_eq T slot σ (L i) sym (L' i) (hL i)
          (dom z hz) word m0 ((orig i sign j .band hz.1.1).1) reach
        rw [slot_indep_shift] at e
        exact e
      | path =>
        rw [lifted_eq_path, lifted_eq_path]
        exact deriv_path_eq T slot σ (L i) sym (L' i) (hL i) (dom z hz) word ((orig i sign j .band hz.1.1).1) reach
    · refine MeasuredDerivativeTerms.congr (mixed.mono (Nat.le_add_left _ _)) ?_
      intro z hz
      cases dir with
      | independent m0 =>
        rw [lifted_eq_indep]
        exact deriv_indep_unreach T slot σ (L i) sym (L' i) (hL i)
          (dom z hz) word m0 ((orig i sign j .band hz.1.1).1) reach
      | path =>
        rw [lifted_eq_path]
        exact deriv_path_unreach T slot σ (L i) sym (L' i) (hL i)
          (dom z hz) word ((orig i sign j .band hz.1.1).1) reach
  unfold MeasuredDerivativeTerms at contributions
  choose count item spec using contributions
  let sources (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (ha : P.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ P.derivatives)
      (direction : DefectDirection (n+k)) : TailSourcesOn (L' i) sign j α word direction H :=
    { count := count i sign j α ha word hw direction
      cutoff := fun q => (item i sign j α ha word hw direction q).val.cutoff
      source := fun q => (item i sign j α ha word hw direction q).val.source
      domain := fun z hz => cover i sign _ z hz.1.2 (oldDemand hz.2)
      exact_sum := (spec i sign j α ha word hw direction).2.2
      root_count := (spec i sign j α ha word hw direction).2.1 }
  let LB : TailLabelBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B L' := {
    constant := outC
    constant_positive := lt_of_lt_of_le zero_lt_one
      (le_trans (le_max_right prefBound (1 : ℝ)) (le_max_right growthC _))
    threshold := H
    threshold_expressions := by
      intro e he
      change e ∈ comps at he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · rcases List.mem_append.mp he with he | he
            · exact TB.threshold_expressions e he
            · obtain ⟨q, hq, heq⟩ := symbolComparisons_expressions he
              exact (TBs q hq).threshold_expressions e heq
          · exact B.threshold_expressions e he
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
          obtain ⟨t, ht, ht1⟩ := A.logarithm_comparisons j
          exact ⟨t, ht, ht1.symm⟩
      · exact hLossExpressions e he
    threshold_base := fun e he => outputComparisons_packet he
    cap_control := TB.cap_control
    coverage := cover
    growth := by
      intro i sign j α word hword z point
      have hz := point.1.1
      have hr := point.1.2.2
      have hscale := scale_of_floor (H := H) (G := (A.test i).geometry)
        (sign := sign) (j := j) (z := z) (orig i sign j .band hz).1 (A.buffer_bound i)
        (outputComparisons_floor TB.threshold.comparisons symCs B.threshold.comparisons
          A.bufferBound j) hr
      have hjet := output_below_log_le T slot σ R L Ls L' hL TB TBs i word hword
        (orig i sign j .band hz)
        (oldDemand point.2) (cover i sign _ z point.1.2 (oldDemand point.2))
        (((A.test i).onTail P (L' i).room).cut_lt_re_of_mem_room hz.1) (hreadyT i _ hr)
        (fun q hq => hreadyS i q hq _ hr) hscale
      have hEnt : 0 ≤ (A.test i).path.enteringExceptional j :=
        enteringExceptional_nonneg (A.test i).path j
      exact hjet.trans (scaled_pair_le hgrowLe (le_trans zero_le_one hscale) hEnt)
    side_growth := by
      intro i sign j α word hword z point ha
      have hz := point.1
      have hr := point.2.2
      have hscale := scale_of_floor (H := H) (G := (A.test i).geometry)
        (sign := sign) (j := j) (z := z) (orig i sign j .fringe hz).1 (A.buffer_bound i)
        (outputComparisons_floor TB.threshold.comparisons symCs B.threshold.comparisons
          A.bufferBound j) hr
      have hjet := output_scale_log_le T slot σ R L Ls L' hL TB TBs i word hword ha
        (cover i sign _ z point.2 ha)
        (fun β v hv use => TB.side_growth i sign j β v hv z
          ⟨hz, point.2.1, hreadyT i _ hr⟩ use)
        (fun q hq β v hv use => (TBs q hq).side_growth i sign j β v hv z
          ⟨hz, point.2.1, hreadyS i q hq _ hr⟩ use) hscale
      exact hjet.trans (mul_le_mul_of_nonneg_right hgrowLe (le_trans zero_le_one hscale))
    safe_columns := by
      intro i u col sign j α word hword z point column
      have hz := point.1.1
      have hr := point.1.2.2
      have hscale := scale_of_floor (H := H) (G := (A.test i).geometry)
        (sign := sign) (j := j) (z := z) (orig i sign j .band hz).1 (A.buffer_bound i)
        (outputComparisons_floor TB.threshold.comparisons symCs B.threshold.comparisons
          A.bufferBound j) hr
      have hjet := output_scale_log_le T slot σ R L Ls L' hL TB TBs i word hword (oldDemand point.2)
        (cover i sign _ z point.1.2 (oldDemand point.2))
        (fun β v hv use => TB.safe_columns i u col sign j β v hv z
          ⟨⟨hz, point.1.2.1, hreadyT i _ hr⟩,
            (A.test i).mainDemandAt_onTail (L i).room (side := sign) (j := j) hz.1 use⟩ column)
        (fun q hq β v hv use => (paid q hq).pointwise.safe_columns i u col sign j β v hv z
          ⟨⟨hz, point.1.2.1, hreadyS i q hq _ hr⟩,
            (A.test i).mainDemandAt_onTail (Ls i q hq).room (side := sign) (j := j) hz.1 use⟩ column) hscale
      exact hjet.trans (mul_le_mul_of_nonneg_right hgrowLe (le_trans zero_le_one hscale))
    sourceCount := sourceBound
    sourcePrecision := rho * sp0
    sourcePrecision_positive := mul_pos hrho_pos hsp
    sources := sources
    source_count := fun i sign j α ha w hw dir => (spec i sign j α ha w hw dir).1
    source_precision := fun i sign j α ha w hw dir q => (item i sign j α ha w hw dir q).val.precision
    source_prefactor := fun i sign j α ha w hw dir q => (item i sign j α ha w hw dir q).val.prefactor
    source_cost := fun i sign j α ha w hw dir q => (item i sign j α ha w hw dir q).val.costLower
    lossFactor := derivLogCoeff T slot σ R *
      (TB.lossFactor + symbolConstant (fun q h => (TBs q h).lossFactor))
    lossFactor_nonnegative := mul_nonneg (derivLogCoeff_nonneg T slot σ R)
      (add_nonneg TB.lossFactor_nonnegative
        (symbolConstant_nonneg (fun q h => (TBs q h).lossFactor_nonnegative)))
    lossOffset := derivLogAdd T slot σ R + derivLogCoeff T slot σ R *
      (TB.lossOffset + symbolConstant (fun q h => (TBs q h).lossOffset))
    lossOffset_nonnegative := add_nonneg (derivLogAdd_nonneg T slot σ R)
      (mul_nonneg (derivLogCoeff_nonneg T slot σ R)
        (add_nonneg TB.lossOffset_nonnegative
          (symbolConstant_nonneg (fun q h => (TBs q h).lossOffset_nonnegative))))
    losses := by
      intro eta c hEta hc i sign j z U hz hctrl hScales sign' α hα word hword hz'
      exact output_loss_log_le T slot σ R L Ls L' hL TB TBs (fun q h => (paid q h).pointwise)
        eta c hEta hc i sign j z U hz ⟨hctrl, hScales⟩ hα word hword hz'
    join_losses := by
      intro eta c hEta hc i j z hjoin sign l α hl hα word hword hroom hz'
      exact output_join_loss_log_le T slot σ R L Ls L' hL TB TBs (fun q h => (paid q h).pointwise)
        eta c hEta hc i j z hjoin hl hα word hword hroom hz'
  }
  refine ⟨LB, ?_, ⟨outJoin, hout, hout_lt, ?_⟩, ?_⟩
  · intro empty others
    have grow : ∀ q : Fin m, (if h : p ≤ q then (TBs q h).sourceCount else 0) = 0 := by
      intro q
      split
      · exact others q ‹p ≤ q›
      · rfl
    have countZero : nSrc = 0 := by
      have emptyList : countList = 0 :: List.ofFn (fun _ : Fin m => (0 : ℕ)) := by
        unfold countList
        rw [empty, show (fun q : Fin m => if h : p ≤ q then (TBs q h).sourceCount else 0) = fun _ => 0
          from funext grow]
      unfold nSrc
      rw [emptyList]
      have allZero (xs : List ℕ) (zero : ∀ x ∈ xs, x = 0) : xs.foldr Nat.max 0 = 0 := by
        induction xs with
        | nil => rfl
        | cons a xs ih =>
          simp only [List.foldr_cons, zero a List.mem_cons_self,
            ih (fun x hx => zero x (List.mem_cons_of_mem _ hx)), Nat.max_self]
      apply allZero
      intro x hx
      rcases List.mem_cons.mp hx with same | member
      · exact same
      · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp member
        rfl
    simp only [LB, sourceBound, nBand, nPair, countZero, Nat.add_zero, mul_zero]
  · intro i sign j α ha w hw dir q
    exact (item i sign j α ha w hw dir q).property.1
  intro theta hT hS
  have hmin : ∀ xs : List ℝ, (∀ x ∈ xs, theta * B.sourcePrecision ≤ x) →
      theta * B.sourcePrecision ≤ xs.foldr min TB.sourcePrecision := by
    intro xs hx
    induction xs with
    | nil => exact hT.common_precision
    | cons x xs ih =>
      exact le_min (hx x List.mem_cons_self)
        (ih (fun y hy => hx y (List.mem_cons_of_mem x hy)))
  have hcommon : theta * B.sourcePrecision ≤ sp0 := by
    apply hmin precList
    intro x hx
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx
    split_ifs with hq
    · exact (hS q hq).common_precision
    · exact hT.common_precision
  refine {
    factor_nonnegative := mul_nonneg hT.factor_nonnegative B.joinReserve_positive.le
    common_precision := ?_
    reserve_dominates := ⟨outJoin, hout, hout_lt, ?_⟩
    sources_retained := ?_ }
  · change (theta * B.joinReserve) * B.sourcePrecision ≤ rho * sp0
    calc
      (theta * B.joinReserve) * B.sourcePrecision = B.joinReserve * (theta * B.sourcePrecision) := by ring
      _ ≤ B.joinReserve * sp0 := mul_le_mul_of_nonneg_left hcommon B.joinReserve_positive.le
      _ ≤ rho * sp0 := mul_le_mul_of_nonneg_right reserveKeep hsp.le
  · intro i sign j α ha w hw dir q node hm
    obtain ⟨a, hidx, hi, hs, hb, act, margin⟩ :=
      (item i sign j α ha w hw dir q).val.join theta ⟨hT, hS⟩ node hm
    exact ⟨a, hidx, hi, hs, hb, fun z hz => act z hz.2, margin⟩
  · intro i sign j α ha w hw dir q
    obtain ⟨a, hi, hs, hb, hm, hc, hp, hl, act⟩ :=
      (item i sign j α ha w hw dir q).property.2 theta ⟨hT, hS⟩
    exact ⟨a, hi, hs, hb, hm, hc, hp, hl, fun z hz => act z hz.2⟩

/-- The measured source floors of the selected derivative labels. -/
theorem derivLabelBounds_with_measuredLabelSources_exists (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (L : ∀ a, TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (hD : ∀ a, DerivEvalDomains π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B (fun a => Ls a q h))
    (paid : ∀ q hq, DerivativeMultiplierControl (symAtlas T.atlas σ) p π q (tailRequested p π R)
      TB.toTailLabelBoundsOn (TBs q hq))
    {rate : Bool → (j : Fin m) → Space j.val → ℝ} {symbolRate : ℝ}
    (measuredTail : ∃ r, r < 1 ∧ TailSourceFloorsByLabel TB.toTailLabelBoundsOn r rate)
    (measuredSymbols : ∀ q hq, ∃ r, r < 1 ∧
      TailSourceFloor (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise) r symbolRate)
    (symbolBudget : ∀ sign j α, rate sign j α ≤ symbolRate)
    (mixedBudget : ∀ sign (j : Fin m) (α a b' : Space j.val) (q : Fin m) (depth : q.val < j.val),
      (a, b') ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α →
      UnderPrefix p π ⟨j.castSucc, a⟩ → UnderPrefix q 0 ⟨j.castSucc, b'⟩ →
      a ⟨q.val, depth⟩ ≠ 0 → rate sign j α ≤ rate sign j a) :
    ∃ LB : TailLabelBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B L',
      (∃ r, B.joinReserve ≤ r ∧ r < 1 ∧ TailSourceFloorsByLabel LB r rate) ∧
      ∀ theta : ℝ,
        TailSourceFactorOutput B TB.toTailLabelBoundsOn theta →
        (∀ q hq, SharedTailSourceFactorOutput B (TBs q hq) theta) →
        TailSourceFactorOutput B LB (theta * B.joinReserve) := by
  obtain ⟨out, _, floor, factors⟩ := derivLabelBounds_with_measuredLabelSources_and_count_exists
    T slot σ R A E B L Ls L' hL hD TB TBs paid measuredTail measuredSymbols symbolBudget mixedBudget
  exact ⟨out, floor, factors⟩

set_option maxHeartbeats 5000000 in
/-- Select the derivative bounds and the measured floor on the same
finite sums. The product allowance is chosen after the finite inputs
and before its loss thresholds. -/
theorem derivLabelBounds_with_measuredSources_exists (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (L : ∀ a, TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (hD : ∀ a, DerivEvalDomains π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B (fun a => Ls a q h))
    (paid : ∀ q hq, DerivativeMultiplierControl (symAtlas T.atlas σ) p π q (tailRequested p π R)
      TB.toTailLabelBoundsOn (TBs q hq)) {rate : ℝ}
    (measuredTail : ∃ r, r < 1 ∧ TailSourceFloor TB.toTailLabelBoundsOn r rate)
    (measuredSymbols : ∀ q hq, ∃ r, r < 1 ∧
      TailSourceFloor (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise) r rate) :
    ∃ LB : TailLabelBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B L',
      (∃ r, B.joinReserve ≤ r ∧ r < 1 ∧ TailSourceFloor LB r rate) ∧
      ∀ theta : ℝ,
        TailSourceFactorOutput B TB.toTailLabelBoundsOn theta →
        (∀ q hq, SharedTailSourceFactorOutput B (TBs q hq) theta) →
        TailSourceFactorOutput B LB (theta * B.joinReserve) := by
  exact derivLabelBounds_with_measuredLabelSources_exists T slot σ R A E B L Ls L' hL hD
    TB TBs paid (rate := fun _ _ _ => rate) measuredTail measuredSymbols (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl)

/-- The selected differentiated tail retains the fraction determined by
the available input reserve, including when only the relative factors
of its own input tails are given. -/
theorem derivLabelBounds_with_reserveFactors_exists (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (L : ∀ a, TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (hD : ∀ a, DerivEvalDomains π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B (fun a => Ls a q h))
    (paid : ∀ q hq, DerivativeMultiplierControl (symAtlas T.atlas σ) p π q (tailRequested p π R)
      TB.toTailLabelBoundsOn (TBs q hq)) :
    ∃ LB : TailLabelBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B L',
      ∀ theta : ℝ, TailSourceFactorOutput B TB.toTailLabelBoundsOn theta →
        (∀ q hq, SharedTailSourceFactorOutput B (TBs q hq) theta) →
        TailSourceFactorOutput B LB (theta * B.joinReserve) := by
  have zero {U : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
      {ev : ∀ i, TailEvalOn U V (E i)} (X : TailLabelBoundsOn U V A E B ev) : TailSourceFloor X 0 0 := by
    intro i sign j α ha word hw dir q
    simp
  obtain ⟨bounds, _, retained⟩ := derivLabelBounds_with_measuredSources_exists T slot σ R A E B
    L Ls L' hL hD TB TBs paid (rate := 0) ⟨0, zero_lt_one, zero TB.toTailLabelBoundsOn⟩
    (fun q hq => ⟨0, zero_lt_one, zero (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise)⟩)
  exact ⟨bounds, retained⟩

#print axioms derivLabelBounds_with_measuredLabelSources_exists
#print axioms derivLabelBounds_with_measuredSources_exists
#print axioms derivLabelBounds_with_reserveFactors_exists

end Hilbert16.OwningSymbols
