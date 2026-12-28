import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalSeamSourcesClock
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.Pending.UniformSeamJoinSources
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.UniformFamilies
/-! # The seam sources at rate thresholds

The loss of the seam tends to zero with the absolute position. A bound on
the smallest reference logarithm pays for that position and the resulting
seam source has a fixed precision and prefactor.
Source: `03-separation.tex:270–294,379–411,1335–1374`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

open private norm_le_exp_logPlusNorm from Hilbert16.Separation.Pending.UniformSeamJoinSources

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected seam uses the accuracy of its two pieces at this join. -/
theorem exists_uniform_seam_join_sources_clockFree_atRate {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (L : VanishingModulus) (K β : ℝ) (hK : 0 < K)
    (hβ : 0 < β) :
    ∃ H₀ : RateThreshold m, familyGate A H₀ ∧ H₀.ClockFree ∧ ∃ c' K' : ℝ, 0 < c' ∧ 0 < K' ∧ c' = min (β / 2) 1 ∧
      ∀ H : RateThreshold m, ThresholdAbove A H H₀ →
        ∀ (i : ι) (E : PacketEvaluation C (A.test i)) (sign : Bool) {p : Fin m} {ell : Space m}
          (σ : StateSeams (A.test i) H p), σ.loss = L →
          ∀ (piece : ∀ j : Fin m, j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
              (((A.test i).geometry.room sign j).domain ∩
                E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
            (j : Fin m) (hj : j < p),
            (∀ z ∈ (A.test i).geometry.room sign j |>.collar, (A.test i).InWindow H z.re →
              ‖(piece j hj.le).jet [] z -
                (piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
                  (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
                K * Real.exp (-β * (A.test i).path.joinCost j z.re)) →
            ∃ Q : SeamJoinSourceAt E sign σ ((piece j hj.le).jet [])
                ((piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
                  (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet []) j hj,
              sourceWithin Q.source c' K' := by
  classical
  let c' : ℝ := min (β / 2) 1
  let K' : ℝ := 2 * K
  have hc' : 0 < c' := by
    dsimp [c']
    exact lt_min (by linarith) zero_lt_one
  have hK' : 0 < K' := by
    dsimp [K']
    positivity
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm : 0 < m := by
      have hlast := (A.test i₀).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : ∀ i, (A.test i).path.smallestNode = last := by
      intro i
      apply Fin.ext
      have h := (A.test i).path.smallest_last
      dsimp [last]
      omega
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons last
    have hsmall : ∀ᶠ u : ℝ in atTop, L.value u < β / 2 :=
      L.tends_zero.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 hsmall
    let H₀ : RateThreshold m := ⟨[(.logarithm last, Real.exp U)]⟩
    have hgate : familyGate A H₀ := by
      intro e' he'
      change e' ∈ [(.logarithm last, Real.exp U)] at he'
      rcases List.mem_singleton.mp he' with he'
      subst e'
      exact ⟨e, he, heq.symm⟩
    refine ⟨H₀, hgate, clockFree_singleton trivial, c', K', hc', hK', rfl, ?_⟩
    intro H hAbove i E sign p ell σ hσ piece j hj close
    let b : Fin m := ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
    have hble : b ≤ p := by
      change j.val + 1 ≤ p.val
      exact Nat.succ_le_of_lt hj
    let lower : ℂ → ℂ := (piece j hj.le).jet []
    let upper : ℂ → ℂ := (piece b hble).jet []
    let collar : Set ℂ := (A.test i).geometry.room sign j |>.collar
    let cutoff : ℂ → ℂ := (σ.rule sign j hj).value
    let defect : ℂ → ℂ := fun z =>
      fderiv ℝ cutoff z Complex.I - Complex.I * fderiv ℝ cutoff z 1
    let sourceValue : ℂ → ℂ := fun z =>
      if z ∈ collar ∧ (A.test i).InWindow H z.re then (upper z - lower z) * defect z else 0
    let source : PacketSource E sign b H := {
      mechanism := .join j (by
        change j.val < j.val + 1
        omega)
      value := sourceValue
      support := by
        intro z hz
        change sourceValue z ≠ 0 at hz
        change z ∈ collar
        by_contra hnot
        simp [sourceValue, hnot] at hz
      cost := fun z => (A.test i).path.joinCost j z.re
      costLower := 1
      costLower_positive := zero_lt_one
      cost_comparison := by
        intro z hz hready hne
        change 1 * (A.test i).path.joinCost j z.re ≤
          (A.test i).path.joinCost j z.re
        exact le_of_eq (one_mul _)
      cost_positive := by
        intro z hz hready hne
        have hcol : z ∈ collar := by
          by_contra hnot
          simp [sourceValue, hnot] at hne
        have hrate : 0 < (A.test i).path.rate j z.re :=
          (A.test i).geometry.rates_positive sign j z.re hcol.1.1
        change 0 < (A.test i).path.scale j z.re / (A.test i).path.rate j z.re
        exact div_pos (Real.exp_pos _) hrate
      prefactor := K'
      prefactor_positive := hK'
      precision := β / 2
      precision_positive := by linarith
      estimate := by
        intro z hzdom hready
        by_cases hw : z ∈ collar ∧ (A.test i).InWindow H z.re
        · have hcol := hw.1
          have hpath : (A.test i).path.start < z.re := by
            apply (A.test i).geometry.path_start.trans_lt
            have hcommon : (A.test i).geometry.commonStart < z.re := by
              rw [← (A.test i).geometry.common_start sign j]
              exact hcol.1.1
            exact hcommon
          have hclockReady : H₀.Ready (A.test i).path z.re := hAbove i z.re hready
          have hclock : Real.exp U ≤ (A.test i).path.referenceLog last z.re := by
            have h := hclockReady (.logarithm last, Real.exp U) (by simp [H₀])
            simpa [RateExpression.eval] using h
          have hlog : (A.test i).path.referenceLog last z.re = Real.exp z.re := by
            rw [← hlast i]
            exact (A.test i).path.smallest_log z.re hpath
          have hUle : U ≤ z.re := by
            apply Real.exp_le_exp.mp
            calc
              Real.exp U ≤ (A.test i).path.referenceLog last z.re := hclock
              _ = Real.exp z.re := hlog
          have hL : L.value z.re ≤ β / 2 := le_of_lt (hU z.re hUle)
          have hIlog := σ.loss_bound sign j hj z hcol hready Complex.I (by simp)
          have h1log := σ.loss_bound sign j hj z hcol hready 1 (by simp)
          rw [hσ] at hIlog h1log
          have hI : ‖fderiv ℝ cutoff z Complex.I‖ ≤
              Real.exp (L.value z.re * (A.test i).path.joinCost j z.re) := by
            exact (norm_le_exp_logPlusNorm _).trans
              (Real.exp_le_exp.mpr hIlog)
          have h1 : ‖fderiv ℝ cutoff z 1‖ ≤
              Real.exp (L.value z.re * (A.test i).path.joinCost j z.re) := by
            exact (norm_le_exp_logPlusNorm _).trans
              (Real.exp_le_exp.mpr h1log)
          have hdefect : ‖defect z‖ ≤
              2 * Real.exp (L.value z.re * (A.test i).path.joinCost j z.re) := by
            dsimp [defect]
            calc
              _ ≤ ‖fderiv ℝ cutoff z Complex.I‖ +
                  ‖Complex.I * fderiv ℝ cutoff z 1‖ := norm_sub_le _ _
              _ = ‖fderiv ℝ cutoff z Complex.I‖ + ‖fderiv ℝ cutoff z 1‖ := by
                simp [norm_mul]
              _ ≤ Real.exp (L.value z.re * (A.test i).path.joinCost j z.re) +
                  Real.exp (L.value z.re * (A.test i).path.joinCost j z.re) :=
                add_le_add hI h1
              _ = 2 * Real.exp (L.value z.re * (A.test i).path.joinCost j z.re) := by ring
          have hcost : 0 < (A.test i).path.joinCost j z.re := by
            change 0 < (A.test i).path.scale j z.re / (A.test i).path.rate j z.re
            exact div_pos (Real.exp_pos _)
              ((A.test i).geometry.rates_positive sign j z.re hcol.1.1)
          have hdiff : ‖upper z - lower z‖ ≤ K *
              Real.exp (-β * (A.test i).path.joinCost j z.re) := by
            dsimp [upper, lower]
            rw [norm_sub_rev]
            exact close z hcol hw.2
          have hexpProduct :
              Real.exp (-β * (A.test i).path.joinCost j z.re) *
                Real.exp (L.value z.re * (A.test i).path.joinCost j z.re) ≤
              Real.exp (-(β / 2) * (A.test i).path.joinCost j z.re) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hcoef : L.value z.re - β / 2 ≤ 0 := by linarith
            have hprod := mul_nonpos_of_nonpos_of_nonneg hcoef hcost.le
            nlinarith
          simp only [sourceValue, if_pos hw]
          change ‖(upper z - lower z) * defect z‖ ≤
            (2 * K) * Real.exp (-(β / 2) * (A.test i).path.joinCost j z.re)
          calc
            _ = ‖upper z - lower z‖ * ‖defect z‖ := norm_mul _ _
            _ ≤ (K * Real.exp (-β * (A.test i).path.joinCost j z.re)) *
                (2 * Real.exp (L.value z.re * (A.test i).path.joinCost j z.re)) :=
              mul_le_mul hdiff hdefect (norm_nonneg _) (by positivity)
            _ = (2 * K) *
                (Real.exp (-β * (A.test i).path.joinCost j z.re) *
                  Real.exp (L.value z.re * (A.test i).path.joinCost j z.re)) := by ring
            _ ≤ (2 * K) *
                Real.exp (-(β / 2) * (A.test i).path.joinCost j z.re) :=
              mul_le_mul_of_nonneg_left hexpProduct (by positivity)
        · simp only [sourceValue, if_neg hw, norm_zero]
          positivity
    }
    refine ⟨⟨source, rfl, ?_⟩, ?_⟩
    · intro z hz hw
      change sourceValue z = (upper z - lower z) * defect z
      simp [sourceValue, collar, hz, hw]
    · constructor
      · dsimp [c', source]
        exact min_le_left _ _
      · constructor
        · dsimp [K', source]
          exact le_rfl
        · dsimp [c', source]
          exact (min_le_right _ _)
  · refine ⟨⟨[]⟩, ?_, clockFree_nil, c', K', hc', hK', rfl, ?_⟩
    · intro e he
      simp at he
    · intro H hAbove i
      exact (hι ⟨i⟩).elim

/-- One comparison of the smallest reference logarithm suffices for the seam sources. -/
theorem exists_uniform_seam_join_sources_clockFree_withRate {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (L : VanishingModulus) (K β : ℝ) (hK : 0 < K)
    (hβ : 0 < β) :
    ∃ H₀ : RateThreshold m, familyGate A H₀ ∧ H₀.ClockFree ∧ ∃ c' K' : ℝ, 0 < c' ∧ 0 < K' ∧ c' = min (β / 2) 1 ∧
      ∀ H : RateThreshold m, ThresholdAbove A H H₀ →
        ∀ (i : ι) (E : PacketEvaluation C (A.test i)) (sign : Bool) {p : Fin m} {ell : Space m}
          (σ : StateSeams (A.test i) H p), σ.loss = L →
          ∀ (piece : ∀ j : Fin m, j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
              (((A.test i).geometry.room sign j).domain ∩
                E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
            (J : PieceJoinErrors piece H), J.joinConstant ≤ K → β ≤ J.joinPrecision →
          ∀ (j : Fin m) (hj : j < p),
            ∃ Q : SeamJoinSourceAt E sign σ ((piece j hj.le).jet [])
                ((piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
                  (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet []) j hj,
              sourceWithin Q.source c' K' := by
  obtain ⟨H₀, gate, free, c, K', c0, K0, cEq, choose⟩ :=
    exists_uniform_seam_join_sources_clockFree_atRate A (C := C) L K β hK hβ
  refine ⟨H₀, gate, free, c, K', c0, K0, cEq, ?_⟩
  intro H above i E sign p ell σ hσ piece J hJK hβJ j hj
  refine choose H above i E sign σ hσ piece j hj ?_
  intro z hz hwindow
  have cost0 : 0 ≤ (A.test i).path.joinCost j z.re :=
    div_nonneg (Real.exp_pos _).le ((A.test i).geometry.rates_positive sign j z.re hz.1.1).le
  exact (J.join_error j hj z hz hwindow).trans
    (mul_le_mul hJK (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hβJ) cost0)) (Real.exp_pos _).le hK.le)

#print axioms exists_uniform_seam_join_sources_clockFree_atRate
#print axioms exists_uniform_seam_join_sources_clockFree_withRate

end Hilbert16.CleanRoom
