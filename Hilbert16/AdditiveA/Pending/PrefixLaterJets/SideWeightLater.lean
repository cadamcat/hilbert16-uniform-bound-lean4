import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Family
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.PlanRoom
/-! # The plan side weight pays the losses of the later prefactor terms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem additiveTermCount_nonneg (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : TransitionRequest m)
    (ν : Space m) : 0 ≤ additiveTermCount hmodel X G t ν := by
  unfold additiveTermCount
  have : 0 ≤ ∑ l : Fin m, |ν l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

/-- A prefactor term whose Cauchy count is at most the count of its transition has its loss paid
by a quarter of the plan side weight. Source: `02-flags.tex:602–615`; `06-additive.tex:1366–1434`. -/
theorem laterTermLoss_le_sideWeight (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (ν : Space m) (hν : additiveTermCount hmodel X G t ν ≤ additiveTransitionCount hmodel X G word t) :
    4 * laterTermLoss hmodel X G t
        ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).cutoff ν ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight := by
  classical
  set P0 := buildInitialPlan_local
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)) R' with hP0
  set W := P0.working with hWdef
  have hw : additivePrefixSideWeight hmodel X G word W ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
    fitPlanRoom_sideWeight _ _ _ _ _
  have htW : t ∈ W.transitions := ht
  -- the count of `t` is at most the maximum over the plan's transitions
  have hfold : additiveTransitionCount hmodel X G word t ≤
      W.transitions.foldr (fun t s => max (additiveTransitionCount hmodel X G word t) s) 0 := by
    generalize W.transitions = l at htW ⊢
    induction l with
    | nil => simp at htW
    | cons u l ih =>
        simp only [List.mem_cons] at htW
        simp only [List.foldr]
        rcases htW with rfl | htW
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih htW)
  have hsplit : additivePrefixSideWeight hmodel X G word W =
      16 + additivePrefixDominanceWeight hmodel X G + maxTransitionBudget_local W +
        maxPrefixMass_local W + (maxDerivativeLength_local W : ℝ) +
        additivePrefixBudgetSideWeight hmodel X G W + additivePrefixTransitionSideWeight hmodel X G word W := by
    simp only [additivePrefixSideWeight, additivePrefixDominanceWeight]
    ring
  have h1 := additivePrefixDominanceWeight_nonneg hmodel X G
  have h2 := maxTransitionBudget_nonneg_local W
  have h3 := maxPrefixMass_nonneg_local W
  have h4 : (0 : ℝ) ≤ (maxDerivativeLength_local W : ℝ) := Nat.cast_nonneg _
  have h5 := additivePrefixBudgetSideWeight_nonneg hmodel X G W
  have htrans : additivePrefixTransitionSideWeight hmodel X G word W ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight := by
    linarith
  have hem := additivePrefixExponentMass_nonneg hmodel X G
  -- the loss is at most the term count times `1 + mass`
  set N : ℝ := (((additiveGeomPresentation hmodel X G).matchDegree t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le ν) : ℕ) : ℝ) +
      (((additiveGeomPresentation hmodel X G).transitionDegree t.band.val t.band.isLt
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le ν) (max 0 t.budget + 1 - ν t.band) : ℕ) : ℝ) + 1
    with hNdef
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  set Sν : ℝ := ∑ l : Fin m, |ν l| with hSν
  have hS0 : 0 ≤ Sν := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcount : additiveTermCount hmodel X G t ν = 4 * N + Sν := rfl
  have hloss : laterTermLoss hmodel X G t
      ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).cutoff ν =
      Sν + additivePrefixExponentMass hmodel X G * N := rfl
  rw [hloss]
  have hC : 4 * N + Sν ≤ W.transitions.foldr (fun t s => max (additiveTransitionCount hmodel X G word t) s) 0 := by
    rw [← hcount]; exact hν.trans hfold
  set Cm := W.transitions.foldr (fun t s => max (additiveTransitionCount hmodel X G word t) s) 0 with hCm
  have htr : additivePrefixTransitionSideWeight hmodel X G word W =
      4 * (1 + Cm) * (1 + additivePrefixExponentMass hmodel X G) := rfl
  have hmain : 4 * (Sν + additivePrefixExponentMass hmodel X G * N) ≤
      4 * (1 + Cm) * (1 + additivePrefixExponentMass hmodel X G) := by
    have hCm0 : 0 ≤ Cm := le_trans (by positivity) hC
    nlinarith
  linarith

/-- The bounded prefactor terms of a transition are among the terms of its Cauchy count.
Source: `06-additive.tex:1385–1434`. -/
theorem boundedTerm_count_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (t : TransitionRequest m)
    (e : Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m))
    (he : e ∈ boundedTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues)) :
    additiveTermCount hmodel X G t
        (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2) ≤
      additiveTransitionCount hmodel X G word t := by
  classical
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  have hnn := additiveTermCount_nonneg hmodel X G t
  have hA : 0 ≤ additiveTermCount hmodel X G t 0 := hnn 0
  have hB : 0 ≤ ∑ π ∈ X.prefactors word t.sign n', ∑ δ : Fin π.2.2.2 → Option (Fin m),
      additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.2.1 δ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _
  have hD : 0 ≤ (match G.clockExpression 0 with
      | .primary r0 => ∑ π ∈ X.prefactors word t.sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
          ∑ δ : Fin π.2.2.2 → Option (Fin m),
            additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' π γ δ)
      | .ordinary _ => (0 : ℝ)) := by
    split
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _
    · exact le_rfl
  have hCsum : additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' e.1.1 e.2) ≤
      ∑ π ∈ X.boundedPrefactors word t.sign n', ∑ δ : Fin π.2 → Option (Fin m),
        additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.1 δ) := by
    have hmem := Finset.mem_sigma.mp he
    have h1 : additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' e.1.1 e.2) ≤
        ∑ δ : Fin e.1.2 → Option (Fin m),
          additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' e.1.1 δ) :=
      Finset.single_le_sum (f := fun δ => additiveTermCount hmodel X G t
        (boundedPrefactorShift hmodel X G n' e.1.1 δ)) (fun _ _ => hnn _) (Finset.mem_univ e.2)
    exact h1.trans (Finset.single_le_sum (f := fun π => ∑ δ : Fin π.2 → Option (Fin m),
      additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.1 δ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _) hmem.1)
  have hdef : additiveTransitionCount hmodel X G word t =
      additiveTermCount hmodel X G t 0 +
        (∑ π ∈ X.prefactors word t.sign n', ∑ δ : Fin π.2.2.2 → Option (Fin m),
          additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.2.1 δ)) +
        (∑ π ∈ X.boundedPrefactors word t.sign n', ∑ δ : Fin π.2 → Option (Fin m),
          additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.1 δ)) +
        (match G.clockExpression 0 with
          | .primary r0 => ∑ π ∈ X.prefactors word t.sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
              ∑ δ : Fin π.2.2.2 → Option (Fin m),
                additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' π γ δ)
          | .ordinary _ => 0) := rfl
  rw [hdef]
  linarith

end Hilbert16.AdditiveA
