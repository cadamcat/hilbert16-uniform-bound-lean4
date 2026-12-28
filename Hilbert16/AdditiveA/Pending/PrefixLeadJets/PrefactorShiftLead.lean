import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # The prefactor shifts at the nodes up to the outer leading node -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A logarithmic choice shift of the row `r` vanishes at every node `w ≤ r`: its nonzero entries
come from rows of `F` at nodes after `r`, and those rows vanish at and before their own node. -/
private theorem logChoiceShift_apply_eq_zero_of_le (r w : Fin m) (hw : w ≤ r)
    (δ : Option (Fin m)) : logChoiceShift F r δ w = 0 := by
  cases δ with
  | none => simp [logChoiceShift]
  | some u =>
    show (if F.coefficient r u ≠ 0 then -F.coefficient u else 0) w = 0
    split_ifs with h
    · have hru : r < u := by
        by_contra hle
        exact h (F.triangular r u (not_lt.mp hle))
      have hwu : F.coefficient u w = 0 := F.triangular u w (hw.trans hru.le)
      simp [hwu]
    · simp

/-- The charge base shift vanishes at the nodes before the outer leading node `i` and equals the
leading coefficient at `i`. -/
private theorem chargeBaseShift_apply_le_outer (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {v : Fin m} (hv : v ≤ additiveOuterLeadNode hmodel G) :
    chargeBaseShift hmodel G v =
      if v = additiveOuterLeadNode hmodel G then additiveOuterLeadCoeff hmodel G else 0 := by
  obtain ⟨-, hlead, hlow⟩ := chargeBaseShift_leading_local hmodel G
  rcases hv.lt_or_eq with hlt | heq
  · rw [hlow v hlt]
    simp [hlt.ne]
  · subst heq
    simp [hlead]

/-- At the nodes up to the outer leading node `i`, the bounded and the large prefactor shifts of
charge `n'` vanish except at `i`, where they are `n' A₀`: only the charge shift reaches `i`.

Proof sketch: unfold `boundedPrefactorShift`, `largePrefactorShift` (`PrefixShifts.lean:2497,2527`)
and evaluate with `Pi.add_apply`, `Pi.sub_apply`, `Pi.smul_apply`, `Finset.sum_apply`.
`chargeBaseShift_leading_local` (`PrefixValues.lean:866`) gives `chargeBaseShift v = 0` for
`v < i` and `= A₀` at `i`. `F.triangular i v hv` and, with `i < l` (`inner_retirement_order_local`),
`F.triangular l v` kill the rows. Each `logChoiceShift F i (δ t) v` and `logChoiceShift F l (γ t) v`
(`PrefixShifts.lean:2482`) is `0` for `none`, and for `some u` with nonzero row entry `u > i`
(triangularity), so `F.coefficient u v = 0` by `F.triangular u v`. Source: `06-additive.tex:1420–1430`. -/
theorem prefactorShift_le_lead (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (n' : ℕ) {v : Fin m} (hv : v ≤ additiveOuterLeadNode hmodel G) :
    (∀ (bpow : ℤ) (fpow : ℕ) (δ : Fin fpow → Option (Fin m)),
      boundedPrefactorShift hmodel X G n' bpow δ v =
        if v = additiveOuterLeadNode hmodel G then (n' : ℝ) * additiveOuterLeadCoeff hmodel G
        else 0) ∧
    (∀ (r0 : Fin G.primaryCount), G.clockExpression 0 = .primary r0 →
      ∀ (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)),
        largePrefactorShift hmodel X G r0 n' π γ δ v =
          if v = additiveOuterLeadNode hmodel G then (n' : ℝ) * additiveOuterLeadCoeff hmodel G
          else 0) := by
  refine ⟨fun bpow fpow δ => ?_, fun r0 hc π γ δ => ?_⟩
  · have hFi : F.coefficient (additiveOuterLeadNode hmodel G) v = 0 := F.triangular _ _ hv
    unfold boundedPrefactorShift
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      logChoiceShift_apply_eq_zero_of_le (F := F) _ _ hv, Finset.sum_const_zero, hFi, mul_zero,
      sub_zero, add_zero]
    rw [chargeBaseShift_apply_le_outer hmodel G hv]
    split_ifs <;> ring
  · have hil : additiveOuterLeadNode hmodel G < primaryLead (G.primary r0) :=
      (inner_retirement_order_local hmodel G hc).1
    have hFl : F.coefficient (primaryLead (G.primary r0)) v = 0 :=
      F.triangular _ _ (hv.trans hil.le)
    have hFi : F.coefficient (additiveOuterLeadNode hmodel G) v = 0 := F.triangular _ _ hv
    unfold largePrefactorShift
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      logChoiceShift_apply_eq_zero_of_le (F := F) _ _ hv,
      logChoiceShift_apply_eq_zero_of_le (F := F) _ _ (hv.trans hil.le),
      Finset.sum_const_zero, hFl, hFi, mul_zero, sub_zero, add_zero]
    rw [chargeBaseShift_apply_le_outer hmodel G hv]
    split_ifs <;> ring

end Hilbert16.AdditiveA
