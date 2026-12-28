import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The bounded prefactor shifts agree with the charge shift before the outer first index -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Before the first index `s = σ(i)` of the outer leading row, every bounded prefactor shift of charge `n'` is `n'` times the
charge base shift.

Proof sketch: `boundedPrefactorShift` (`PrefixShiftsBase.lean:2527`) is `n' · cbs − (bpow/d) F_i + Σ_t logChoiceShift F i (δ t)`;
`F_i` vanishes before `s` (`flagFirstIndex_zero_of_lt_local`), and `logChoiceShift F i (some v) = −F_v` only when `F_{iv} ≠ 0`, which
forces `v ≥ s` (`flagFirstIndex_zero_of_lt_local` again), and `F_v` vanishes at the indices `≤ v` (`F.triangular`), hence at
`u < s ≤ v`; `logChoiceShift F i none = 0`. Evaluate (`Pi.add_apply`, `Pi.smul_apply`, `Finset.sum_apply`). Source:
`06-additive.tex:1209–1252`. -/
theorem boundedPrefactorShift_below (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (n' : ℕ) (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m)) (u : Fin m)
    (hu : u.val < flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    boundedPrefactorShift hmodel X G n' bpow δ u = (n' : ℝ) * chargeBaseShift hmodel G u := by
  classical
  -- The outer lead row `F_i` vanishes at `u`, since `u` lies before its first index.
  have hFi : F.coefficient (additiveOuterLeadNode hmodel G) u = 0 :=
    flagFirstIndex_zero_of_lt_local u.isLt hu
  -- Each logarithmic choice term vanishes at `u`.
  have hlog : ∀ t : Fin fpow, logChoiceShift F (additiveOuterLeadNode hmodel G) (δ t) u = 0 := by
    intro t
    cases hδ : δ t with
    | none => simp [logChoiceShift]
    | some v =>
      simp only [logChoiceShift]
      split_ifs with hne
      · have hsv : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) ≤ v.val := by
          by_contra hlt
          exact hne (flagFirstIndex_zero_of_lt_local v.isLt (not_le.mp hlt))
        have hle : u ≤ v := Fin.le_iff_val_le_val.mpr (le_trans (le_of_lt hu) hsv)
        simp [F.triangular v u hle]
      · simp
  simp only [boundedPrefactorShift, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, hFi, hlog, Finset.sum_const_zero, mul_zero, sub_zero, add_zero]

end Hilbert16.AdditiveA
