import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalModels.HolomorphicStableRoom
/-! # Product rooms for independent shifted one-rate fields -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- A small independent middle shift keeps the entire slow interval in
the original time tube. The size depends on the fixed field room.
Source: 10-terminal.tex:973–1029. -/
theorem complex_middle_shift_room (r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ)
    (hsmall : ρ ≤ 1/16) (hroom : ρ ≤ r/16) (t δ : ℂ)
    (ht : ∃ s ∈ Icc (0 : ℝ) 1, ‖t-(s : ℂ)‖ < ρ) (hδ : ‖δ‖ < ρ) :
    ∃ s ∈ Icc (0 : ℝ) 1, ‖δ+(1-2*δ)*t-(s : ℂ)‖ < r := by
  obtain ⟨s, hs, hts⟩ := ht
  have hsabs : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have htbound : ‖t‖ ≤ 2 := by
    have h := norm_add_le (t-(s : ℂ)) (s : ℂ)
    rw [sub_add_cancel] at h
    linarith
  have hfactor : ‖1-2*t‖ ≤ 5 := by
    calc ‖(1 : ℂ)-2*t‖ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ)*t‖ := norm_sub_le _ _
      _ = 1+2*‖t‖ := by simp [norm_mul]
      _ ≤ 5 := by linarith
  have hid : δ+(1-2*δ)*t-(s : ℂ) = (t-(s : ℂ))+δ*(1-2*t) := by ring
  refine ⟨s, hs, ?_⟩
  rw [hid]
  calc ‖(t-(s : ℂ))+δ*(1-2*t)‖ ≤ ‖t-(s : ℂ)‖+‖δ‖*‖1-2*t‖ := by
        simpa only [norm_mul] using norm_add_le (t-(s : ℂ)) (δ*(1-2*t))
    _ ≤ ‖t-(s : ℂ)‖+‖δ‖*5 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hfactor (norm_nonneg δ))
    _ < r := by linarith

def MixedBoundedWFieldRoom.integerRadius {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ) : ℝ :=
  min (1/16) (R.radius/16)

theorem MixedBoundedWFieldRoom.integerRadius_positive {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ) :
    0 < R.integerRadius := lt_min (by norm_num) (div_pos R.radius_positive (by norm_num))

/-- Time, state, fast amplitudes, shift and all original bounded
parameters have one independent product room for the SAME scaled field.
No physical relation between shift and clocks is imposed in this room.
Source: 10-terminal.tex:973–1029. -/
theorem MixedBoundedWFieldRoom.integerField_room {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (t y : ℂ) (E : ComplexSpace S.left.count)
    (H : ComplexSpace S.right.count) (α : ComplexSpace (mixedIntegerOrdinaryCount S))
    (ht : ∃ s ∈ Icc (0 : ℝ) 1, ‖t-(s : ℂ)‖ < R.integerRadius)
    (hy : ‖y‖ < R.integerRadius) (hE : ‖E‖ < R.integerRadius) (hH : ‖H‖ < R.integerRadius)
    (hα : ‖α-complexify (mixedIntegerParameter 0 ξ)‖ < R.integerRadius) :
    mixedIntegerPack S t E H y α ∈ (R.integerField N).domain := by
  have hr : R.integerRadius < R.radius :=
    (min_le_right _ _).trans_lt (by linarith [R.radius_positive])
  have hδ : ‖α 0‖ < R.integerRadius := by
    simpa only [Pi.sub_apply, complexify, mixedIntegerParameter, Fin.cons_zero,
      Complex.ofReal_zero, sub_zero] using
      (norm_le_pi_norm (α-complexify (mixedIntegerParameter 0 ξ)) 0).trans_lt hα
  have hξ : ‖(fun j => α j.succ)-complexify ξ‖ < R.integerRadius := by
    apply (pi_norm_lt_iff R.integerRadius_positive).mpr
    intro j
    simpa only [Pi.sub_apply, complexify, mixedIntegerParameter, Fin.cons_succ] using
      (norm_le_pi_norm (α-complexify (mixedIntegerParameter 0 ξ)) j.succ).trans_lt hα
  have hαeq : α = mixedIntegerParameter (α 0) (fun j => α j.succ) := by
    ext j
    refine Fin.cases rfl (fun j => rfl) j
  change mixedIntegerToGauge S _ ∈ R.field.domain
  rw [hαeq, mixedIntegerToGauge_pack]
  have hs := complex_middle_shift_room R.radius R.integerRadius R.radius_positive R.integerRadius_positive
    (min_le_left _ _) (min_le_right _ _) t (α 0) ht hδ
  have hcombined : ‖mixedBoundedWFieldParameter S E H (fun j => α j.succ) -
      complexify (mixedBoundedWFieldParameter S 0 0 ξ)‖ < R.radius := by
    apply (pi_norm_lt_iff R.radius_positive).mpr
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [Pi.sub_apply, mixedBoundedWFieldParameter, Fin.append_left, complexify,
          Pi.zero_apply, Complex.ofReal_zero, sub_zero] using (norm_le_pi_norm E j).trans_lt (hE.trans hr)
      · simpa only [Pi.sub_apply, mixedBoundedWFieldParameter, Fin.append_left, Fin.append_right,
          complexify, Pi.zero_apply, Complex.ofReal_zero, sub_zero] using
          (norm_le_pi_norm H j).trans_lt (hH.trans hr)
    · simpa [mixedBoundedWFieldParameter, complexify] using!
        (norm_le_pi_norm ((fun j => α j.succ)-complexify ξ) j).trans_lt (hξ.trans hr)
  have hp : mixedBoundedWPack S (α 0+(1-2*α 0)*t) y E H (fun j => α j.succ) =
      complexSlowArgument (mixedBoundedWFieldParameter S E H (fun j => α j.succ))
        (α 0+(1-2*α 0)*t) y := by
    ext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · fin_cases j <;> rfl
    · simp only [mixedBoundedWPack, complexSlowArgument, Fin.append_right]
  rw [hp]
  exact R.room _ _ _ hs (hy.trans hr) hcombined

end Hilbert16.RawPackets
