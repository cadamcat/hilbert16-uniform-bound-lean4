import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedEntireCapRate
/-! # Real gap speed between successive free nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Consecutive free nodes keep their exact uncapped or capped increment.
The increment's relative speed lies between one and the speed of the
following free node once the retained later free speeds are ordered.
Source: `02-flags.tex:289–322,426–447`. -/
theorem FreePath.adjacentFreeGap_rateBounds (P : FreePath F) (rules : FollowsFreeRules P)
    {l next : Fin k} (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1)
    {t : ℝ} (started : P.start < t)
    (laterSpeedOne : ∀ j, F.freeNode l < F.freeNode j → 1 ≤ P.rate (F.freeNode j) t)
    (laterOrder : ∀ j, F.freeNode next ≤ F.freeNode j → P.rate (F.freeNode j) t ≤ P.rate (F.freeNode next) t) :
    let gap := P.referenceLog (F.freeNode l) t - P.referenceLog (F.freeNode next) t
    let speed := P.rate (F.freeNode l) t - P.rate (F.freeNode next) t
    0 < gap ∧ gap ≤ speed ∧ speed ≤ P.rate (F.freeNode next) t * gap := by
  intro gap speed
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  have realFree (u : ℝ) (hu : P.start < u) (j : Fin k) :
      P.freeLog (u : ℂ) j = (P.referenceLog (F.freeNode j) u : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using (P.free_agreement j u hu).symm
    · simpa only [Complex.ofReal_im] using P.freeLog_real u hu j
  have realDeriv (j : Fin k) : HasDerivAt (P.referenceLog (F.freeNode j)) (P.rate (F.freeNode j) t) t :=
    (((P.referenceLog_smooth _).differentiable (by simp)) t).hasDerivAt
  have gapDeriv := (realDeriv l).sub (realDeriv next)
  rcases rule l with ⟨last, _⟩ | ⟨successor, succIndex, uncapped | capped⟩ |
    ⟨length, chain, _, lengthPositive, first, _, links, _⟩
  · have := (F.freeNode next).isLt
    omega
  · have same := F.freeNode.injective (Fin.ext (succIndex.trans adjacent.symm))
    subst successor
    obtain ⟨_, positive, _, formula⟩ := uncapped
    let x₀ := Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next))
    let x (u : ℝ) := x₀ * Real.exp (u - P.anchor)
    have realGap (u : ℝ) (hu : P.start < u) :
        P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u = x u := by
      apply Complex.ofReal_injective
      have complex : (P.referenceLog (F.freeNode l) u : ℂ) =
          (P.referenceLog (F.freeNode next) u : ℂ) + (x u : ℂ) := by
        simpa only [realFree u hu l, realFree u hu next, x, Complex.ofReal_mul, Complex.ofReal_exp,
          Complex.ofReal_sub, x₀] using formula (u : ℂ)
      rw [Complex.ofReal_sub, complex]
      ring
    have xDeriv : HasDerivAt x (x t) t := by
      simpa only [id_eq, x, mul_one, one_mul] using
        ((hasDerivAt_id t).sub_const P.anchor).exp.const_mul x₀
    have germ : (fun u => P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u)
        =ᶠ[𝓝 t] x := (show ∀ᶠ u in 𝓝 t, P.start < u from Ioi_mem_nhds started).mono realGap
    have speedEq : speed = x t := gapDeriv.deriv.symm.trans (germ.deriv_eq.trans xDeriv.deriv)
    have gapEq : gap = x t := realGap t started
    have xPos : 0 < x t := mul_pos positive (Real.exp_pos _)
    have successorRate := laterSpeedOne next (Fin.lt_def.mpr (by omega))
    rw [speedEq, gapEq]
    exact ⟨xPos, le_rfl, (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right successorRate xPos.le)⟩
  · have same := F.freeNode.injective (Fin.ext (succIndex.trans adjacent.symm))
    subst successor
    obtain ⟨d, child, owner, tuningPositive, _, _, _, _, offsetPositive, formula⟩ := capped
    let δ := Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next))
    let y₀ := tuning l * A.scale q (F.freeNode child)
    let x₀ := y₀ * Real.log (y₀ / (y₀ - δ))
    let x (u : ℝ) := x₀ * Real.exp (u - P.anchor)
    let y (u : ℝ) := tuning l * Real.exp (P.referenceLog (F.freeNode child) u)
    let v := P.rate (F.freeNode child) t
    let cap (u : ℝ) := y u * (1 - Real.exp (-(x u / y u)))
    have realGap (u : ℝ) (hu : P.start < u) :
        P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u = cap u := by
      apply Complex.ofReal_injective
      have complex : (P.referenceLog (F.freeNode l) u : ℂ) =
          (P.referenceLog (F.freeNode next) u : ℂ) + (cap u : ℂ) := by
        simpa only [realFree u hu l, realFree u hu next, realFree u hu child,
          cap, x, y, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
          Complex.ofReal_div, Complex.ofReal_one, x₀, y₀, δ] using formula (u : ℂ)
      rw [Complex.ofReal_sub, complex]
      ring
    have xDeriv : HasDerivAt x (x t) t := by
      simpa only [id_eq, x, mul_one, one_mul] using
        ((hasDerivAt_id t).sub_const P.anchor).exp.const_mul x₀
    have yDeriv : HasDerivAt y (v * y t) t := by
      convert (realDeriv child).exp.const_mul (tuning l) using 1 <;> (dsimp only [y, v]; ring)
    have xPos : 0 < x t := mul_pos offsetPositive (Real.exp_pos _)
    have yPos : 0 < y t := mul_pos tuningPositive (Real.exp_pos _)
    have capDeriv := entireCap_hasDerivAt xDeriv yDeriv yPos.ne'
    have germ : (fun u => P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u)
        =ᶠ[𝓝 t] cap := (show ∀ᶠ u in 𝓝 t, P.start < u from Ioi_mem_nhds started).mono realGap
    have speedEq := gapDeriv.deriv.symm.trans (germ.deriv_eq.trans capDeriv.deriv)
    have gapEq : gap = cap t := realGap t started
    have vOne := laterSpeedOne child owner.2.2.1
    have childAfter : F.freeNode next ≤ F.freeNode child :=
      Fin.le_def.mpr (by have := Fin.lt_def.mp owner.2.2.1; omega)
    have result := entireCap_speedBounds yPos (div_pos xPos yPos) vOne
    rw [gapEq]
    change 0 < cap t ∧ cap t ≤ speed ∧ speed ≤ _
    rw [show speed = _ from speedEq]
    exact ⟨result.1, result.2.1,
      result.2.2.trans (mul_le_mul_of_nonneg_right (laterOrder child childAfter) result.1.le)⟩
  · let zero : Fin length := ⟨0, lengthPositive⟩
    have initial : zero.castSucc = 0 := Fin.ext rfl
    have matchNode : chain 0 = F.freeNode next := Fin.ext (first.trans adjacent.symm)
    have dep := (links zero).1
    rw [initial, matchNode] at dep
    exact (dep (mem_range_self next)).elim

#print axioms FreePath.adjacentFreeGap_rateBounds

end Hilbert16.CleanRoom
