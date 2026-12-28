import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
/-! # Ready columns stay ready

The logarithms and the gaps of a path of a controlled family grow along its forward ray. A column which passes one
common threshold therefore passes a second one at all later times.
Source: `02-flags.tex:338–364,409–419`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- After the cut the logarithms and the gaps of a member increase.
Source: `02-flags.tex:338–364,409–419`. -/
theorem referenceLog_grows (A : ControlledPacketTests F b R ι) (i : ι) {u t : ℝ}
    (cut : (A.test i).workingAnchor - R.backstep < u) (le : u ≤ t) :
    (∀ j, (A.test i).path.referenceLog j u ≤ (A.test i).path.referenceLog j t) ∧
      ∀ j l, j < l → (A.test i).path.referenceLog j u - (A.test i).path.referenceLog l u ≤
        (A.test i).path.referenceLog j t - (A.test i).path.referenceLog l t := by
  let P := (A.test i).path
  let G := (A.test i).geometry
  have started (j : Fin m) {s : ℝ} (hs : s ∈ interior (Ici u)) : (G.room true j).start < s := by
    rw [interior_Ici] at hs
    rw [G.common_start true j, (A.test i).geometry_backstep]
    exact cut.trans hs
  have smooth (j : Fin m) : Differentiable ℝ (P.referenceLog j) := (P.referenceLog_smooth j).differentiable (by simp)
  refine ⟨fun j => ?_, fun j l lt => ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Ici u) (smooth j).continuous.continuousOn (smooth j).differentiableOn
      (fun s hs => ?_) self_mem_Ici le le
    exact (G.rates_positive true j s (started j hs)).le
  · have mono : MonotoneOn (fun s => P.referenceLog j s - P.referenceLog l s) (Ici u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici u) ((smooth j).continuous.sub (smooth l).continuous).continuousOn
        ((smooth j).sub (smooth l)).differentiableOn fun s hs => ?_
      have h : deriv (fun s => P.referenceLog j s - P.referenceLog l s) s = P.rate j s - P.rate l s :=
        deriv_fun_sub (smooth j s) (smooth l s)
      rw [h]
      exact (sub_pos.mpr (G.real_rate_order true j j l s (started j hs) lt)).le
    exact mono self_mem_Ici le le

/-- A column which passes a common threshold passes a given one at all later times.
Source: `02-flags.tex:409–419`; `04-calculus.tex:46–77`. -/
theorem CommonFar.exists_readyRay (A : ControlledPacketTests F b R ι) {far : RateThreshold m} (common : CommonFar A far) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, (A.test i).workingAnchor - R.backstep < u →
      H.Ready (A.test i).path u → ∀ t, u ≤ t → far.Ready (A.test i).path t := by
  classical
  let K := A.commonBound
  have K0 : 0 < K := A.commonBound_positive
  let total : ℝ := (far.comparisons.map fun e => |e.2|).sum
  have each (e : RateExpression m × ℝ) (he : e ∈ far.comparisons) : |e.2| ≤ total :=
    List.single_le_sum (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _) _
      (List.mem_map.mpr ⟨e, he, rfl⟩)
  have total0 : 0 ≤ total := List.sum_nonneg fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  obtain ⟨H, commonH, floors⟩ := controlledFamily_lateFloors A ((1 + K) * total) one_pos
  refine ⟨H, commonH, fun i u cut ready t le e he => ?_⟩
  let P := (A.test i).path
  let G := (A.test i).geometry
  obtain ⟨_, nodes, gaps⟩ := floors i u ((A.test i).path_backstep.trans_lt cut) ready
  obtain ⟨logs, wide⟩ := referenceLog_grows A i cut le
  have started (j : Fin m) : (G.room true j).start < t := by
    rw [G.common_start true j, (A.test i).geometry_backstep]
    exact cut.trans_le le
  have constant : G.constant ≤ K := A.geometry_bound i
  have small : e.2 ≤ total := (le_abs_self _).trans (each e he)
  have lower : total ≤ (1 + K) * total := le_mul_of_one_le_left total0 (by linarith)
  -- a quantity above the floor pays the threshold after division by the constant
  have divide {x : ℝ} (hx : (1 + K) * total ≤ x) : e.2 ≤ x / G.constant := by
    rw [le_div_iff₀ G.constant_positive]
    have h₁ : e.2 * G.constant ≤ total * G.constant := mul_le_mul_of_nonneg_right small G.constant_positive.le
    have h₂ : total * G.constant ≤ total * K := mul_le_mul_of_nonneg_left constant total0
    nlinarith
  obtain ⟨value, bound⟩ := e
  rcases common _ he with ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, l, lt, h⟩ | ⟨j, l, lt, h⟩ <;> dsimp only at h small divide ⊢ <;> subst h
  · exact small.trans (lower.trans ((nodes j).1.trans (logs j)))
  · exact (divide ((nodes j).1.trans (logs j))).trans (G.real_rate_bounds true j j t (started j)).1
  · have h := small.trans (lower.trans ((gaps j l lt).trans (wide j l lt)))
    simpa only [RateExpression.eval, neg_one_mul, ← sub_eq_add_neg] using h
  · have h := (divide ((gaps j l lt).trans (wide j l lt))).trans (G.real_gap_bounds true j j l t (started j) lt).1
    simpa only [RateExpression.eval, neg_one_mul, ← sub_eq_add_neg] using h

#print axioms referenceLog_grows
#print axioms CommonFar.exists_readyRay

end Hilbert16.CleanRoom
