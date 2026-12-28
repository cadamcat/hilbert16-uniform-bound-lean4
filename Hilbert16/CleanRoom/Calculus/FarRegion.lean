import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.ConstructionLimits
import Hilbert16.FlagPaths.LeadingDifference
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
/-! # The far region of a level

The far region is open, decreases with the level, and the selected scales of a saturated sequence enter every far
region. Source: `02-flags.tex:33–71,305–336,467–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k}

/-- The free coordinates of a path at a real column. -/
def pathFreePoint (P : FreePath F) (t : ℝ) : Space k := fun j => (Complex.exp (P.freeLog t j)).re

theorem isOpen_farFree (F : FlagSignature m k) (T : ℝ) : IsOpen (farFree F T) := by
  have positive : IsOpen {p : Space k | ∀ l, 0 < p l} := by
    simp only [ setOf_forall ]
    exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_apply l)
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have log (l : Fin k) : ContinuousAt (fun x : Space k => Real.log (x l)) p :=
    (continuous_apply l).continuousAt.log (hp.1 l).ne'
  have tower (l t : Fin k) (ℓ : ℕ) : ContinuousAt (fun x : Space k => towerX (x l) (x t) ℓ) p := by
    refine (log l).sub (ContinuousAt.pow ?_ 2)
    exact ((Real.continuous_exp.iterate (ℓ - 1)).comp ((continuous_apply t).pow 2)).continuousAt
  have h₁ := positive.mem_nhds hp.1
  have h₂ : ∀ᶠ x : Space k in 𝓝 p, ∀ l, T < Real.log (x l) :=
    eventually_all.mpr fun l => (log l).eventually (lt_mem_nhds (hp.2.1 l))
  have h₃ : ∀ᶠ x : Space k in 𝓝 p, ∀ l r, (F.freeNode r).val = (F.freeNode l).val + 1 →
      T < Real.log (x l) - Real.log (x r) := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun r => ?_
    by_cases h : (F.freeNode r).val = (F.freeNode l).val + 1
    · exact (((log l).sub (log r)).eventually (lt_mem_nhds (hp.2.2.1 l r h))).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have h₄ : ∀ᶠ x : Space k in 𝓝 p, ∀ (l t : Fin k) (h : (F.freeNode l).val + 1 < m),
      succNode (F.freeNode l) h ∉ range F.freeNode →
      descendant (F := F) (succNode (F.freeNode l) h) (chainLength (F := F) (succNode (F.freeNode l) h)) =
        F.freeNode t → 0 < towerX (x l) (x t) (chainLength (F := F) (succNode (F.freeNode l) h)) := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun t => ?_
    by_cases h : ∃ h : (F.freeNode l).val + 1 < m, succNode (F.freeNode l) h ∉ range F.freeNode ∧
      descendant (F := F) (succNode (F.freeNode l) h) (chainLength (F := F) (succNode (F.freeNode l) h)) =
        F.freeNode t
    · obtain ⟨h, dep, last⟩ := h
      exact ((tower l t _).eventually (lt_mem_nhds (hp.2.2.2.1 l t h dep last))).mono fun _ hx _ _ _ => hx
    · exact Eventually.of_forall fun _ h₀ dep last => absurd ⟨h₀, dep, last⟩ h
  have h₅ : ∀ᶠ x : Space k in 𝓝 p, ∀ (d : Fin m) (l c : Fin k), (F.freeNode l).val = d.val + 1 →
      LeadingChild F d (F.freeNode c) → F.freeNode l < F.freeNode c →
        T * (Real.log (x l) - Real.log (x c)) < x c := by
    refine eventually_all.mpr fun d => eventually_all.mpr fun l => eventually_all.mpr fun c => ?_
    by_cases h : (F.freeNode l).val = d.val + 1 ∧ LeadingChild F d (F.freeNode c) ∧ F.freeNode l < F.freeNode c
    · exact (((continuousAt_const.mul ((log l).sub (log c))).eventually_lt
        (continuous_apply c).continuousAt (hp.2.2.2.2 d l c h.1 h.2.1 h.2.2))).mono fun _ hx _ _ _ => hx
    · exact Eventually.of_forall fun _ a b' c' => absurd ⟨a, b', c'⟩ h
  filter_upwards [h₁, h₂, h₃, h₄, h₅] with x a₁ a₂ a₃ a₄ a₅
  exact ⟨a₁, a₂, a₃, a₄, a₅⟩

theorem farFree_mono (F : FlagSignature m k) {T T' : ℝ} (nonneg : 0 ≤ T) (le : T ≤ T') :
    farFree F T' ⊆ farFree F T := by
  intro p hp
  refine ⟨hp.1, fun l => le.trans_lt (hp.2.1 l), fun l r h => le.trans_lt (hp.2.2.1 l r h), hp.2.2.2.1,
    fun d l c next lead lt => ?_⟩
  rcases le_or_gt (Real.log (p l) - Real.log (p c)) 0 with neg | pos
  · exact (mul_nonpos_of_nonneg_of_nonpos nonneg neg).trans_lt (hp.1 c)
  · exact (mul_le_mul_of_nonneg_right le pos.le).trans_lt (hp.2.2.2.2 d l c next lead lt)

/-- A selected saturated sequence enters every far region. Source: `02-flags.tex:51–71,467–493`. -/
theorem saturated_farFree {S : FlagSequence F} (sat : Saturated S) (T : ℝ) :
    ∀ᶠ q in atTop, (fun l => S.scale q (F.freeNode l)) ∈ farFree F T := by
  have gap {i j : Fin m} (h : i < j) : Tendsto (fun q => Real.log (S.scale q i) - Real.log (S.scale q j))
      atTop atTop := tendsto_log_gap S h
  have h₂ : ∀ᶠ q in atTop, ∀ l, T < Real.log (S.scale q (F.freeNode l)) :=
    eventually_all.mpr fun l => (Real.tendsto_log_atTop.comp (S.diverges _)).eventually_gt_atTop T
  have h₃ : ∀ᶠ q in atTop, ∀ l r, (F.freeNode r).val = (F.freeNode l).val + 1 →
      T < Real.log (S.scale q (F.freeNode l)) - Real.log (S.scale q (F.freeNode r)) := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun r => ?_
    by_cases h : (F.freeNode r).val = (F.freeNode l).val + 1
    · exact ((gap (Fin.lt_def.mpr (by omega))).eventually_gt_atTop T).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have h₄ : ∀ᶠ q in atTop, ∀ (l t : Fin k) (h : (F.freeNode l).val + 1 < m),
      succNode (F.freeNode l) h ∉ range F.freeNode →
      descendant (F := F) (succNode (F.freeNode l) h) (chainLength (F := F) (succNode (F.freeNode l) h)) =
        F.freeNode t → 0 < towerX (S.scale q (F.freeNode l)) (S.scale q (F.freeNode t))
          (chainLength (F := F) (succNode (F.freeNode l) h)) := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun t => ?_
    by_cases h : ∃ h : (F.freeNode l).val + 1 < m, succNode (F.freeNode l) h ∉ range F.freeNode ∧
      descendant (F := F) (succNode (F.freeNode l) h) (chainLength (F := F) (succNode (F.freeNode l) h)) =
        F.freeNode t
    · obtain ⟨h, dep, last⟩ := h
      filter_upwards [eventually_towerX_pos sat (mem_range_self l) h dep] with q hq _ _ _
      rwa [last] at hq
    · exact Eventually.of_forall fun _ h₀ dep last => absurd ⟨h₀, dep, last⟩ h
  have h₅ : ∀ᶠ q in atTop, ∀ (d : Fin m) (l c : Fin k), (F.freeNode l).val = d.val + 1 →
      LeadingChild F d (F.freeNode c) → F.freeNode l < F.freeNode c →
        T * (Real.log (S.scale q (F.freeNode l)) - Real.log (S.scale q (F.freeNode c))) <
          S.scale q (F.freeNode c) := by
    refine eventually_all.mpr fun d => eventually_all.mpr fun l => eventually_all.mpr fun c => ?_
    by_cases h : (F.freeNode l).val = d.val + 1 ∧ LeadingChild F d (F.freeNode c) ∧ F.freeNode l < F.freeNode c
    · obtain ⟨next, lead, lt⟩ := h
      have after : Tendsto (fun q => Real.log (S.scale q (F.freeNode c)) / S.scale q (F.freeNode c)) atTop (𝓝 0) := by
        have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp (S.diverges (F.freeNode c))
        exact h
      have ratio : Tendsto (fun q => (Real.log (S.scale q (F.freeNode l)) - Real.log (S.scale q (F.freeNode c))) /
          S.scale q (F.freeNode c)) atTop (𝓝 0) := by
        have small := (sat.2 d (F.freeNode l) lead.1 (mem_range_self l)
          (sameHeight_of_between S (Fin.le_def.mpr (by omega)) lt.le (sameHeight_leading S lead)).1).2
        obtain ⟨K, positive, bound⟩ := eventually_log_le_leading S lead
        have upper : Tendsto (fun q => K * (Real.log (S.scale q (F.freeNode l)) / Real.log (S.scale q d))) atTop (𝓝 0) := by
          simpa using small.const_mul K
        refine squeeze_zero' ?_ ?_ upper
        · filter_upwards [(gap lt).eventually_ge_atTop 0] with q hq
          exact div_nonneg hq (S.positive q _).le
        · filter_upwards [bound, (Real.tendsto_log_atTop.comp (S.diverges d)).eventually_gt_atTop 0,
            (Real.tendsto_log_atTop.comp (S.diverges (F.freeNode l))).eventually_ge_atTop 0,
            (Real.tendsto_log_atTop.comp (S.diverges (F.freeNode c))).eventually_ge_atTop 0] with q h₁ h₂ h₃ h₄
          simp only [Function.comp_apply] at h₂ h₃ h₄
          have scale := S.positive q (F.freeNode c)
          calc (Real.log (S.scale q (F.freeNode l)) - Real.log (S.scale q (F.freeNode c))) / S.scale q (F.freeNode c)
              ≤ Real.log (S.scale q (F.freeNode l)) / S.scale q (F.freeNode c) :=
                div_le_div_of_nonneg_right (by linarith) scale.le
            _ ≤ K * (Real.log (S.scale q (F.freeNode l)) / Real.log (S.scale q d)) := by
              rw [div_le_iff₀ scale, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ h₂]
              calc Real.log (S.scale q (F.freeNode l)) * Real.log (S.scale q d)
                  ≤ Real.log (S.scale q (F.freeNode l)) * (K * S.scale q (F.freeNode c)) :=
                    mul_le_mul_of_nonneg_left h₁ h₃
                _ = _ := by ring
      have scaled := ratio.const_mul T
      rw [mul_zero] at scaled
      filter_upwards [scaled.eventually (gt_mem_nhds one_pos)] with q hq _ _ _
      rw [mul_div_assoc', div_lt_one (S.positive q _)] at hq
      exact hq
    · exact Eventually.of_forall fun _ a b' c' => absurd ⟨a, b', c'⟩ h
  filter_upwards [h₂, h₃, h₄, h₅] with q a₂ a₃ a₄ a₅
  exact ⟨fun l => S.positive q _, a₂, a₃, a₄, a₅⟩

#print axioms isOpen_farFree
#print axioms farFree_mono
#print axioms saturated_farFree

end Hilbert16.CleanRoom
