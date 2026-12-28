import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceMargin
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The displayed side guard pays for the number of parent factors -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

private theorem slope_le_of_exp_bound {c p a : ℝ} (hc : 0 < c)
    (h : ∀ G : ℝ, 0 ≤ G → c * Real.exp (p * G) ≤ Real.exp (a * (G + 1))) :
    p ≤ a := by
  by_contra hn
  have hpa : 0 < p - a := sub_pos.mpr (lt_of_not_ge hn)
  let G := max 0 ((a - Real.log c + 1) / (p - a))
  have hG0 : 0 ≤ G := le_max_left _ _
  have hG : a - Real.log c + 1 ≤ (p - a) * G := by
    have hg : (a - Real.log c + 1) / (p - a) ≤ G := le_max_right _ _
    have hmul : a - Real.log c + 1 ≤ G * (p - a) := (div_le_iff₀ hpa).mp hg
    nlinarith
  have he := h G hG0
  conv_lhs at he => rw [← Real.exp_log hc]
  rw [← Real.exp_add, Real.exp_le_exp] at he
  nlinarith

/-- A nonzero term's factor count is bounded by the existing zero-word
exponential growth constant. The prefactor is absorbed by varying G. -/
theorem displayedTerm_factor_count_le {Tag : Type} {m n k : ℕ}
    (F : FlagSignature m k) {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (sign : Bool) (j : Fin m) (α : Space j.val) (τ : TaylorTerm m j.val)
    (hτ : τ ∈ displayedTerms C γ sign j α) (hc : τ.coeff ≠ 0) :
    (τ.factors.length : ℝ) ≤ displayedTermConst F C γ sign j α 0 := by
  refine slope_le_of_exp_bound (norm_pos_iff.mpr hc) ?_
  intro G hG
  have hterm (σ : TaylorTerm m j.val) :
      termGrowthBound F σ 0 G 0 = ‖σ.coeff‖ * Real.exp ((σ.factors.length : ℝ) * G) := by
    simp [termGrowthBound, termBoundShape, Real.exp_nat_mul]
  calc
    ‖τ.coeff‖ * Real.exp ((τ.factors.length : ℝ) * G) = termGrowthBound F τ 0 G 0 := (hterm τ).symm
    _ ≤ taylorGrowthBound F (displayedTerms C γ sign j α) 0 G 0 := by
      apply List.single_le_sum
      · intro x hx
        obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hx
        rw [hterm σ]
        positivity
      · exact List.mem_map.mpr ⟨τ, hτ, rfl⟩
    _ ≤ Real.exp (displayedTermConst F C γ sign j α 0 * (G + 1)) := by
      simpa using taylorGrowthBound_le_displayedTermConst F C γ sign j α 0 hG (le_refl 0)

/-- The parent of a transition is included in the finite source child request. -/
theorem displayedSourceChildRequest_parent_mem {Tag : Type} {m n k : ℕ}
    (F : FlagSignature m k) {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
      (displayedSourceChildRequest F C γ scaleCoeff R).labels := by
  apply Finset.mem_union.mpr
  apply Or.inr
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨t, ht,
    List.mem_cons_self⟩, rfl⟩

/-- The fixed side guard controls all parent factor products collectively.
The requested empty word suffices; no bound for an individual chosen growth
constant is assumed beyond its existing specification. -/
theorem displayedSideNeed_factor_count {Tag : Type} {m n k : ℕ}
    (F : FlagSignature m k) {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) (hc : τ.coeff ≠ 0) :
    4 * (|K| + 1) * ((τ.factors.length : ℝ) + 1) ≤
      displayedSideNeed F C γ scaleCoeff R K := by
  let L := displayedSourceChildRequest F C γ scaleCoeff R
  have hcount := displayedTerm_factor_count_le F C γ t.sign t.band t.prefixValues τ hτ hc
  have hconst := displayedTermConst_le_request F C γ
    (displayedSourceChildRequest_parent_mem F C γ scaleCoeff R t ht) hword
  have hcountL : (τ.factors.length : ℝ) ≤ displayedRequestConst F C γ L.labels L.derivatives :=
    hcount.trans hconst
  have hmargin := displayedSourceMargin_spec F C γ scaleCoeff R
  have hL := displayedRequestConst_nonneg F C γ L.labels L.derivatives
  have hR := displayedRequestConst_nonneg F C γ R.labels R.derivatives
  have hfringe : 4 * (|K| + 1) * ((τ.factors.length : ℝ) + 1) ≤
      displayedFringeSideNeed F C γ scaleCoeff R K := by
    unfold displayedFringeSideNeed
    rw [le_div_iff₀ hmargin.1]
    have hn : 0 ≤ (τ.factors.length : ℝ) := Nat.cast_nonneg _
    have hleft : 0 ≤ 4 * (|K| + 1) * ((τ.factors.length : ℝ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmargin.2.1 hleft
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add (displayedGrowthTransport_ge_labels F C γ scaleCoeff L K) (le_refl 1))
      (show (0 : ℝ) ≤ 4 by norm_num))
    nlinarith [abs_nonneg K, mul_nonneg (abs_nonneg K) (sub_nonneg.mpr hcountL)]
  unfold displayedSideNeed
  have htransport : 0 ≤ 4 * (displayedGrowthTransport F C γ scaleCoeff R K + 1) := by
    linarith [displayedGrowthTransport_ge_abs F C γ scaleCoeff R K, abs_nonneg K]
  linarith [le_abs_self (displayedFringeSideNeed F C γ scaleCoeff R K)]

end Hilbert16.ExponentialMonomial
