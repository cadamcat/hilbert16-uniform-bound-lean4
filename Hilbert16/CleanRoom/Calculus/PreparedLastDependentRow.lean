import Hilbert16.CleanRoom.Calculus.PreparedDependentGap
import Hilbert16.CleanRoom.Calculus.PreparedFreeRun
/-! # Common leading-term estimates at the last dependent node -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped ContDiff Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- At the first free row following a dependent node, the common cap
bound and the terminal logarithm pay the two lower-order free contributions.
Source: `02-flags.tex:470–493`; `04-calculus.tex:46–57`. -/
theorem controlledFamily_preparedFirstFree_small (A : ControlledPacketTests F b R ι)
    {d e c : Fin m} (next : e.val = d.val + 1) (order : e ≤ c) (child : LeadingChild F d c)
    (run : ∀ j, e ≤ j → j ≤ c → j ∈ range F.freeNode) {η : ℝ} (hη : 0 < η) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i t, (A.test i).workingAnchor - R.backstep < t → H.Ready (A.test i).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          let P := FreePath.withReferenceBackground (A.test i).path β smooth
          P.referenceLog e t ≤ η * P.scale c t ∧ P.rate e t ≤ η * P.scale c t * P.rate c t := by
  rcases order.lt_or_eq with strict | same
  · exact controlledFamily_preparedFreeRun_small A next strict child run hη
  subst e
  obtain ⟨L, small⟩ := eventually_atTop.mp
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually (Iio_mem_nhds hη))
  let floor : RateExpression m × ℝ := (.logarithm c, max L (Real.log (1 / η)))
  let H : RateThreshold m := ⟨[floor]⟩
  refine ⟨H, ?_, ?_⟩
  · intro test mem
    simp only [H, List.mem_singleton] at mem
    exact Or.inl ⟨c, congrArg Prod.fst mem⟩
  intro i t work ready β smooth P
  let T := A.test i
  have eqLog : P.referenceLog c = T.path.referenceLog c :=
    FreePath.withReferenceBackground_log_eq T.path β smooth (run c le_rfl le_rfl)
  have eqRate : P.rate c = T.path.rate c := congrArg deriv eqLog
  have hL : max L (Real.log (1 / η)) ≤ T.path.referenceLog c t := ready floor (by simp [H])
  have rate : 0 ≤ T.path.rate c t :=
    (T.geometry.rates_positive true c t (((T.geometry.common_start true c).trans T.geometry_backstep).trans_lt work)).le
  rw [FreePath.scale, eqLog, eqRate]
  constructor
  · have hsmall := small (T.path.referenceLog c t) ((le_max_left _ _).trans hL)
    rw [pow_one, Real.exp_neg, ← div_eq_mul_inv] at hsmall
    exact ((div_lt_iff₀ (Real.exp_pos _)).mp hsmall).le
  · have big := Real.exp_le_exp.mpr ((le_max_right L (Real.log (1 / η))).trans hL)
    rw [Real.exp_log (div_pos one_pos hη)] at big
    have cost : 1 ≤ η * Real.exp (T.path.referenceLog c t) := calc
      _ = η * (1 / η) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left big hη.le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right cost rate

end Hilbert16.CleanRoom
