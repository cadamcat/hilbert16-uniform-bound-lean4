import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The real free run after a dependent node -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The contiguous caps and the terminal logarithm bound the initial
free logarithm after a dependent node. The same numerical threshold
pays its speed on the full forward domain, also after replacing the
real backgrounds on the same independent free path.
Source: `02-flags.tex:305–322,470–493`; `04-calculus.tex:46–57,795–812`. -/
theorem controlledFamily_preparedFreeRun_small (A : ControlledPacketTests F b R ι)
    {d e c : Fin m} (next : e.val = d.val + 1) (order : e < c) (child : LeadingChild F d c)
    (run : ∀ j, e ≤ j → j ≤ c → j ∈ range F.freeNode) {δ : ℝ} (positive : 0 < δ) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i t, (A.test i).workingAnchor - R.backstep < t → H.Ready (A.test i).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          let P := FreePath.withReferenceBackground (A.test i).path β smooth
          P.referenceLog e t ≤ δ * Real.exp (P.referenceLog c t) ∧
            P.rate e t ≤ δ * Real.exp (P.referenceLog c t) * P.rate c t := by
  have half : 0 < δ / 2 := half_pos positive
  obtain ⟨U, scaleBound⟩ := A.cap_control d e c next order child run (δ / 2) half
  obtain ⟨large, tail⟩ := eventually_atTop.mp
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually (Iio_mem_nhds half))
  let last : Fin m := ⟨m - 1, by have := c.isLt; omega⟩
  let clockFloor : RateExpression m × ℝ := (.logarithm last, Real.exp U)
  let logFloor : RateExpression m × ℝ := (.logarithm c, max large (Real.log (2 / δ)))
  let speedFloor : RateExpression m × ℝ := (.speed c, 0)
  let H : RateThreshold m := ⟨[clockFloor, logFloor, speedFloor]⟩
  refine ⟨H, ?_, ?_⟩
  · intro test mem
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact Or.inl ⟨last, rfl⟩
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr (Or.inl ⟨c, rfl⟩)
  intro i t late ready β smooth P
  let T := A.test i
  let f := T.path.referenceLog c t
  let speed := T.path.rate c t
  have started : T.path.start < t := (T.geometry.path_start.trans T.geometry_backstep.le).trans_lt late
  have lastEq : last = T.path.smallestNode := by
    apply Fin.ext
    have := T.path.smallest_last
    dsimp only [last]
    omega
  have numericalClock : Real.exp U ≤ T.path.referenceLog last t := ready clockFloor (by simp [H])
  rw [lastEq, T.path.smallest_log t started] at numericalClock
  have cap := scaleBound i t (Real.exp_le_exp.mp numericalClock) late.le
  change T.path.referenceLog e t - f ≤ δ / 2 * Real.exp f ∧
    T.path.rate e t - speed ≤ δ / 2 * Real.exp f * speed at cap
  have numericalLog : max large (Real.log (2 / δ)) ≤ f := ready logFloor (by simp [H])
  have speedNonnegative : 0 ≤ speed := ready speedFloor (by simp [H])
  have first : f ≤ δ / 2 * Real.exp f := by
    have small : f ^ 1 * Real.exp (-f) < δ / 2 := tail f ((le_max_left _ _).trans numericalLog)
    rw [pow_one, Real.exp_neg, ← div_eq_mul_inv] at small
    exact ((div_lt_iff₀ (Real.exp_pos f)).mp small).le
  have cost : 1 ≤ δ / 2 * Real.exp f := by
    have largeExp := Real.exp_le_exp.mpr ((le_max_right large (Real.log (2 / δ))).trans numericalLog)
    rw [Real.exp_log (div_pos (by norm_num) positive)] at largeExp
    calc
      _ = (δ / 2) * (2 / δ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left largeExp half.le
  have later : speed ≤ δ / 2 * Real.exp f * speed := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right cost speedNonnegative
  have freeE : P.referenceLog e = T.path.referenceLog e :=
    FreePath.withReferenceBackground_log_eq T.path β smooth (run e le_rfl order.le)
  have freeC : P.referenceLog c = T.path.referenceLog c :=
    FreePath.withReferenceBackground_log_eq T.path β smooth (run c order.le le_rfl)
  have speedE : P.rate e = T.path.rate e := congrArg deriv freeE
  have speedC : P.rate c = T.path.rate c := congrArg deriv freeC
  change P.referenceLog e t ≤ δ * Real.exp (P.referenceLog c t) ∧
    P.rate e t ≤ δ * Real.exp (P.referenceLog c t) * P.rate c t
  rw [freeE, freeC, speedE, speedC]
  change T.path.referenceLog e t ≤ δ * Real.exp f ∧
    T.path.rate e t ≤ δ * Real.exp f * speed
  exact ⟨by linarith only [cap.1, first], by linarith only [cap.2, later]⟩

#print axioms controlledFamily_preparedFreeRun_small

end Hilbert16.CleanRoom
