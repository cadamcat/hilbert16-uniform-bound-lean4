import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Forward targets of a controlled family

A controlled family for one finite request has its common bounds throughout each
member's full forward domain beginning at the prescribed backstep. A common far
threshold is a list of thresholds in the finitely many numerical rate and gap
inequalities of the request; the estimates hold on each full forward domain once
those inequalities and the stipulated ordinary range hold there.
Source: `04-calculus.tex:46–77`.

Every clause of the calculus contracts selects its targets through the definitions below:

* `RateGapExpression e`: `e` is one of the numerical rate and gap expressions: a band
  logarithm, a band speed, or the gap of two of them;
* `RateReady H P u`: the rate and gap inequalities of `H` hold at `u` on the path `P`
  (any other comparison listed in `H` is not a flag inequality and is not read);
* `PlanRateGap plan`: a plan's comparisons are rate and gap expressions, so every
  controlled family of its working request covers them;
* `CommonFar A far`: a common far threshold, in rate and gap inequalities only;
* `ForwardTarget A far i z`: `z` lies at or after the prescribed backstep of member `i`
  and the family's and the common rate and gap inequalities hold at `z.re`;
* `ResponseAtTargets O far`: at each numerically ready forward column the narrowed rooms
  have started and the response's bounds are ready.

The controlled families of the calculus contracts carry the common flag control of the
source's definition (`04-calculus.tex:50–54`): their flag comparisons have common constants
and common moduli (`Blueprint.FamilyCapControl` for contiguous free runs,
`02-flags.tex:305–322,470–493`).
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint

/-- The numerical rate and gap expressions: a band logarithm, a band speed, and the gap
of two logarithms or of two speeds. Source: `04-calculus.tex:59–72`. -/
def RateGapExpression {m : ℕ} (e : RateExpression m) : Prop :=
  (∃ j, e = .logarithm j) ∨ (∃ j, e = .speed j) ∨
    (∃ i j : Fin m, i < j ∧ e = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))) ∨
    (∃ i j : Fin m, i < j ∧ e = .add (.speed i) (.mul (.constant (-1)) (.speed j)))

/-- A rate or gap expression does not read the anchor clock. -/
theorem RateGapExpression.clockFree {m : ℕ} {e : RateExpression m} (h : RateGapExpression e) :
    e.ClockFree := by
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩ <;>
    simp [RateExpression.ClockFree]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Every rate and gap expression occurs among the family's own comparisons. -/
theorem RateGapExpression.mem_threshold (A : ControlledPacketTests F b R ι)
    {e : RateExpression m} (h : RateGapExpression e) :
    ∃ d ∈ A.threshold.comparisons, e = d.1 := by
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · obtain ⟨d, hd, same⟩ := A.logarithm_comparisons j
    exact ⟨d, hd, same.symm⟩
  · obtain ⟨d, hd, same⟩ := A.speed_comparisons j
    exact ⟨d, hd, same.symm⟩
  · obtain ⟨d, hd, same⟩ := A.gap_comparisons i j hij
    exact ⟨d, hd, same.symm⟩
  · obtain ⟨d, hd, same⟩ := A.speed_gap_comparisons i j hij
    exact ⟨d, hd, same.symm⟩

/-- The rate and gap inequalities of a threshold hold at `u` on the path `P`. Other
listed comparisons, such as a delay after the anchor, are not flag inequalities and are not
read. Source: `04-calculus.tex:52–55,66–72`. -/
def RateReady (H : RateThreshold m) (P : FreePath F) (u : ℝ) : Prop :=
  ∀ e ∈ H.comparisons, RateGapExpression e.1 → e.2 ≤ e.1.eval P u

/-- Readiness of a threshold includes readiness of its rate and gap inequalities. -/
theorem RateThreshold.Ready.rateReady {H : RateThreshold m} {P : FreePath F} {u : ℝ}
    (h : H.Ready P u) : RateReady H P u :=
  fun e he _ => h e he

/-- A plan whose comparisons are rate and gap expressions, the finitely many numerical
inequalities used in its request. Source: `04-calculus.tex:52–55,66–72`. -/
def PlanRateGap (plan : QuantitativePacketPlan R) : Prop :=
  ∀ e ∈ plan.comparisons, RateGapExpression e

/-- Every controlled family of the working request covers a rate and gap plan: no
admitted family is excluded by the plan. -/
theorem PlanRateGap.covers {plan : QuantitativePacketPlan R} (h : PlanRateGap plan)
    (A : ControlledPacketTests F b plan.working ι) : A.Covers plan.comparisons := by
  intro e he
  obtain ⟨d, hd, same⟩ := (h e he).mem_threshold A
  exact ⟨d, hd, same⟩

/-- A common far threshold: thresholds in the finitely many numerical rate and gap
inequalities. Source: `04-calculus.tex:59–72`. -/
def CommonFar (A : ControlledPacketTests F b R ι) (far : RateThreshold m) : Prop :=
  ∀ e ∈ far.comparisons, RateGapExpression e.1

/-- A point of the full forward domain of member `i`, at or after its prescribed
backstep, where the family's rate and gap inequalities and the common far inequalities
hold. The stipulated ordinary range holds on the member's rooms (`full_ordinary_range`).
Source: `04-calculus.tex:46–53,66–72`. -/
def ForwardTarget (A : ControlledPacketTests F b R ι) (far : RateThreshold m) (i : ι)
    (z : ℂ) : Prop :=
  (A.test i).workingAnchor - R.backstep ≤ z.re ∧
    RateReady A.threshold (A.test i).path z.re ∧ far.Ready (A.test i).path z.re

/-- The response threshold holds at every ready column, including the cut.
Strictly past the cut, the narrowed rooms have started. Angular membership uses the response's own
coupled regions, with their narrowed collars, entering edges and buffers.
Source: `03-separation.tex:91–109,114–147`; `04-calculus.tex:46–77,101–122,809–812`. -/
def ResponseAtTargets {C : PacketCore Tag F n b} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed)
    (far : RateThreshold m) : Prop :=
  ∀ i (z : ℂ), ForwardTarget A far i z →
    ((A.test i).workingAnchor - R.backstep < z.re →
       ∀ sign j, ((O.family.test i).geometry.room sign j).start < z.re) ∧
    O.bounds.threshold.Ready (O.family.test i).path z.re

/-- The losses of the evaluated source terms and normalization formulas are absorbed after
numerical rate and gap thresholds, in addition to their base threshold.
Source: `03-separation.tex:96–104,187–204`; `04-calculus.tex:59–72,115–122,961–969`. -/
def NumericalSourceLossesOn {C : PacketCore Tag F n b} {A : ControlledPacketTests F b R ι}
    (E : ∀ i, PacketEvaluation C (A.test i)) (bounds : DifferentiatedPacketBounds A E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℝ) (H : RateThreshold m),
    0 ≤ K ∧ CommonFar A H ∧ NumericalSourceLossBounds A E bounds.toUniformPacketBounds
      bounds.fixedSourceLossData ε K ⟨bounds.threshold.comparisons ++ H.comparisons⟩

/-- Absorb the sources of the selected response at its own evaluations.
Source: `04-calculus.tex:59–72,115–122`. -/
def ResponseSourceLosses {C : PacketCore Tag F n b} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed) : Prop :=
  NumericalSourceLossesOn O.evaluation O.bounds

namespace CommonFar

variable {A : ControlledPacketTests F b R ι}

/-- A common far threshold is clock-free. -/
theorem clockFree {far : RateThreshold m} (h : CommonFar A far) : far.ClockFree :=
  fun e he => (h e he).clockFree

/-- Each expression of a common far threshold is one of the family's own comparisons. -/
theorem expressions {far : RateThreshold m} (h : CommonFar A far) :
    ∀ e ∈ far.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1 :=
  fun e he => (h e he).mem_threshold A

/-- A common far threshold is eventually met along every member's ray. -/
theorem eventually_ready {far : RateThreshold m} (h : CommonFar A far) (i : ι) :
    ∀ᶠ u in atTop, far.Ready (A.test i).path u := by
  have each : ∀ e ∈ {e | e ∈ far.comparisons}, ∀ᶠ u in atTop, e.2 ≤ e.1.eval (A.test i).path u := by
    intro e he
    obtain ⟨d, hd, same⟩ := h.expressions e he
    rw [same]
    exact (A.comparisons_diverge i d hd).eventually_ge_atTop e.2
  exact (Filter.eventually_all_finite far.comparisons.finite_toSet).mpr each

/-- The empty threshold is common. -/
theorem nil : CommonFar A ⟨[]⟩ :=
  fun _ h => by simp at h

/-- Two common thresholds combine into one. -/
theorem append {far far' : RateThreshold m} (h : CommonFar A far) (h' : CommonFar A far') :
    CommonFar A ⟨far.comparisons ++ far'.comparisons⟩ := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · exact h' e he

end CommonFar

/-- Readiness of a concatenated threshold is readiness of both parts. -/
theorem RateThreshold.ready_append {P : FreePath F} {u : ℝ} (H H' : RateThreshold m) :
    RateThreshold.Ready ⟨H.comparisons ++ H'.comparisons⟩ P u ↔ H.Ready P u ∧ H'.Ready P u := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h, h'⟩ e he
    rcases List.mem_append.mp he with he | he
    · exact h e he
    · exact h' e he

namespace ForwardTarget

variable {A : ControlledPacketTests F b R ι} {far : RateThreshold m} {i : ι} {z : ℂ}

/-- A forward target lies at or after the prescribed backstep. -/
theorem after_backstep (h : ForwardTarget A far i z) :
    (A.test i).workingAnchor - R.backstep ≤ z.re := h.1

/-- A target of a larger common threshold is a target of each part. -/
theorem left {far' : RateThreshold m}
    (h : ForwardTarget A ⟨far.comparisons ++ far'.comparisons⟩ i z) : ForwardTarget A far i z :=
  ⟨h.1, h.2.1, ((RateThreshold.ready_append far far').mp h.2.2).1⟩

theorem right {far' : RateThreshold m}
    (h : ForwardTarget A ⟨far.comparisons ++ far'.comparisons⟩ i z) : ForwardTarget A far' i z :=
  ⟨h.1, h.2.1, ((RateThreshold.ready_append far far').mp h.2.2).2⟩

end ForwardTarget

#print axioms RateGapExpression
#print axioms RateGapExpression.clockFree
#print axioms RateGapExpression.mem_threshold
#print axioms RateReady
#print axioms PlanRateGap
#print axioms PlanRateGap.covers
#print axioms CommonFar
#print axioms ForwardTarget
#print axioms ResponseAtTargets
#print axioms CommonFar.expressions
#print axioms CommonFar.eventually_ready
#print axioms CommonFar.append
#print axioms ForwardTarget.left

end Hilbert16.CleanRoom
