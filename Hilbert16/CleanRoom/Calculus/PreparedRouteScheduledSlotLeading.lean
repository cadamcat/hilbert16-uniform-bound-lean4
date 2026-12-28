import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Numerical normalization at an arbitrary selected slot -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open PacketFormula Hilbert16.EliminationCharts Hilbert16.Retest

/-- A common signed leading coefficient, either a unit at the
limiting point or of finite positive Taylor order.
Source: `05-elimination.tex:687–724`. -/
structure ScheduledLeading (D : ScheduledPreparedEndpoint source) (i : Fin (D.d+1)) where
  exponent : FlagExponent D.m
  first : FirstPairedExponent (D.slots i).core exponent
  germ : Space D.n → ℝ
  analytic : AnalyticAt ℝ germ D.b
  coefficient : ∀ side, ((D.slots i).core.tree.array side).coeff exponent = realCoefficientGerm germ analytic

namespace ScheduledLeading

variable {i : Fin (D.d+1)} (G : ScheduledLeading D i)

def Order (p : ℕ) :=
  0 < p ∧ (∀ j < p, ∀ v, iteratedFDeriv ℝ j G.germ D.b (fun _ => v) = 0) ∧
    ∃ v, iteratedFDeriv ℝ p G.germ D.b (fun _ => v) ≠ 0

def factor (a : ℕ) := D.field.monomial G.exponent (D.anchors.point a)
def normalized (a : ℕ) := scheduledSamples D i a / G.factor a

theorem of_active (formation : ScheduledPreparedFormationOn source)
    (active : ¬ (D.slots i).core.tree.array.IsZero) : Nonempty (ScheduledLeading D i) := by
  obtain ⟨ν, first⟩ := first_paired_exponent _ active
  obtain ⟨read, pos, coeff⟩ := formation.leading_read D i ν first
  obtain ⟨L⟩ := read.ordinary_limit pos
  exact ⟨ν, first, L.value, L.analytic_at, fun s => (coeff s).symm.trans (L.zero_coefficient s)⟩

theorem nonnegative : 0 ≤ G.exponent := by
  obtain ⟨s, nz⟩ := G.first.1
  exact le_of_not_gt fun h => nz (D.chain.solverReady.2.1 i s _ h)

theorem alternatives : G.germ D.b ≠ 0 ∨ ∃ r, G.Order r := by
  by_cases zero : G.germ D.b = 0
  · obtain ⟨s, nz⟩ := G.first.1
    have ne : realCoefficientGerm G.germ G.analytic ≠ 0 := fun h => nz ((G.coefficient s).trans h)
    obtain ⟨q, v, _, low, top⟩ := first_direction G.analytic ne zero
    exact Or.inr ⟨q+1, Nat.succ_pos _, fun j h => low j (Nat.le_of_lt_succ h), v, top⟩
  · exact Or.inl zero

theorem limit (formation : ScheduledPreparedFormationOn source) (uncut : D.NoCut) :
    Tendsto (fun x => (D.slots i).value x / D.field.monomial G.exponent x) D.sourceFilter (𝓝 (G.germ D.b)) := by
  obtain ⟨read, pos, coeff⟩ := formation.leading_read D i G.exponent G.first
  obtain ⟨L⟩ := read.ordinary_limit pos
  have same := (L.zero_coefficient true).symm.trans ((coeff true).trans (G.coefficient true))
  have eq : L.value D.b = G.germ D.b :=
    Complex.ofReal_injective (Germ.coe_eq.mp (congrArg Subtype.val same)).self_of_nhds
  have lim := uncut.operand_limit read L
  rw [eq] at lim
  refine lim.congr fun x => ?_
  simp only [value, PacketFormula.eval, ScheduledPreparedEndpoint.field,
    RealPacketField.monomial, div_eq_mul_inv, ← Real.exp_neg, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, neg_neg]

theorem normalized_limit (formation : ScheduledPreparedFormationOn source) (uncut : D.NoCut) :
    Tendsto G.normalized atTop (𝓝 (G.germ D.b)) :=
  (G.limit formation uncut).comp (D.near_self.tendsto_source strictMono_id)

theorem product (a : ℕ) : scheduledSamples D i a = G.factor a * G.normalized a :=
  (mul_div_cancel₀ _ (show G.factor a ≠ 0 from (Real.exp_pos _).ne')).symm

theorem costs (formation : ScheduledPreparedFormationOn source) (uncut : D.NoCut)
    {p : ℕ} (order : G.Order p) :
    ∀ᶠ a in atTop, |scheduledSamples D i a| ≤ G.factor a ∧
      |scheduledSamples D i a| ≤ |G.normalized a| := by
  have atZero : G.germ D.b = 0 := by
    simpa only [iteratedFDeriv_zero_apply] using order.2.1 0 order.1 0
  have small := (G.normalized_limit formation uncut).abs
  rw [atZero, abs_zero] at small
  have le : ∀ᶠ a in atTop, |G.factor a| ≤ 1 := monomial_eventually_le D.field D.anchors G.nonnegative
  filter_upwards [le, small.eventually (ge_mem_nhds zero_lt_one)] with a h b
  rw [G.product a, abs_mul]
  exact ⟨(mul_le_of_le_one_right (abs_nonneg _) b).trans_eq (abs_of_pos (Real.exp_pos _)),
    mul_le_of_le_one_left (abs_nonneg _) h⟩

theorem visible (formation : ScheduledPreparedFormationOn source) (uncut : D.NoCut)
    {p : ℕ} (order : G.Order p) {δ : NumericalWidth} (sees : Visible δ (scheduledSamples D i)) :
    Visible δ G.factor ∧ Visible δ G.normalized := by
  obtain ⟨K, hK, bound⟩ := sees
  have both := bound.and (G.costs formation uncut order)
  exact ⟨⟨K, hK, both.mono fun _ h => (h.1.trans h.2.1).trans (le_abs_self _)⟩,
    ⟨K, hK, both.mono fun _ h => h.1.trans h.2.2⟩⟩

theorem negligible {δ : NumericalWidth} (sees : Visible δ G.factor)
    (small : FloorNegligible δ (scheduledSamples D i)) : FloorNegligible δ G.normalized := by
  obtain ⟨K, _, bound⟩ := sees
  intro N
  filter_upwards [bound, small (N+K)] with a h b
  have pos : 0 < G.factor a := Real.exp_pos _
  rw [Real.norm_eq_abs, normalized, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  rw [abs_of_pos pos] at h
  rw [Real.norm_eq_abs, pow_add] at b
  exact b.trans (mul_le_mul_of_nonneg_left h (pow_pos (δ.positive _) _).le)

end ScheduledLeading

#print axioms ScheduledLeading.of_active
#print axioms ScheduledLeading.nonnegative
#print axioms ScheduledLeading.alternatives
#print axioms ScheduledLeading.limit
#print axioms ScheduledLeading.normalized_limit
#print axioms ScheduledLeading.product
#print axioms ScheduledLeading.costs
#print axioms ScheduledLeading.visible
#print axioms ScheduledLeading.negligible

end Hilbert16.CleanRoom.Route
