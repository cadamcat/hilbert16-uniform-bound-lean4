import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Recovering a leading coefficient from a positive quotient on the current room -/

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

open PacketFormula Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

variable {f g : Space (D.n+D.k) → ℝ}

theorem scheduled_germ_eq (F : ScheduledPreparedState.Reading D.slots D.anchors f)
    (G : ScheduledPreparedState.Reading D.slots D.anchors g)
    (L : OrdinaryPacketLimit (F.next.fields F.slot)) (M : OrdinaryPacketLimit (G.next.fields G.slot))
    (eq : ∀ᶠ x in D.sourceFilter, f x = g x) :
    realCoefficientGerm L.value L.analytic_at = realCoefficientGerm M.value M.analytic_at := by
  obtain ⟨r, hr, left⟩ :=
    OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) L F.restriction F.value_on_result
  obtain ⟨s, hs, right⟩ :=
    OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) M G.restriction G.value_on_result
  obtain ⟨δ, pos, on⟩ := ScheduledPreparedEndpoint.source_frozen (D := D) eq
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [ball_mem_nhds D.b hr, ball_mem_nhds D.b hs, ball_mem_nhds D.b pos]
    with t lt rt ht
  let z (a : ℕ) := Fin.append t (packetFreeInput (D.anchors.point a))
  have hL : Tendsto (f ∘ z) atTop (𝓝 (L.value t)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    exact (left ε hε).mono fun _ h => by rw [Real.dist_eq]; exact h t lt
  have hM : Tendsto (g ∘ z) atTop (𝓝 (M.value t)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    exact (right ε hε).mono fun _ h => by rw [Real.dist_eq]; exact h t rt
  exact congrArg Complex.ofReal (tendsto_nhds_unique (hL.congr' (on.mono fun _ h => h t ht)) hM)

/-- If a positive quotient has a nonzero limiting germ, the
prescribed shift equals the first paired exponent, also when the
value of the germ itself is zero at the limiting hit.
Source: `04-calculus.tex:197–205,223–264,561–605`, `05-elimination.tex:777–816`. -/
theorem scheduled_restore_leading (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (i : Fin (D.d+1)) (nonzero : ¬ (D.slots i).core.tree.array.IsZero)
    (η : FlagExponent D.m)
    (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (L : OrdinaryPacketLimit (read.next.fields read.slot))
    (germ : realCoefficientGerm L.value L.analytic_at ≠ 0)
    (identity : ∀ᶠ x in D.sourceFilter, f x = (D.slots i).value x / D.field.monomial η x) :
    (first_paired_exponent _ nonzero).choose = η ∧
      ∀ side, ((D.slots i).core.tree.array side).coeff η = realCoefficientGerm L.value L.analytic_at := by
  let ν := (first_paired_exponent _ nonzero).choose
  obtain ⟨next, first, shifted⟩ :=
    formation.shift_read D i ν η (first_paired_exponent _ nonzero).choose_spec
  let h := value D.slots (.mul (.base i) (.monomial (-exponentCoordinates D.m η)))
  have eq : ∀ᶠ x in D.sourceFilter, h x = f x := by
    filter_upwards [identity] with x hx
    rw [hx]
    simp only [h, value, PacketFormula.eval, ScheduledPreparedEndpoint.field,
      RealPacketField.monomial, div_eq_mul_inv, ← Real.exp_neg, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, neg_neg]
  have limit := (uncut.operand_limit read L).congr' (eq.mono fun _ hh => hh.symm)
  have positive := next.positive_of_bound (ScheduledPreparedEndpoint.bounded_of_tendsto (D := D) limit)
  obtain ⟨M⟩ := next.ordinary_limit positive
  have same := scheduled_germ_eq (D := D) next read M L eq
  have zero : ν - η = 0 := by
    apply le_antisymm
    · by_contra! h
      exact germ (same.symm.trans ((M.zero_coefficient true).symm.trans (first.2 true 0 h)))
    · by_contra! h
      obtain ⟨side, active⟩ := first.1
      exact active (positive side _ h)
  rw [zero] at shifted
  have selected := sub_eq_zero.mp zero
  refine ⟨selected, fun side => ?_⟩
  rw [← selected, ← shifted, M.zero_coefficient, same]

theorem scheduled_germ_of_jet {d : ℕ} {b : Space d} {g : Space d → ℝ} (an : AnalyticAt ℝ g b)
    {q : ℕ} {v : Space d} (ne : iteratedFDeriv ℝ q g b (fun _ => v) ≠ 0) :
    realCoefficientGerm g an ≠ 0 := by
  intro zero
  have eq := congrArg Subtype.val zero
  change ((fun x => (g x : ℂ)) : Germ (𝓝 b) ℂ) =
    ((fun _ : Space d => (0 : ℂ)) : Germ (𝓝 b) ℂ) at eq
  have flat : g =ᶠ[𝓝 b] (fun _ => (0 : ℝ)) :=
    (Germ.coe_eq.mp eq).mono fun _ h => Complex.ofReal_eq_zero.mp h
  apply ne
  rw [(flat.iteratedFDeriv ℝ q).eq_of_nhds]
  simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, ContinuousMultilinearMap.zero_apply]

#print axioms scheduled_germ_eq
#print axioms scheduled_restore_leading
#print axioms scheduled_germ_of_jet

end Hilbert16.CleanRoom.Route
