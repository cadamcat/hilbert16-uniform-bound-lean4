import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalPositive
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteLeadingFromFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawStack
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
import Hilbert16.CleanRoom.Tools.RetestFormalZeroUniqueness
import Hilbert16.CleanRoom.Tools.RetestSharedRealLeading
import Hilbert16.CleanRoom.Tools.RetestSharedRealTargets
import Hilbert16.EliminationCenterPackages.Pending.FlagMonomialDecay
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The strict prepared width from its actual scale monomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Q : PacketCore Tag F n b}

/-- The actual real value of the monomial identifies its first paired
exponent by constant ordinary targets.
Source: `03-separation.tex:228–253,1181–1218`; `05-elimination.tex:750–759`. -/
theorem first_exponent_of_real_monomial (D : PacketData Q) (ν : FlagExponent m)
    (value : ∀ x ∈ Q.realDomain, Q.realFunction x =
      (Real.exp (-(∑ j, exponentCoordinates m ν j * Q.realScaleFunction x j)) : ℂ)) :
    FirstPairedExponent Q ν := by
  have oneRead {R : PacketRequest m n k b} (T : PacketTargets Q R) (a : ℕ) :
      T.normalizedValue ν a = 1 := by
    rw [PacketTargets.normalizedValue_real, value _ (T.point_admissible a), Complex.ofReal_exp,
      ← Complex.exp_add]
    have same : (∑ j, (exponentCoordinates m ν j : ℂ) * (T.flag.scale a j : ℂ)) =
        (∑ j, (exponentCoordinates m ν j : ℂ) * (Q.realScaleFunction (T.point a) j : ℂ)) := by
      exact Finset.sum_congr rfl fun j _ => by rw [T.flag_scale_real]
    push_cast
    rw [same, add_neg_cancel, Complex.exp_zero]
  let R := (PacketRequest.nonempty m n k b).some
  have nonzero : ¬ Q.tree.array.IsZero := by
    intro zero
    obtain ⟨S, _, vanishes⟩ := realZeroSeparation D zero R
    obtain ⟨U, _, hb, targets⟩ := Hilbert16.CleanRoom.PacketData.constantOrdinaryTargets D S
    obtain ⟨T, _⟩ := targets b hb
    obtain ⟨a, ha⟩ := (vanishes T).exists
    have impossible := oneRead T a
    simp only [PacketTargets.normalizedValue, ha, mul_zero] at impossible
    exact zero_ne_one impossible
  obtain ⟨μ, first, below, paired, limits⟩ := realLeadingSeparation D nonzero
  obtain ⟨S, _, _, converges⟩ := limits R
  obtain ⟨U, hU, hb, targets⟩ := Hilbert16.CleanRoom.PacketData.constantOrdinaryTargets D S
  let G (t : Space n) := (Q.coefficient true (exponentCoordinates m μ)).value (fun j => (t j : ℂ))
  have read (t : Space n) (ht : t ∈ U) :
      ∃ T : PacketTargets Q S, Tendsto (T.normalizedValue μ) atTop (𝓝 (G t)) := by
    obtain ⟨T, ord⟩ := targets t ht
    exact ⟨T, PacketTargets.normalizedValue_limit_constant T μ t ord (converges T)⟩
  have decay (T : PacketTargets Q S) (a e : FlagExponent m) {u v : ℂ}
      (lt : a < e) (uLimit : Tendsto (T.normalizedValue a) atTop (𝓝 u))
      (vLimit : Tendsto (T.normalizedValue e) atTop (𝓝 v)) : u = 0 := by
    have zero := Hilbert16.EliminationCenterPackages.flag_monomial_tendsto_zero T.flag (e-a) (sub_pos.mpr lt)
    have cast : Tendsto (fun j => (Real.exp (-(∑ i, exponentCoordinates m (e-a) i * T.flag.scale j i)) : ℂ))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp zero
    have vanish := (cast.mul vLimit).congr
      (fun j => (Hilbert16.CleanRoom.PacketTargets.normalizedValue_ratio T a e j).symm)
    exact tendsto_nhds_unique uLimit (by simpa only [zero_mul] using vanish)
  have exactExponent : μ = ν := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · have germ : (Q.tree.array true).coeff μ = 0 := by
        apply Subtype.ext
        have identity : (G : Germ (𝓝 b) ℂ) = ((Q.tree.array true).coeff μ).val := by
          rw [(Q.coefficient true (exponentCoordinates m μ)).coefficient_germ, exponentOfCoordinates_coordinates]
        rw [← identity]
        apply Germ.coe_eq.mpr
        filter_upwards [hU.mem_nhds hb] with t ht
        obtain ⟨T, limit⟩ := read t ht
        exact decay T μ ν lt limit (tendsto_const_nhds.congr fun a => (oneRead T a).symm)
      obtain ⟨sign, hsign⟩ := first
      cases sign
      · exact hsign (paired.symm.trans germ)
      · exact hsign germ
    · obtain ⟨T, limit⟩ := read b hb
      exact one_ne_zero (decay T ν μ lt (tendsto_const_nhds.congr fun a => (oneRead T a).symm) limit)
  rw [← exactExponent]
  exact ⟨first, below⟩

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- Bare prepared formation of the strict width stores a positive
scalar, with no exponent at or below zero.
Source: `04-calculus.tex:197–205,223–241,315–354`; `05-elimination.tex:750–759`. -/
theorem PreparedFormationOn.strict_width_read (formation : PreparedFormationOn later source)
    (E : PreparedEndpoint later source) (ν : FlagExponent E.m) (strict : 0 < ν) :
    ∃ read : (PreparedState.initial (A := E.anchors) E.chain.ready.1).Reading
        (value E.slots (.monomial (exponentCoordinates E.m ν))),
      let W := read.next.fields read.slot
      W.Positive ∧ (∀ sign μ, (W.core.tree.array sign).coeff μ ≠ 0 → 0 < μ) ∧
        ∀ x ∈ W.core.realDomain, W.value x = (E.slots 0).monomial ν x := by
  let f : PacketFormula (E.d+1) E.n E.m E.k := .monomial (exponentCoordinates E.m ν)
  obtain ⟨read⟩ := formation (PreparedRawStack.start E.chain) f (by trivial)
  let W := read.next.fields read.slot
  have atScale (x : Space (E.n+E.k)) (hx : x ∈ W.core.realDomain) :
      (E.slots 0).scale x = W.core.realScaleFunction x := by
    exact (RealPacketField.scale_eq_real _ _ (read.restriction.real_subset hx)).trans
      (realScaleFunction_eq_at _ _ read.restriction.logarithm (congrFun read.restriction.lift x)
        (read.restriction.real_subset hx) hx).symm
  have actual (x : Space (E.n+E.k)) (hx : x ∈ W.core.realDomain) :
      W.core.realFunction x =
        (Real.exp (-(∑ j, exponentCoordinates E.m ν j * W.core.realScaleFunction x j)) : ℂ) := by
    rw [← W.core.realFunction_identity x hx, W.actual x hx, read.value_on_result hx]
    simp only [f, value, PacketFormula.eval, atScale x hx]
  have first := first_exponent_of_real_monomial W.data ν actual
  refine ⟨read, fun sign μ lt => first.2 sign μ (lt.trans strict), ?_, fun x hx => read.value_on_result hx⟩
  intro sign μ nonzero
  have le : ν ≤ μ := le_of_not_gt fun lt => nonzero (first.2 sign μ lt)
  exact strict.trans_le le

#print axioms first_exponent_of_real_monomial
#print axioms PreparedFormationOn.strict_width_read

end Hilbert16.CleanRoom.Route
