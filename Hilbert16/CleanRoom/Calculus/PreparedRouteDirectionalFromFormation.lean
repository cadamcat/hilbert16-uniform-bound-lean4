import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteBoundedJetReader
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawStack
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prepared directional store reads its calculated coefficient -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

/-- The uniform limits of two readings of the same scalar agree as
ordinary germs on the original regime. Their calculated cuts can differ.
Source: `04-calculus.tex:197–205,561–586,607–615`. -/
theorem ordinary_limits_of_common_value {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketRegimeWitness C)
    {Q R : RealPacketField Tag F n b} {f : Space (n+k) → ℝ}
    (Qcut : PacketRestriction C Q.core) (Rcut : PacketRestriction C R.core)
    (Qread : EqOn Q.value f Q.core.realDomain) (Rread : EqOn R.value f R.core.realDomain)
    (L : OrdinaryPacketLimit Q) (M : OrdinaryPacketLimit R) : L.value =ᶠ[𝓝 b] M.value := by
  obtain ⟨r, hr, first⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := A) L Qcut Qread
  obtain ⟨s, hs, second⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := A) M Rcut Rread
  filter_upwards [ball_mem_nhds b (lt_min hr hs)] with t near
  have t₁ : t ∈ ball b r := ball_subset_ball (min_le_left r s) near
  have t₂ : t ∈ ball b s := ball_subset_ball (min_le_right r s) near
  let x (a : ℕ) := f (Fin.append t (packetFreeInput (A.point a)))
  have firstLimit : Tendsto x atTop (𝓝 (L.value t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (first ε hε).mono fun a h => by rw [Real.dist_eq]; exact h t t₁
  have secondLimit : Tendsto x atTop (𝓝 (M.value t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (second ε hε).mono fun a h => by rw [Real.dist_eq]; exact h t t₂
  exact tendsto_nhds_unique firstLimit secondLimit

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- The actual directional store returned by formation has the
calculated derivative's signed zero coefficients. Positivity and the
common ordinary limits identify these coefficients on the selected
prepared product.
Source: `04-calculus.tex:197–205,223–241,356–402,561–586`; `05-elimination.tex:710–724`. -/
theorem PreparedFormationOn.directional_read (formation : PreparedFormationOn later source)
    (E : PreparedEndpoint later source) (f : PacketFormula (E.d+1) E.n E.m E.k)
    (valid : Stage.wellFormed E.slots E.anchors f)
    (read : (PreparedState.initial (A := E.anchors) E.chain.ready.1).Reading (value E.slots f))
    (positive : (read.next.fields read.slot).Positive)
    {g : Space E.n → ℝ} (an : AnalyticAt ℝ g E.b)
    (coeff : ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (z : Fin E.n) (p : ℕ) :
    ∃ out : (PreparedState.initial (A := E.anchors) E.chain.ready.1).Reading
        (value E.slots ((PacketFormula.deriv z)^[p] f)),
      (out.next.fields out.slot).Positive ∧
      ∀ sign, ((out.next.fields out.slot).core.tree.array sign).coeff 0 =
        realCoefficientGerm (ambientJet (List.replicate p z) g)
          (analyticAt_ambientJet an (List.replicate p z)) := by
  obtain ⟨R, Rlaw, Rpos, Rcut, Rvalue, Rcoeff⟩ := selected_directional_jet_coefficient
    (read.next.ready.1.complex read.slot) read.restriction read.value_on_result positive an coeff z p
  have eval : value E.slots ((PacketFormula.deriv z)^[p] f) =
      ambientJet (List.replicate p (Fin.castAdd E.k z)) (value E.slots f) :=
    eval_iterate_deriv f z (fun i => (E.slots i).value) (E.slots 0).scale p
  rw [← eval] at Rvalue
  obtain ⟨out⟩ := formation (PreparedRawStack.start E.chain) _
    (derivative_formula_power_wellFormed f z p valid)
  have bound := boundedNear_of_restriction (A := E.anchors) Rcut Rvalue Rlaw Rpos
  have outPositive := out.positive_of_bound bound
  obtain ⟨L⟩ := out.ordinary_limit outPositive
  obtain ⟨M⟩ := limit_of_positive R Rlaw Rpos
  have equal := ordinary_limits_of_common_value E.anchors out.restriction Rcut out.value_on_result Rvalue L M
  have germ : realCoefficientGerm L.value L.analytic_at = realCoefficientGerm M.value M.analytic_at := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact equal.mono fun _ eq => congrArg (fun t : ℝ => (t : ℂ)) eq
  exact ⟨out, outPositive, fun sign =>
    (L.zero_coefficient sign).trans (germ.trans ((M.zero_coefficient sign).symm.trans (Rcoeff sign)))⟩

#print axioms ordinary_limits_of_common_value
#print axioms PreparedFormationOn.directional_read

end Hilbert16.CleanRoom.Route
