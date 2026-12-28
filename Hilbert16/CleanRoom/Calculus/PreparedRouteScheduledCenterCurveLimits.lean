import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFrontGerm
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetSet
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterLineJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFiberCurve
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFrontLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayHeldEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PhysicalRegularTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.PrefixSupport
/-! # The Taylor derivatives of the normalized scalar along the fitted line -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift

variable {R} {D : ScheduledPreparedEndpoint source} {extra order target : ℕ}
  {X : ScheduledTransverseInput R.position.before D (R.paired.slot V.widthSlot) extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D R.position X ν r s order target)



variable (j : Fin D.n) (a : Fin L.result.n)

set_option maxHeartbeats 1200000 in
theorem curve_limits (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    (one : extra = 1) (first : j.val = 0) (align : j.val = a.val) (high : 1 < p)
    (large : p < target) (requested : p-1 ≤ order)
    {c : ℝ} {z : ℕ → Space (L.result.n+L.result.k)} (tends : Tendsto z atTop L.result.sourceFilter)
    (data : ∀ b, LineData (R := R) L j a c (z b))
    {clock : ℕ → ℕ} (strict : StrictMono clock)
    (hit : ∀ b, R.paired.project (L.physical (z b)) = B.point (clock b))
    (top : ℝ) (nz : top ≠ 0) (γ : ℕ → ℝ) (v : ℝ)
    (limit : Tendsto (fun b => ambientJet (List.replicate p (Fin.castAdd k (Fin.last n))) (Y i).value
      (B.point (clock b))) atTop (𝓝 top)) :
    let ξ := Fin.castAdd k (Fin.last n)
    let σ := monomialValue L.result.field L.pair.width ∘ z
    let poly := VisibleCenter.polynomial p top top⁻¹ γ
    (∀ q < p, Tendsto (fun b => top⁻¹ ^ q * ambientJet (List.replicate q ξ) (Y i).value
      (B.point (clock b)) / σ b ^ (p-q)) atTop (𝓝 (((Polynomial.derivative^[q]) poly).eval v))) →
    ∀ q < p, Tendsto (fun b => iteratedDeriv q (fun t =>
        (Y i).value (upperLine (R := R) L a (z b) t) /
          monomialValue L.result.field L.pair.width (L.lineAt a (z b) t) ^ p) 0)
      atTop (𝓝 (((Polynomial.derivative^[q]) poly).eval v)) := by
  intro ξ σ poly direction
  let f := (Y i).value
  let g (b : ℕ) := upperLine (R := R) L a (z b)
  let W (b : ℕ) := D.field.monomial ν ∘ L.held j a (z b)
  let δ (q : ℕ) := top^q * ((Polynomial.derivative^[q]) poly).eval v
  have base (b : ℕ) : g b 0 = B.point (clock b) :=
    (upper_constant (R := R) L a).trans (hit b)
  have ws (b : ℕ) : W b 0 = σ b := by
    refine (data b).width.self_of_nhds.trans ?_
    rw [Function.comp_apply, lineAt_zero]
    rfl
  have pos (b : ℕ) : 0 < σ b := Real.exp_pos _
  have decay : Tendsto σ atTop (𝓝 0) := (L.pair.uncut.monomial_zero L.pair.positive).comp tends
  have an := D.affineWidth_analytic ν 0 0
  rw [ScheduledPreparedEndpoint.affineWidth_zero] at an
  have smooth (b : ℕ) : AnalyticAt ℝ (W b) 0 := by
    have hx := (data b).inside
    have on : L.held j a (z b) 0 ∈ D.field.core.realDomain := by
      rw [held_zero]
      exact L.complete.admissible _ hx
    exact (an _ on).comp (L.held_analytic j a _ hx)
  have old (b : ℕ) : AnalyticAt ℝ f (B.point (clock b)) :=
    (Y i).analytic _ ((H.rawReady.2.2.2 i).symm.subset (B.admissible _))
  have bounds := selected_positive_operator_jets (B := B) (H.rawReady.1.complex i)
    (H.rawReady.2.2.1 i) (fun _ _ => rfl) (H.solverReady.2.1 i) (B.point ∘ clock) clock strict
    (B.ordinary_converges.comp strict.tendsto_atTop) (fun _ => rfl) (Eventually.of_forall old)
  obtain ⟨A, _, pay⟩ := bounds [] (p-1)
  obtain ⟨D₀, _, payD⟩ := bounds (List.replicate (p-1) ξ) (p-1)
  let K := max 1 (max A D₀)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have raw (q : ℕ) (hq : q ≤ p-1) : Tendsto (fun b =>
      ambientJet (List.replicate q ξ) f (g b 0) / σ b ^ (p-q)) atTop (𝓝 (δ q)) := by
    refine ((direction q (by omega)).const_mul (top^q)).congr fun b => ?_
    rw [base, ← mul_div_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ nz, one_pow, one_mul]
  have front := L.front_limits j a formation positive R.member one first align (by omega)
    tends (fun b => (data b).inside) (fun b => (data b).equation)
  have result := normalized_regular_taylor f g W ξ σ p (p-1) target (by omega) (by omega) large pos decay
    (fun b => by rw [ws]; exact pos b) (fun b => (data b).smooth) smooth
    (fun b => by rw [base]; exact old b) top nz δ K hK raw
    (limit.congr fun b => by rw [base])
    (pay.mono fun b h q hq => by rw [base]; exact (h q hq).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (payD.mono fun b h q hq => by rw [base]; exact (h q hq).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (fun q hq le => (front q hq (le.trans requested)).1.congr fun b =>
      congrArg (· / σ b) ((data b).transverse.iteratedDeriv_eq q).symm)
    (Eventually.of_forall fun b q hq le => ((data b).sides q hq (le.trans requested)).trans
      (le_mul_of_one_le_left (pow_pos (pos b) _).le (le_max_left _ _)))
    (tendsto_const_nhds.congr fun b => by rw [ws, div_self (pos b).ne'])
    (fun q hq le => (front q hq (le.trans requested)).2)
  intro q hq
  have coefficient : δ q * (top⁻¹)^q = ((Polynomial.derivative^[q]) poly).eval v := by
    unfold δ
    rw [mul_comm (top^q), mul_assoc, ← mul_pow, mul_inv_cancel₀ nz, one_pow, mul_one]
  rw [← coefficient]
  refine (result q (by omega)).congr fun b => ?_
  have eq : (fun t => f (g b t) / W b t ^ p) =ᶠ[𝓝 0] fun t =>
      f (g b t) / monomialValue L.result.field L.pair.width (L.lineAt a (z b) t) ^ p :=
    (data b).width.mono fun t h => congrArg (fun r : ℝ => f (g b t) / r^p) h
  exact eq.iteratedDeriv_eq q

#print axioms curve_limits

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
