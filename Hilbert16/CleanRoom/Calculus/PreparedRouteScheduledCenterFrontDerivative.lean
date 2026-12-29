import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFrontInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBoxes
/-! # Differentiating the ordinary thickness factor at the physical sample -/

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


namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
    {q N t order : ℕ} {ξ : Fin (E.n+E.k)} {S : Rows V q} {X : ScheduledParameterRows E q ξ}
    (J : U.Realized (R.parameterSquare S X) N order t)

private theorem derivative_product {m : ℕ} {f g W : Space m → ℝ} {x v : Space m}
    (L : Space m →L[ℝ] ℝ) (zero : L v = 0)
    (diff : DifferentiableAt ℝ W x) (cap : ‖fderiv ℝ W x‖ ≤ 1)
    (aux : f =ᶠ[𝓝 x] L) (prod : g =ᶠ[𝓝 x] (⇑L * W))
    {w z : ℝ} (pos : 0 < w) (read : |L x| * w = z) :
    fderiv ℝ f x v = 0 ∧ ‖fderiv ℝ g x v‖ * w ≤ z * ‖v‖ := by
  rw [aux.fderiv_eq, L.hasFDerivAt.fderiv, prod.fderiv_eq, (L.hasFDerivAt.mul diff.hasFDerivAt).fderiv]
  refine ⟨zero, ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, zero,
    mul_zero, add_zero, norm_mul, Real.norm_eq_abs]
  rw [mul_right_comm, read]
  have cost : ‖fderiv ℝ W x v‖ ≤ ‖v‖ :=
    ((fderiv ℝ W x).le_of_opNorm_le cap v).trans_eq (one_mul _)
  rw [Real.norm_eq_abs] at cost
  exact mul_le_mul_of_nonneg_left cost ((mul_nonneg (abs_nonneg _) pos.le).trans_eq read)

set_option maxHeartbeats 1500000 in
theorem front_derivatives (formation : ScheduledPreparedFormationOn source) (front : U.Front) :
    ∀ᶠ a in atTop,
      let x := J.correction.result.anchors.point a
      let v := J.initialDirection a
      fderiv ℝ (U.auxiliary ∘ J.replay.complete.map) x v = 0 ∧
      ‖fderiv ℝ (U.exposed ∘ J.replay.complete.map) x v‖ * J.value a ≤
        |V.line.transverse (R.clock (J.selected a))| * ‖v‖ := by
  obtain ⟨j, zero, eq⟩ := J.front_germs front
  let L : Space (J.correction.result.n+J.correction.result.k) →L[ℝ] ℝ := .proj j
  let W := J.correction.result.field.monomial J.exponent
  have an := J.correction.result.affineWidth_analytic J.exponent 0 0
  rw [ScheduledPreparedEndpoint.affineWidth_zero] at an
  have small := (J.uncut.monomial_decay formation J.exponent_pos).2.norm
  rw [norm_zero] at small
  have hits := J.correction.result.near_self.tendsto_source strictMono_id
  have move := J.replay.physical_source.tendsto_source (U.argument.strict.comp J.replay.strict)
  filter_upwards [hits.eventually eq, hits.eventually (small.eventually (ge_mem_nhds one_pos)),
    J.tends_replay.eventually (move.eventually R.readings),
    J.tends_replay.eventually ((J.replay.sends.tendsto_source J.replay.strict).eventually U.argument.reads)]
    with a germ cap old same
  let x := J.correction.result.anchors.point a
  let v := J.initialDirection a
  have inside := J.replay.complete.admissible x (J.correction.result.anchors.admissible a)
  have read : |L x| * J.value a = |V.line.transverse (R.clock (J.selected a))| := by
    have actual : 0 < J.value a := Real.exp_pos _
    have value : L x * J.value a = scheduledSamples V.ambient.endpoint V.widthSlot (R.clock (J.selected a)) := by
      refine germ.2.eq_of_nhds.symm.trans ((U.argument.coordinate _ inside).symm.trans ?_)
      refine (same.self_of_nhds.1 _).trans ((old.self_of_nhds.value V.widthSlot).trans ?_)
      exact congrArg (V.ambient.endpoint.slots V.widthSlot).value (J.points a).1
    rw [← abs_of_pos actual, ← abs_mul, value]
    exact (V.ambient_width _).symm
  have zeroL : L v = 0 := zero a
  have diff : DifferentiableAt ℝ W x := (an _ (J.correction.result.anchors.admissible a)).differentiableAt
  have aux : U.auxiliary ∘ J.replay.complete.map =ᶠ[𝓝 x] L := germ.1
  have prod : U.exposed ∘ J.replay.complete.map =ᶠ[𝓝 x] (fun y => L y * W y) := germ.2
  exact derivative_product L zeroL diff cap aux prod (Real.exp_pos _) read

end Independent.Realized


end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
