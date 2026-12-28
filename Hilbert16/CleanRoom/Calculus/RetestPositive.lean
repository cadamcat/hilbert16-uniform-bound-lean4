import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ModifiedTargets
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformOrdinaryJets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreComputed
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Positive normalizations on the retained real anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {A : PacketRegimeWitness C} {P : RealPacketField T F n b}

/-- Every fixed ordinary target in a common ball has a uniformly small error on the
given real anchors. If errors persist, those actual targets themselves admit a cofinal
subsequence for the ordinary limit test. Source: `04-calculus.tex:561–586`. -/
theorem OrdinaryPacketLimit.uniform_on_anchors (L : OrdinaryPacketLimit P)
    (B : PacketRegimeWitness P.core) :
    ∃ r : ℝ, 0 < r ∧ ball b r ⊆ P.core.ordinaryDomain ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ t ∈ ball b r,
        |P.value (Fin.append t (packetFreeInput (B.point a))) - L.value t| < ε := by
  obtain ⟨working, _, accepted, converges⟩ :=
    L.convergence 0 (PacketRequest.nonempty m n k b).some
  have continuous : Continuous (fun t : Space n => fun j => (t j : ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have near := (continuous.tendsto b).eventually
    (working.ordinary.smaller_open.mem_nhds working.ordinary.contains_germ)
  obtain ⟨r, hr, ordinary⟩ := Metric.mem_nhds_iff.mp near
  have inDomain : ball b r ⊆ P.core.ordinaryDomain :=
    fun t ht => L.room_inside (accepted t (ordinary ht))
  refine ⟨r, hr, inDomain, fun ε positive => ?_⟩
  simp only [← Real.norm_eq_abs]
  apply eventually_uniform_of_reselected_targets (fun _ => ball b r)
    (fun a t => P.value (Fin.append t (packetFreeInput (B.point a))) - L.value t) ?_ positive
  intro seq strict select selection
  let point := fun i => Fin.append (select i) (packetFreeInput (B.point (seq i)))
  have real (i : ℕ) : point i ∈ P.core.realDomain := by
    apply (P.core.real_domain_product _).2
    simpa only [point, Fin.append_left, Fin.append_right, packetFreeInput] using
      And.intro (inDomain (selection i))
        ((P.core.real_domain_product _).1 (B.admissible (seq i))).2
  have free (i : ℕ) (j : Fin k) :
      point i (Fin.natAdd n j) = (B.flag.reindex seq strict).scale i (F.freeNode j) := by
    change point i (Fin.natAdd n j) = B.flag.scale (seq i) (F.freeNode j)
    simp only [point, Fin.append_right, packetFreeInput]
    rw [B.flag_scale, ← P.core.realScale_identity _ (B.admissible (seq i))]
    exact (Target.independent P.core _ (B.admissible (seq i)) j).symm
  obtain ⟨sub, grow, targets, reads⟩ :=
    Hilbert16.AnalyticOperations.exists_targets_of_fixed_free P.core working
      (B.flag.reindex seq strict) (B.flag_saturated.reindex seq strict) point real free
      (fun i => by
        have ht : (fun j => (select i j : ℂ)) ∈ working.ordinary.smaller := ordinary (selection i)
        simpa only [point, Fin.append_left] using ht)
  refine ⟨sub, grow, ?_⟩
  apply squeeze_zero_norm' ?_ (by simpa only [norm_zero] using (converges targets).norm)
  apply Eventually.of_forall
  intro a
  let t := select (sub a)
  let e := P.value (point (sub a)) - L.value t
  have ordinary : P.ordinaryInput (point (sub a)) = t :=
    funext fun _ => Fin.append_left _ _ _
  have input : Fin.append t (P.freeInput (point (sub a))) = point (sub a) :=
    ordinary ▸ (Fin.append_castAdd_natAdd : Fin.append (P.ordinaryInput (point (sub a)))
      (P.freeInput (point (sub a))) = point (sub a))
  have asConstant : P.ordinaryJet 0 (targets.point a) -
      iteratedFDeriv ℝ 0 L.value (P.ordinaryInput (targets.point a)) =
      iteratedFDeriv ℝ 0 (fun _ : Space n => e) t := by
    rw [reads]
    ext word
    simp only [RealPacketField.ordinaryJet, ContinuousMultilinearMap.sub_apply,
      iteratedFDeriv_zero_apply, Function.comp_apply, input, ordinary, e]
  rw [asConstant, norm_iteratedFDeriv_zero]

/-- The actual formula has the result's uniform ordinary limit on the original anchors
over the ball of the cofinal restriction. Source: `04-calculus.tex:561–586,607–615`. -/
theorem OrdinaryPacketLimit.uniform_of_restriction (L : OrdinaryPacketLimit P)
    {v : Space (n + k) → ℝ} (cut : PacketRestriction C P.core)
    (value : EqOn P.value v P.core.realDomain) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ t ∈ ball b r,
      |v (Fin.append t (packetFreeInput (A.point a))) - L.value t| < ε := by
  obtain ⟨N, B, points⟩ :=
    packetRestriction_regime_tail_exists cut A (PacketRequest.nonempty m n k b).some
  obtain ⟨r, hr, inside, uniform⟩ := OrdinaryPacketLimit.uniform_on_anchors L B
  refine ⟨r, hr, fun ε positive => eventually_atTop.mpr ?_⟩
  obtain ⟨q, late⟩ := eventually_atTop.mp (uniform ε positive)
  refine ⟨q + N, fun a ha t ht => ?_⟩
  let a' := a - N
  have index : a' + N = a := Nat.sub_add_cancel (by omega)
  have late' : q ≤ a' := by dsimp [a']; omega
  let x := Fin.append t (packetFreeInput (B.point a'))
  have real : x ∈ P.core.realDomain := by
    apply (P.core.real_domain_product _).2
    simpa only [x, Fin.append_left, Fin.append_right, packetFreeInput] using
      And.intro (inside ht) ((P.core.real_domain_product _).1 (B.admissible a')).2
  have old : x = Fin.append t (packetFreeInput (A.point a)) := by
    change Fin.append t (packetFreeInput (B.point a')) = _
    rw [points, index]
  rw [← old, ← value real]
  exact late a' late' t ht

theorem Result.uniform_on_anchors {d : ℕ} {X : Fin (d + 1) → PacketCore T F n b}
    {A : PacketRegimeWitness (X 0)} {v : Space (n + k) → ℝ} (result : Result X A v P)
    (L : OrdinaryPacketLimit P) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ t ∈ ball b r,
      |v (Fin.append t (packetFreeInput (A.point a))) - L.value t| < ε :=
  OrdinaryPacketLimit.uniform_of_restriction L result.1 result.2.2.1

/-- A positive calculated packet bounds its actual formula on a fixed ordinary ball.
Source: `04-calculus.tex:561–586,607–615,1121–1133`. -/
theorem boundedNear_of_restriction {v : Space (n + k) → ℝ}
    (cut : PacketRestriction C P.core) (value : EqOn P.value v P.core.realDomain)
    (law : ComplexDatumLaw P.core) (positive : P.Positive) : PacketFormula.BoundedNear A.point b v := by
  obtain ⟨L⟩ := limit_of_positive P law positive
  obtain ⟨r, hr, uniform⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := A) L cut value
  obtain ⟨s, hs, small⟩ := Metric.continuousAt_iff.mp L.analytic_at.continuousAt 1 one_pos
  refine ⟨min r s, |L.value b| + 2, lt_min hr hs, by positivity, ?_⟩
  filter_upwards [uniform 1 one_pos] with a late t ht
  have near := lt_min_iff.mp (mem_ball.mp ht)
  let y := v (Fin.append t (packetFreeInput (A.point a)))
  have limitError : |y - L.value t| < 1 := late t (mem_ball.mpr near.1)
  have bounded := small near.2
  rw [Real.dist_eq] at bounded
  change |y| ≤ _
  have sum : y = (y - L.value t) + ((L.value t - L.value b) + L.value b) := by
    ring
  have bound := abs_add_le (y - L.value t) ((L.value t - L.value b) + L.value b)
  rw [← sum] at bound
  linarith [abs_add_le (L.value t - L.value b) (L.value b)]

variable {Q : RealPacketField T F n b} {B : PacketRegimeWitness Q.core}
  {source : RootCertificate Q B} {E D : Endpoint source}
  {p : Retention E D} {sub : ℕ → ℕ}

theorem Result.boundedNear_of_positive {d : ℕ} {X : Fin (d + 1) → PacketCore T F n b}
    {A : PacketRegimeWitness (X 0)} {v : Space (n + k) → ℝ} (result : Result X A v P)
    (positive : P.Positive) : PacketFormula.BoundedNear A.point b v :=
  boundedNear_of_restriction result.1 result.2.2.1 result.complex positive

/-- Two positive fields reading the same real function have the same ordinary germ
along any common anchor sequence. Source: `04-calculus.tex:197–205,561–586`. -/
theorem OrdinaryPacketLimit.same_zero_of_value {Q : RealPacketField T F n b}
    {A : PacketRegimeWitness C}
    {v : Space (n + k) → ℝ} (L : OrdinaryPacketLimit P) (K : OrdinaryPacketLimit Q)
    (cutP : PacketRestriction C P.core) (cutQ : PacketRestriction C Q.core)
    (valueP : EqOn P.value v P.core.realDomain) (valueQ : EqOn Q.value v Q.core.realDomain)
    (sign : Bool) : (P.core.tree.array sign).coeff 0 = (Q.core.tree.array sign).coeff 0 := by
  obtain ⟨r, hr, hp⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := A) L cutP valueP
  obtain ⟨s, hs, hq⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := A) K cutQ valueQ
  have same : L.value =ᶠ[𝓝 b] K.value := by
    filter_upwards [ball_mem_nhds b hr, ball_mem_nhds b hs] with t ht hu
    let data (i : ℕ) := v (Fin.append t (packetFreeInput (A.point i)))
    have left : Tendsto data atTop (𝓝 (L.value t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε pos
      exact (hp ε pos).mono fun _ h => by simpa only [data, Real.dist_eq] using h _ ht
    have right : Tendsto data atTop (𝓝 (K.value t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε pos
      exact (hq ε pos).mono fun _ h => by simpa only [data, Real.dist_eq] using h _ hu
    exact tendsto_nhds_unique left right
  rw [L.zero_coefficient, K.zero_coefficient]
  apply Subtype.ext
  exact Germ.coe_eq.mpr (same.mono fun _ eq => congrArg Complex.ofReal eq)

/-- A positive old normalization remains positive when its retained formula is evaluated
on the new chart. An actual successful evaluation can be stored and has its ordinary limit.
Source: `04-calculus.tex:1125–1133`, `05-elimination.tex:254–269`. -/
theorem Retention.SameStage.retested_positive (same : p.SameStage sub)
    (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (old : (E.history.packet f).isSome) (pos : ((E.history.packet f).get old).Positive)
    (new : (D.history.packet (p.raise f)).isSome) :
    ((D.history.packet (p.raise f)).get new).Positive ∧
      Stage.canStore D.slots D.anchors (p.raise f) new ∧
      Nonempty (OrdinaryPacketLimit ((D.history.packet (p.raise f)).get new)) := by
  have oldResult := E.history.packet_result f (Option.some_get old).symm
  have newResult := D.history.packet_result (p.raise f) (Option.some_get new).symm
  have positive := newResult.2.2.2 (same.bound f (oldResult.boundedNear_of_positive pos))
  exact ⟨positive, D.history.canStore_of_computed (fun E => E.history.restrictions) _ new,
    limit_of_positive _ newResult.complex positive⟩

#print axioms OrdinaryPacketLimit.uniform_on_anchors
#print axioms Result.uniform_on_anchors
#print axioms Result.boundedNear_of_positive
#print axioms Retention.SameStage.retested_positive

end Hilbert16.CleanRoom
