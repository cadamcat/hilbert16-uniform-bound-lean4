import Hilbert16.CleanRoom.Calculus.UniformOrdinaryJets
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Tools.JointLawSampleLocalRawDomains
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Calculus.RateFamily
/-! # Positive normalizations on the retained real anchors -/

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

end Hilbert16.CleanRoom
