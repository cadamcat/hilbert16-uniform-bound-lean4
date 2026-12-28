import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ModifiedTargets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
/-! # Uniform ordinary jets at retained free anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Convergence along successively reselected actual targets is enough
for the full ordinary room. A failing sequence is itself one of the
admissible selections before any further subsequence is taken.
Source: `04-calculus.tex:561–586,675–687`. -/
theorem eventually_uniform_of_reselected_targets {X E : Type} [SeminormedAddCommGroup E]
    (room : ℕ → Set X) (error : ℕ → X → E)
    (every : ∀ (seq : ℕ → ℕ), StrictMono seq → ∀ select : ℕ → X, (∀ a, select a ∈ room (seq a)) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧ Tendsto (fun a => error (seq (sub a)) (select (sub a))) atTop (𝓝 0))
    {ε : ℝ} (positive : 0 < ε) : ∀ᶠ a in atTop, ∀ x ∈ room a, ‖error a x‖ < ε := by
  by_contra fail
  have bad : ∃ᶠ a in atTop, ∃ x ∈ room a, ε ≤ ‖error a x‖ :=
    (Filter.not_eventually.mp fail).mono fun a ha => by
      push Not at ha
      obtain ⟨x, hx, errorLarge⟩ := ha
      exact ⟨x, hx, errorLarge⟩
  obtain ⟨seq, strict, failAt⟩ := extraction_of_frequently_atTop bad
  choose pick admitted diverges using failAt
  obtain ⟨sub, _, tends⟩ := every seq strict pick admitted
  have small := tends.eventually (Metric.ball_mem_nhds (0 : E) positive)
  obtain ⟨a, ha⟩ := small.exists
  exact (not_lt_of_ge (diverges (sub a))) (by simpa only [Metric.mem_ball, dist_zero_right] using ha)

/-- One finite refinement gives a uniform ordinary jet error at every
late member of any actual target sequence, over the whole selected
ordinary room at that member's original free inputs.
Source: `04-calculus.tex:561–586,675–687`. -/
theorem ordinaryJets_uniform_at_fixed_free {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} (L : OrdinaryPacketLimit P) (order : ℕ) (request : PacketRequest m n k b)
    : ∃ working : PacketRequest m n k b, request.Refines working ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∀ {A : PacketCore Tag F n b} {R : PacketRequest m n k b}, A.freeDomain ⊆ P.core.freeDomain →
          ∀ T : PacketTargets A R, ∀ᶠ a in atTop, ∀ x : Space n,
            (fun j => (x j : ℂ)) ∈ working.ordinary.smaller →
            ‖P.ordinaryJet order (Fin.append x (packetFreeInput (T.point a))) -
              iteratedFDeriv ℝ order L.value x‖ < ε := by
  obtain ⟨working, refines, inside, converge⟩ := L.convergence order request
  refine ⟨working, refines, ?_⟩
  intro ε positive A R freeDomain T
  let admissible : ℕ → Set (Space n) := fun _ => {x | (fun j => (x j : ℂ)) ∈ working.ordinary.smaller}
  let error a x := P.ordinaryJet order (Fin.append x (packetFreeInput (T.point a))) -
    iteratedFDeriv ℝ order L.value x
  apply eventually_uniform_of_reselected_targets admissible error ?_ positive
  intro seq strict select selection
  let point := fun i => Fin.append (select i) (packetFreeInput (T.point (seq i)))
  have real i : point i ∈ P.core.realDomain := (P.core.real_domain_product _).2 ⟨by
    simpa only [point, Fin.append_left] using L.room_inside (inside _ (selection i)), by
      apply freeDomain
      simpa only [point, Fin.append_right, packetFreeInput] using
        ((A.real_domain_product _).1 (T.point_admissible (seq i))).2⟩
  have free i j : point i (Fin.natAdd n j) = (T.flag.reindex seq strict).scale i (F.freeNode j) := by
    change point i (Fin.natAdd n j) = T.flag.scale (seq i) (F.freeNode j)
    simpa only [point, Fin.append_right, packetFreeInput] using T.point_natAdd_eq_scale (seq i) j
  obtain ⟨σ, strictσ, targets, same⟩ := Hilbert16.AnalyticOperations.exists_targets_of_fixed_free P.core working
    (T.flag.reindex seq strict) (T.flag_saturated.reindex seq strict) point real free
    (fun i => by
      have chosen : (fun j => (select i j : ℂ)) ∈ working.ordinary.smaller := selection i
      simpa only [point, Fin.append_left] using chosen)
  refine ⟨σ, strictσ, (converge targets).congr ?_⟩
  intro a
  rw [same]
  have read : P.ordinaryInput (point (σ a)) = select (σ a) := by
    funext j
    exact Fin.append_left _ _ _
  rw [Function.comp_apply, read]

#print axioms eventually_uniform_of_reselected_targets
#print axioms ordinaryJets_uniform_at_fixed_free

end Hilbert16.CleanRoom
