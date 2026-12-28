import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ModifiedTargets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealPacketContraction
import Hilbert16.CleanRoom.Calculus.UniformOrdinaryJets
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
/-! # A common ordinary and free source room for the real graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- Cofinality for all genuine targets gives a fixed ordinary room
with an open cofinal free domain. Moving the ordinary target retains
each independent free coordinate of its original chosen sequence.
Source: `04-calculus.tex:561–586,675–687,825–855`. -/
theorem realGraphProductRoom (R : PacketRealImplicitRoom S)
    (request : PacketRequest m (n + q) k (Fin.append b u)) :
    ∃ (U : Set (Space n)) (W : Set (Space k)),
      IsOpen U ∧ b ∈ U ∧ IsOpen W ∧
      (∀ y : Space (n + k), packetOrdinaryInput y ∈ U → packetFreeInput y ∈ W →
        y ∈ R.problem.sourceDomain) ∧
      ∀ Q : PacketRequest m (n + q) k (Fin.append b u), ∃ Q', Q.Refines Q' ∧
        ∀ T : PacketTargets S.context Q', ∀ᶠ a in atTop,
          packetOrdinaryInput (eraseGraphState (T.point a)) ∈ U ∧
          packetFreeInput (eraseGraphState (T.point a)) ∈ W := by
  obtain ⟨O, _, cofinal⟩ := R.cofinal request
  let actualOrdinary : Space n → Space (n + q) := fun c => Fin.append c u
  let complexOrdinary : Space n → ComplexSpace (n + q) :=
    fun c j => (actualOrdinary c j : ℂ)
  have oldContinuous : Continuous actualOrdinary := by
    unfold actualOrdinary
    fun_prop
  have complexContinuous : Continuous complexOrdinary := by
    unfold complexOrdinary
    fun_prop
  let near := actualOrdinary ⁻¹' S.context.ordinaryDomain ∩ complexOrdinary ⁻¹' O.ordinary.smaller
  have nearOpen : IsOpen near := (S.context.ordinaryDomain_open.preimage oldContinuous).inter
    (O.ordinary.smaller_open.preimage complexContinuous)
  have nearBase : b ∈ near := ⟨S.context.ordinary_contains, O.ordinary.contains_germ⟩
  obtain ⟨r, hr, room⟩ := Metric.mem_nhds_iff.mp (nearOpen.mem_nhds nearBase)
  let U := ball b (r / 2)
  let K := closedBall b (r / 2)
  have small : K ⊆ near := (closedBall_subset_ball (by linarith)).trans room
  let W := {w : Space k | ∀ c ∈ K, Fin.append c w ∈ R.problem.sourceDomain}
  have openW : IsOpen W := isOpen_iff_mem_nhds.mpr fun w hw => by
    let join : Space k × Space n → Space (n + k) := fun a => Fin.append a.2 a.1
    have continuousJoin : Continuous join := by
      unfold join
      fun_prop
    have oldOpen : IsOpen (join ⁻¹' R.problem.sourceDomain) :=
      R.problem.source_open.preimage continuousJoin
    have fiber : {w} ×ˢ K ⊆ join ⁻¹' R.problem.sourceDomain := by
      rintro ⟨v, t⟩ ⟨same, ht⟩
      have eq : v = w := mem_singleton_iff.mp same
      subst v
      exact hw t ht
    obtain ⟨A, V, openA, _, wA, allV, subset⟩ := generalized_tube_lemma
      (isCompact_singleton : IsCompact {w}) (isCompact_closedBall b (r / 2)) oldOpen fiber
    exact mem_of_superset (openA.mem_nhds (wA (mem_singleton w)))
      fun v hv t ht => by
        change (v, t) ∈ join ⁻¹' R.problem.sourceDomain
        exact subset (show (v, t) ∈ A ×ˢ V from ⟨hv, allV ht⟩)
  have closeFree {Q : PacketRequest m (n + q) k (Fin.append b u)} (T : PacketTargets S.context Q) :
      ∀ᶠ a in atTop, packetFreeInput (T.point a) ∈ W := by
    by_contra fail
    have bad : ∃ᶠ a : ℕ in atTop, ∃ t ∈ K, Fin.append t (packetFreeInput (T.point a)) ∉
        R.problem.sourceDomain := by
      apply (not_eventually.mp fail).mono
      intro a ha
      change ¬ (∀ t ∈ K, Fin.append t (packetFreeInput (T.point a)) ∈ R.problem.sourceDomain) at ha
      push Not at ha
      exact ha
    obtain ⟨σ, strict, failAt⟩ := extraction_of_frequently_atTop bad
    choose t inside outside using failAt
    let w a := packetFreeInput (T.point (σ a))
    let point a := Fin.append (Fin.append (t a) u) (w a)
    have pointRoom a : point a ∈ S.context.realDomain := by
      apply (S.context.real_domain_product _).2
      have ordinary : Fin.append (t a) u ∈ S.context.ordinaryDomain := (small (inside a)).1
      have free : w a ∈ S.context.freeDomain :=
        ((S.context.real_domain_product _).1 (T.point_admissible (σ a))).2
      exact ⟨by simpa only [point, Fin.append_left] using ordinary,
        by simpa only [point, Fin.append_right] using free⟩
    have correctFree a j : point a (Fin.natAdd (n + q) j) =
        (T.flag.reindex σ strict).scale a (F.freeNode j) := by
      change point a (Fin.natAdd (n + q) j) = T.flag.scale (σ a) (F.freeNode j)
      simpa only [point, Fin.append_right, w, packetFreeInput] using T.point_natAdd_eq_scale (σ a) j
    obtain ⟨τ, _, selected, exactPoint⟩ := Hilbert16.AnalyticOperations.exists_targets_of_fixed_free
      S.context O (T.flag.reindex σ strict) (T.flag_saturated.reindex σ strict)
      point pointRoom correctFree (fun a => by
        have ordinary : complexOrdinary (t a) ∈ O.ordinary.smaller := (small (inside a)).2
        simpa only [point, Fin.append_left, complexOrdinary, actualOrdinary] using ordinary)
    obtain ⟨a, ha⟩ := (cofinal selected).exists
    have pointEq : eraseGraphState (selected.point a) = Fin.append (t (τ a)) (w (τ a)) := by
      rw [exactPoint]
      funext j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
        simp only [eraseGraphState, point, Function.comp_apply, Fin.append_left, Fin.append_right]
    exact outside (τ a) (pointEq ▸ ha)
  refine ⟨U, W, isOpen_ball, mem_ball_self (by linarith), openW, ?_, ?_⟩
  · intro y ordinary free
    have inside : packetOrdinaryInput y ∈ K := ball_subset_closedBall ordinary
    have old := free (packetOrdinaryInput y) inside
    have split : Fin.append (packetOrdinaryInput y) (packetFreeInput y) = y :=
      Fin.append_castAdd_natAdd
    exact split ▸ old
  · intro Q
    let sourceOrdinary : Space (n + q) → Space n := fun x j => x (Fin.castAdd q j)
    let target := sourceOrdinary ⁻¹' U
    have openT : IsOpen target := isOpen_ball.preimage (by unfold sourceOrdinary; fun_prop)
    have contains : Fin.append b u ∈ target := by
      change sourceOrdinary (Fin.append b u) ∈ U
      simpa only [sourceOrdinary, Fin.append_left, U] using (mem_ball_self (show 0 < r / 2 by linarith) : b ∈ U)
    obtain ⟨Q', refineQ, ordinary⟩ :=
      Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood Q target openT contains
    refine ⟨Q', refineQ, fun T => ?_⟩
    filter_upwards [closeFree T] with a free
    have ordinaryEq : packetOrdinaryInput (eraseGraphState (T.point a)) =
        sourceOrdinary (packetOrdinaryInput (T.point a)) := by
      funext j
      simp only [packetOrdinaryInput, eraseGraphState, sourceOrdinary, Fin.append_left]
    have freeEq : packetFreeInput (eraseGraphState (T.point a)) = packetFreeInput (T.point a) := by
      funext j
      simp only [packetFreeInput, eraseGraphState, Fin.append_right]
    exact ⟨ordinaryEq.symm ▸ ordinary _ (T.ordinary_range a), freeEq.symm ▸ free⟩

#print axioms realGraphProductRoom

end Hilbert16.CleanRoom
