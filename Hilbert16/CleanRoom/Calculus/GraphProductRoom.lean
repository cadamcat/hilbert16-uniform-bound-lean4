import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealGraphProduct
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
/-! # Product rooms for the real branch

The independent inputs of a solved chart run in the product of an ordinary neighbourhood and an open free
set. The product lies in the source of the real branch and all chosen targets reach it. The free factor can
be taken to contain every free point over which one ordinary neighbourhood lies in the source.
Source: `04-calculus.tex:561–586,675–687,825–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- A product room for a real branch: an ordinary neighbourhood inside a given one and an open free set
whose product lies in the source of the branch and is reached by all chosen targets.
Source: `04-calculus.tex:675–687,825–855`. -/
structure GraphProductRoom (R : PacketRealImplicitRoom S) (D : Set (Space n)) where
  ordinary : Set (Space n)
  free : Set (Space k)
  ordinary_open : IsOpen ordinary
  contains : b ∈ ordinary
  inside : ordinary ⊆ D
  free_open : IsOpen free
  source : ∀ y : Space (n + k), packetOrdinaryInput y ∈ ordinary → packetFreeInput y ∈ free → y ∈ R.problem.sourceDomain
  cofinal : ∀ Q : PacketRequest m (n + q) k (Fin.append b u), ∃ Q', Q.Refines Q' ∧
    ∀ T : PacketTargets S.context Q', ∀ᶠ a in atTop,
      packetOrdinaryInput (eraseGraphState (T.point a)) ∈ ordinary ∧
        packetFreeInput (eraseGraphState (T.point a)) ∈ free

/-- The free factor can be taken to contain every free point over which a given ordinary neighbourhood
lies in the source of the branch. Source: `04-calculus.tex:561–586,675–687,825–855`. -/
theorem exists_graphProductRoom (R : PacketRealImplicitRoom S)
    (request : PacketRequest m (n + q) k (Fin.append b u)) {D V : Set (Space n)} (openD : IsOpen D) (baseD : b ∈ D)
    (openV : IsOpen V) (baseV : b ∈ V) :
    ∃ G : GraphProductRoom R D, ∀ w : Space k, (∀ c ∈ V, Fin.append c w ∈ R.problem.sourceDomain) → w ∈ G.free := by
  obtain ⟨U₀, W₀, openU₀, baseU₀, _, source₀, cofinal₀⟩ := realGraphProductRoom R request
  obtain ⟨s, sPositive, room⟩ := Metric.isOpen_iff.mp (openU₀.inter (openV.inter openD)) b ⟨baseU₀, baseV, baseD⟩
  let K := closedBall b (s / 2)
  have small : K ⊆ U₀ ∩ (V ∩ D) := (closedBall_subset_ball (by linarith)).trans room
  let W := {w : Space k | ∀ c ∈ K, Fin.append c w ∈ R.problem.sourceDomain}
  have openW : IsOpen W := isOpen_iff_mem_nhds.mpr fun w hw => by
    let join : Space k × Space n → Space (n + k) := fun a => Fin.append a.2 a.1
    have continuousJoin : Continuous join := by
      unfold join
      fun_prop
    have fiber : {w} ×ˢ K ⊆ join ⁻¹' R.problem.sourceDomain := by
      rintro ⟨v, t⟩ ⟨same, ht⟩
      have eq : v = w := mem_singleton_iff.mp same
      subst v
      exact hw t ht
    obtain ⟨A, E, openA, _, wA, allE, subset⟩ := generalized_tube_lemma
      (isCompact_singleton : IsCompact {w}) (isCompact_closedBall b (s / 2))
      (R.problem.source_open.preimage continuousJoin) fiber
    exact mem_of_superset (openA.mem_nhds (wA (mem_singleton w))) fun v hv t ht => by
      change (v, t) ∈ join ⁻¹' R.problem.sourceDomain
      exact subset (show (v, t) ∈ A ×ˢ E from ⟨hv, allE ht⟩)
  have larger : W₀ ⊆ W := fun w hw c hc => source₀ _
    (by
      have read : packetOrdinaryInput (Fin.append c w) = c := by
        funext j; simp only [packetOrdinaryInput, Fin.append_left]
      rw [read]
      exact (small hc).1)
    (by
      have read : packetFreeInput (Fin.append c w) = w := by
        funext j; simp only [packetFreeInput, Fin.append_right]
      rwa [read])
  let ordinary : Space (n + q) → Space n := fun x j => x (Fin.castAdd q j)
  refine ⟨{
    ordinary := ball b (s / 2)
    free := W
    ordinary_open := isOpen_ball
    contains := mem_ball_self (half_pos sPositive)
    inside := fun c hc => (small (ball_subset_closedBall hc)).2.2
    free_open := openW
    source := fun y hy hw => by
      have split : Fin.append (packetOrdinaryInput y) (packetFreeInput y) = y := Fin.append_castAdd_natAdd
      exact split ▸ hw _ (ball_subset_closedBall hy)
    cofinal := fun Q => ?_ }, fun w hw c hc => hw c (small hc).2.1⟩
  obtain ⟨Q₀, refinement, payoff⟩ := cofinal₀ Q
  let O := ordinary ⁻¹' ball b (s / 2)
  have openO : IsOpen O := isOpen_ball.preimage (by unfold ordinary; fun_prop)
  have baseO : Fin.append b u ∈ O := by
    change ordinary (Fin.append b u) ∈ ball b (s / 2)
    simpa only [ordinary, Fin.append_left] using (mem_ball_self (half_pos sPositive) : b ∈ ball b (s / 2))
  obtain ⟨Q₁, smaller, selected⟩ :=
    Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood Q₀ O openO baseO
  refine ⟨Q₁, refinement.trans smaller, fun T => ?_⟩
  filter_upwards [payoff (T.weaken smaller)] with a ha
  have same : packetOrdinaryInput (eraseGraphState (T.point a)) = ordinary (packetOrdinaryInput (T.point a)) := by
    funext j
    simp only [packetOrdinaryInput, eraseGraphState, ordinary, Fin.append_left]
  exact ⟨same.symm ▸ selected _ (T.ordinary_range a), larger ha.2⟩

#print axioms exists_graphProductRoom

end Hilbert16.CleanRoom
