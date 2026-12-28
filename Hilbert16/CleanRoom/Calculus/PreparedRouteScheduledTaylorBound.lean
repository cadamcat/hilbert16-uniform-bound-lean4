import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStoredFormula
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Boundedness of ambient Taylor operands on the selected product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The reverse Taylor polynomial of a positively read operand is
bounded on an ordinary neighborhood. Each summand is an ordinary
polynomial times a positively read derivative.
Source: `05-elimination.tex:264–281,307–317,452–474`. -/
theorem scheduled_reverseTaylor_bounded
    (f : PacketFormula (d+1) n m k)
    (read : ScheduledPreparedState.Reading Y B (value Y f))
    (pos : (read.next.fields read.slot).Positive) (w : Fin n) (J : ℕ) :
    BoundedNear B.point b (value Y (f.reverseTaylor w J)) := by
  let ξ := Fin.castAdd k w
  have formula : value Y (f.reverseTaylor w J) = reverseTaylor ξ J (value Y f) :=
    funext (eval_reverseTaylor f w (fun e => (Y e).value) (Y 0).scale J)
  rw [formula]
  refine BoundedNear.sum (Finset.range J) _ (fun j _ => ?_)
  have factor : BoundedNear B.point b (fun x => (-x ξ) ^ j / (Nat.factorial j : ℝ)) :=
    bounded_ordinary (v := fun t => (-t w) ^ j / (Nat.factorial j : ℝ))
      (((continuous_apply w).continuousAt.neg.pow j).div_const _) _
  obtain ⟨U, law, cut, agrees, positive, _⟩ :=
    exists_selected_independent_jet (read.next.ready.1.complex read.slot) read.restriction
      read.value_on_result pos (List.replicate j ξ)
  exact factor.mul (boundedNear_of_restriction (A := B) cut agrees law positive)

/-- A storage cut preserves the bound of a further operand on
one ordinary neighborhood, even for an operand containing free
or ordinary derivatives.
Source: `04-calculus.tex:197–241,623–652`, `05-elimination.tex:264–281,307–332`. -/
theorem scheduled_bound_after_store {v : Space (n + k) → ℝ}
    (read : ScheduledPreparedState.Reading Y B v)
    (f : PacketFormula (d+1) n m k) (bound : BoundedNear B.point b (value Y f)) :
    BoundedNear read.storedMap.anchors.point b (value read.stored (f.map Fin.castSucc id id id)) := by
  have anchors (a : ℕ) : read.storedMap.anchors.point a = B.point (read.storedMap.subsequence a) :=
    read.storedMap.exact_hit a
  obtain ⟨r₀, hr₀, domain⟩ := Metric.isOpen_iff.mp
    (read.stored 0).core.ordinaryDomain_open b (read.stored 0).core.ordinary_contains
  have room (a : ℕ) (t : Space n) (ht : t ∈ ball b r₀) :
      Fin.append t (packetFreeInput (read.storedMap.anchors.point a)) ∈ (read.stored 0).core.realDomain := by
    have free := (((read.stored 0).core.real_domain_product _).mp (read.storedMap.anchors.admissible a)).2
    apply ((read.stored 0).core.real_domain_product _).mpr
    simpa only [Fin.append_left, Fin.append_right, packetFreeInput] using And.intro (domain ht) free
  obtain ⟨r, M, hr, hM, pay⟩ := bound
  refine ⟨min r r₀, M, lt_min hr hr₀, hM, ?_⟩
  filter_upwards [read.storedMap.strictMono.tendsto_atTop.eventually pay] with a ha t ht
  change |value read.stored (f.map Fin.castSucc id id id)
    (Fin.append t (packetFreeInput (read.storedMap.anchors.point a)))| ≤ M
  rw [read.replayed_formula_value f (room a t (ball_subset_ball (min_le_right r r₀) ht)), anchors]
  exact ha t (ball_subset_ball (min_le_left r r₀) ht)

#print axioms scheduled_reverseTaylor_bounded
#print axioms scheduled_bound_after_store

end Hilbert16.CleanRoom.Route
