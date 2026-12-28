import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CommonPolynomial
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # A cofinal restriction keeps a bounded tube of free inputs

Bounded displacements of the free inputs keep the regime. A restriction which
retains every regime eventually therefore retains the whole tube, and a fixed
slice of the primitive room survives the later operations.
Source: `04-calculus.tex:561–586,1107–1125`, `05-elimination.tex:495–506,636–673`. -/
set_option autoImplicit false
noncomputable section
namespace Hilbert16.CleanRoom
open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C K : PacketCore Tag F n b}

theorem restriction_keeps_tube (h : PacketRestriction C K) (A : PacketRegimeWitness C) (E : ℝ) :
    ∀ᶠ q in atTop, ∀ s ∈ C.freeDomain, (∀ i, |s i - A.point q (Fin.natAdd n i)| ≤ E) → s ∈ K.freeDomain := by
  obtain ⟨r, pos, near⟩ := ordinary_free_box A (fun y => y ∈ K.realDomain)
    (fun B => packetRestriction_eventually_mem_regime h B (PacketRequest.nonempty m n k b).some) E
  filter_upwards [near] with q all s hs close
  have ord : (fun j => (Fin.append b s : Space (n + k)) (Fin.castAdd k j)) = b := funext fun j => Fin.append_left b s j
  have free : (fun j => (Fin.append b s : Space (n + k)) (Fin.natAdd n j)) = s := funext fun j => Fin.append_right b s j
  have mem : (Fin.append b s : Space (n + k)) ∈ C.realDomain := by
    refine (C.real_domain_product _).mpr ⟨?_, ?_⟩
    · rw [ord]; exact C.ordinary_contains
    · rw [free]; exact hs
  have out := all (Fin.append b s) mem (fun j => by rw [Fin.append_left, dist_self]; exact pos)
    (fun i => by rw [Fin.append_right]; exact close i)
  have := ((K.real_domain_product _).mp out).2
  rwa [free] at this

variable {T T' : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k₀ ↪o Fin S.freeCount)

/-- The slice of the primitive room passes to every packet restricted from it. -/
theorem slice_of_restriction {C K : PacketCore T' S.signature S.ordinaryCount S.flag.ordinaryLimit} (h : PacketRestriction C K)
    (B : PacketRegimeWitness C) (N : ℕ) (at_point : ∀ q, B.point q = Refinement.point S (q + N))
    (room : Refinement.slice S free C.freeDomain) : Refinement.slice S free K.freeDomain := by
  have tube := restriction_keeps_tube h B 1
  obtain ⟨M, hM⟩ := eventually_atTop.mp tube
  refine (room.and (eventually_ge_atTop (M + N))).mono fun q hq => ?_
  intro ref x near same
  have back : q - N + N = q := by omega
  refine hM (q - N) (by omega) x (hq.1 x near same) fun i => ?_
  rw [at_point, back, Refinement.point, Fin.append_right]
  have d := (dist_le_pi_dist x ref i).trans_lt near
  rw [Real.dist_eq] at d
  exact d.le
end Hilbert16.CleanRoom
#print axioms Hilbert16.CleanRoom.slice_of_restriction
#print axioms Hilbert16.CleanRoom.restriction_keeps_tube
