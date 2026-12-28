import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # Rooms at free inputs displaced by bounded amounts

A restriction of a packet core retains every regime of the old core
along a tail. Displaced points of the old room near the anchors form a
regime along a subsequence, so a restriction retains all of them at
once. Moves keep the free domain. Source: `04-calculus.tex:223–241`,
`05-elimination.tex:96–98,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D : PacketCore T F n b}

/-- A restriction contains every point of the old room on a fixed
ordinary ball about the base whose free inputs lie within a fixed
distance of those of the anchors. -/
theorem room_of_restriction (H : PacketRestriction C D) (A : PacketRegimeWitness C) (E : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in atTop, ∀ y ∈ C.realDomain,
      (∀ j, dist (y (Fin.castAdd k j)) (b j) < r) →
      (∀ i, |y (Fin.natAdd n i) - A.point q (Fin.natAdd n i)| ≤ E) → y ∈ D.realDomain :=
  ordinary_free_box A (· ∈ D.realDomain)
    (fun B => packetRestriction_eventually_mem_regime H B (PacketRequest.nonempty m n k b).some) E

/-- The free domain of a restriction contains every free point of the
old free domain within a fixed distance of the free inputs of the
anchors. -/
theorem free_of_restriction (H : PacketRestriction C D) (A : PacketRegimeWitness C) (E : ℝ) :
    ∀ᶠ q in atTop, ∀ v ∈ C.freeDomain,
      (∀ i, |v i - A.point q (Fin.natAdd n i)| ≤ E) → v ∈ D.freeDomain := by
  obtain ⟨r, hr, room⟩ := room_of_restriction H A E
  filter_upwards [room] with q hq v hv near
  have hy : Fin.append b v ∈ C.realDomain := by
    refine (C.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [Fin.append_left] using C.ordinary_contains
    · simpa only [Fin.append_right] using hv
  have mem := hq _ hy (fun j => by simpa only [Fin.append_left, dist_self] using hr)
    (fun i => by simpa only [Fin.append_right] using near i)
  simpa only [Fin.append_right] using ((D.real_domain_product _).mp mem).2

namespace Stage

variable {Tag : Type} {d : ℕ}
  (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core)
  (f : PacketFormula (d + 1) n m k) (ok : (f.interpret Y B).isSome)
  (h : canStore Y B f ok)

/-- After a store the free domain retains every old free point within
a fixed distance of the free inputs of the anchors. -/
theorem free_store (ready : Ready Y) (E : ℝ) :
    ∀ᶠ q in atTop, ∀ v ∈ (Y 0).core.freeDomain,
      (∀ i, |v i - B.point q (Fin.natAdd n i)| ≤ E) →
      v ∈ (store Y B f ok h 0).core.freeDomain :=
  free_of_restriction (store_restriction Y B f ok ready h) B E

end Stage

namespace Move

variable {Tag : Type} {d l : ℕ} {c : Space l} (M : Move b c)
  (Y : Fin (d + 1) → RealPacketField Tag F n b)

/-- A move keeps the free domain. -/
theorem free_eq (ok : (M.calculate Y).isSome) (i : Fin (d + 1)) :
    (M.slots Y ok i).core.freeDomain = (Y i).core.freeDomain :=
  (((M.calculate Y).get ok).property.2 i).1

/-- A move reads its room through its input map. -/
theorem room_iff (ok : (M.calculate Y).isSome) (i : Fin (d + 1)) (x : Space (l + k)) :
    x ∈ (M.slots Y ok i).core.realDomain ↔ M.input k x ∈ (Y i).core.realDomain :=
  (((M.calculate Y).get ok).property.2 i).2.1 x

end Move

#print axioms room_of_restriction
#print axioms free_of_restriction
#print axioms Stage.free_store
#print axioms Move.free_eq
#print axioms Move.room_iff

end Hilbert16.CleanRoom
