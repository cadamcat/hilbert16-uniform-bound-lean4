import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RegimeNear
/-! # Rooms at free inputs displaced by bounded amounts

A restriction of a packet core retains every regime of the old core
along a tail. Displaced points of the old room near the anchors form a
regime along a subsequence, so a restriction retains all of them at
once. Moves keep the free domain. Source: `04-calculus.tex:223–241`,
`05-elimination.tex:96–98,495–506`. -/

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

end Stage

namespace Move

variable {Tag : Type} {d l : ℕ} {c : Space l} (M : Move b c)
  (Y : Fin (d + 1) → RealPacketField Tag F n b)

end Move

end Hilbert16.CleanRoom
