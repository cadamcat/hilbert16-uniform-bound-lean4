import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-!
# Restricting the real room of a packet core

A smaller open ordinary room around the germ point and a smaller open free room
define a new core with the same atlas, backgrounds, logarithms, lifts and
cutoffs; only the real, ordinary and free domains and the real representatives
change. Every atlas field of the restricted core is definitionally the old one.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A product room inside the real room of a core. -/
structure ProductRoom (C : PacketCore Tag F n b) where
  ordinary : Set (Space n)
  ordinary_open : IsOpen ordinary
  ordinary_contains : b ∈ ordinary
  ordinary_subset : ordinary ⊆ C.ordinaryDomain
  free : Set (Space k)
  free_open : IsOpen free
  free_subset : free ⊆ C.freeDomain

namespace ProductRoom

variable {C : PacketCore Tag F n b}

/-- The real points of the product room. -/
def real (D : ProductRoom C) : Set (Space (n + k)) :=
  {x | (fun j => x (Fin.castAdd k j)) ∈ D.ordinary ∧ (fun j => x (Fin.natAdd n j)) ∈ D.free}

theorem real_subset (D : ProductRoom C) : D.real ⊆ C.realDomain := by
  intro x hx
  exact (C.real_domain_product x).mpr ⟨D.ordinary_subset hx.1, D.free_subset hx.2⟩

theorem real_open (D : ProductRoom C) : IsOpen D.real := by
  have hord : Continuous fun x : Space (n + k) => fun j => x (Fin.castAdd k j) :=
    continuous_pi fun j => continuous_apply _
  have hfree : Continuous fun x : Space (n + k) => fun j => x (Fin.natAdd n j) :=
    continuous_pi fun j => continuous_apply _
  exact (D.ordinary_open.preimage hord).inter (D.free_open.preimage hfree)

/-- The restricted core. -/
def core (D : ProductRoom C) : PacketCore Tag F n b :=
  { C with
    realDomain := D.real
    realDomain_open := D.real_open
    ordinaryDomain := D.ordinary
    ordinaryDomain_open := D.ordinary_open
    ordinary_contains := D.ordinary_contains
    freeDomain := D.free
    freeDomain_open := D.free_open
    real_domain_product := fun _ => Iff.rfl
    realLift_locally_fixed := by
      intro x hx
      obtain ⟨U, hU, hxU, hfix⟩ := C.realLift_locally_fixed x (D.real_subset hx)
      refine ⟨U ∩ D.real, hU.inter D.real_open, ⟨hxU, hx⟩, ?_⟩
      intro y hy
      exact ⟨hy.2, (hfix y hy.1).2⟩
    realCentral := fun x hx => C.realCentral x (D.real_subset hx)
    realRawRoot := fun sign x hx => C.realRawRoot sign x (D.real_subset hx)
    realFunction_analytic := fun x hx => C.realFunction_analytic x (D.real_subset hx)
    realFunction_identity := fun x hx => C.realFunction_identity x (D.real_subset hx)
    realLogarithm := fun x hx => C.realLogarithm x (D.real_subset hx)
    realBackground := fun x hx => C.realBackground x (D.real_subset hx)
    realScale_analytic := fun x hx => C.realScale_analytic x (D.real_subset hx)
    realScale_identity := fun x hx => C.realScale_identity x (D.real_subset hx)
    realBackground_analytic := fun x hx => C.realBackground_analytic x (D.real_subset hx)
    realBackground_identity := fun x hx => C.realBackground_identity x (D.real_subset hx)
    real_logarithm_values := fun x hx => C.real_logarithm_values x (D.real_subset hx)
    real_background_values := fun x hx => C.real_background_values x (D.real_subset hx)
    real_background_bounded := by
      obtain ⟨M, hM, hbound⟩ := C.real_background_bounded
      exact ⟨M, hM, fun x hx => hbound x (D.real_subset hx)⟩ }

theorem core_realDomain (D : ProductRoom C) : D.core.realDomain = D.real := rfl

theorem core_real_subset (D : ProductRoom C) : D.core.realDomain ⊆ C.realDomain :=
  D.real_subset

end ProductRoom

end Hilbert16.OrdinaryPacketPackages
