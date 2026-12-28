import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-!
# Ordinary and real domains of packet fields

A packet core's real domain is the product of its ordinary and free domains.
Hence a real-domain inclusion between two fields over the same signature,
with equal free domains, restricts to an ordinary-domain inclusion as soon
as the free domain is nonempty. Regime witnesses supply such points.
-/

noncomputable section

namespace Hilbert16.EliminationCenters

open Set Filter Topology Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A real-domain inclusion gives the ordinary-domain inclusion as soon as the
free domain is nonempty: restrict to the fiber over one free point. In
particular a restricted packet (smaller real domain) sits over a smaller
ordinary domain. -/
theorem ordinary_subset_of_real_subset {P Q : RealPacketField Tag F n b}
    (hne : Q.core.freeDomain.Nonempty)
    (hreal : Q.core.realDomain ⊆ P.core.realDomain) :
    Q.core.ordinaryDomain ⊆ P.core.ordinaryDomain := by
  intro o ho
  obtain ⟨f₀, hf₀⟩ := hne
  have e1 : (fun j => (Fin.append o f₀) (Fin.castAdd k j)) = o := by
    funext j
    exact Fin.append_left o f₀ j
  have e2 : (fun j => (Fin.append o f₀) (Fin.natAdd n j)) = f₀ := by
    funext j
    exact Fin.append_right o f₀ j
  have hxQ : Fin.append o f₀ ∈ Q.core.realDomain :=
    (Q.core.real_domain_product _).mpr (by rw [e1, e2]; exact ⟨ho, hf₀⟩)
  have hxP := hreal hxQ
  rw [P.core.real_domain_product] at hxP
  rw [e1] at hxP
  exact hxP.1

/-- A regime witness has all its anchors in the real domain, so the free
domain is nonempty. -/
theorem freeDomain_nonempty_of_witness {P : RealPacketField Tag F n b}
    (A : PacketRegimeWitness P.core) : P.core.freeDomain.Nonempty := by
  have hmem := A.admissible 0
  have hprod := (P.core.real_domain_product _).mp hmem
  exact ⟨_, hprod.2⟩

#print axioms ordinary_subset_of_real_subset
#print axioms freeDomain_nonempty_of_witness

end Hilbert16.EliminationCenters
