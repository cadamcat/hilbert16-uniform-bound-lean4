import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedCriterion
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # The real bound after restriction to the calculated product room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {A : PacketRegimeWitness C} {P : RealPacketField T F n b}
  {v : Space (n + k) → ℝ}

/-- The product room may shorten the selected free tail. Intersect
the ordinary balls only once before applying the boundedness test.
Source: `04-calculus.tex:223–241,561–566,607–615`. -/
theorem PacketFormula.BoundedNear.on_cut (h : PacketFormula.BoundedNear A.point b v)
    (cut : PacketRestriction C P.core) (value : EqOn P.value v P.core.realDomain) :
    ∃ B : PacketRegimeWitness P.core, PacketFormula.BoundedNear B.point b P.value := by
  obtain ⟨N,B,points⟩ :=
    packetRestriction_regime_tail_exists cut A (PacketRequest.nonempty m n k b).some
  obtain ⟨r,M,hr,hM,bound⟩ := h
  obtain ⟨s,hs,room⟩ := Metric.mem_nhds_iff.mp
    (P.core.ordinaryDomain_open.mem_nhds P.core.ordinary_contains)
  refine ⟨B,min r s,M,lt_min hr hs,hM,?_⟩
  have shift : StrictMono (fun a : ℕ => a + N) :=
    fun _ _ hab => Nat.add_lt_add_right hab _
  filter_upwards [shift.tendsto_atTop.eventually bound] with a ha t ht
  have near := lt_min_iff.mp (mem_ball.mp ht)
  let x := Fin.append t (packetFreeInput (B.point a))
  have inside : x ∈ P.core.realDomain := by
    apply (P.core.real_domain_product x).mpr
    simp only [x, Fin.append_left, Fin.append_right]
    exact ⟨room (mem_ball.mpr near.2), ((P.core.real_domain_product _).mp (B.admissible a)).2⟩
  change |P.value x| ≤ M
  rw [value inside]
  unfold x
  rw [points]
  exact ha t (mem_ball.mpr near.1)

/-- The positive clause of a computed operation follows from
its actual value, its restriction and separation on its own
realization. Source: `04-calculus.tex:561–566,607–615`. -/
theorem positive_on_cut (cut : PacketRestriction C P.core)
    (value : EqOn P.value v P.core.realDomain)
    (leading : ¬ P.core.tree.array.IsZero → LeadingSeparation P.core)
    (bound : PacketFormula.BoundedNear A.point b v) : P.Positive := by
  obtain ⟨B,small⟩ := bound.on_cut cut value
  exact positive_of_local_bound P B small leading

#print axioms positive_on_cut

end Hilbert16.CleanRoom
