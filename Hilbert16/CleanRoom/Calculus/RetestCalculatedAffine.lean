import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineLaw
import Hilbert16.CleanRoom.Calculus.RetestAffineChoice
import Hilbert16.CleanRoom.Calculus.RetestAffineMove
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.RetestOrdinaryCorrectionCase
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.JointLawAffineCalculate
import Hilbert16.CleanRoom.Tools.JointLawAffineOpen
import Hilbert16.CleanRoom.Transport
/-! # The calculated affine pullback of a simultaneous stage -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.OrdinaryPacketPackages
open scoped Topology

open private Retention.transport_primitive from Hilbert16.CleanRoom.Calculus.RetestOrdinaryCorrectionCase

variable {RootTag : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {root : RealPacketField RootTag F₀ n₀ b₀} {B : PacketRegimeWitness root.core}
  {source : RootCertificate root B}

/-- Extend a chronological retest by the actual affine change. The same
anchor comparison, retained inputs and lifted ordinary formulas continue
through this step. Source: `04-calculus.tex:1121–1133`;
`05-elimination.tex:48–58,254–269,723–748`. -/
theorem Retention.replay_affine_of_calculation {E D : Endpoint source} (p : Retention E D) (affine : JointGrowth.AffineCalculate) {sub : ℕ → ℕ}
    (before : p.chronological sub) (c : Space E.n) (L : Space E.n ≃L[ℝ] Space E.n)
    (old : ((Move.affine E.b c L).calculate E.slots).isSome)
    (hits : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a)) :
    ∃ (c' : Space D.n) (L' : Space D.n ≃L[ℝ] Space D.n)
      (new : ((Move.affine D.b c' L').calculate D.slots).isSome)
      (out : Retention (E.affineTo c L old) (D.affineTo c' L' new)),
      out.sameInsertion p ∧ out.chronological sub ∧
      ∀ a, out.project ((D.affineTo c' L' new).anchors.point a) = (E.affineTo c L old).anchors.point (sub a) := by
  obtain ⟨c', L', retained⟩ := RetainedAffine.exists_extension p.ordinary E.b c L D.b p.base
  have new := affine (c := c') L' D.slots D.history.ready
  let out := p.affineMoved retained old new
  have chron := p.chronological_affineMoved retained old new before
  exact ⟨c', L', new, out, ⟨HEq.rfl, HEq.rfl, before.2.1, rfl⟩, chron,
    fun a => p.affineMoved_points retained old new (hits a)⟩

theorem Retention.replay_affine (record : JointGrowth.AffineListedLaw) {E D : Endpoint source} (p : Retention E D)
    {sub : ℕ → ℕ}
    (before : p.chronological sub) (c : Space E.n) (L : Space E.n ≃L[ℝ] Space E.n)
    (old : ((Move.affine E.b c L).calculate E.slots).isSome)
    (hits : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a)) :
    ∃ (c' : Space D.n) (L' : Space D.n ≃L[ℝ] Space D.n)
      (new : ((Move.affine D.b c' L').calculate D.slots).isSome)
      (out : Retention (E.affineTo c L old) (D.affineTo c' L' new)),
      out.sameInsertion p ∧ out.chronological sub ∧
      ∀ a, out.project ((D.affineTo c' L' new).anchors.point a) = (E.affineTo c L old).anchors.point (sub a) :=
  p.replay_affine_of_calculation (JointGrowth.affineCalculate record) before c L old hits

/-- Replay one affine change of the starting chart at the given primitive match.
The affine extension fixes the passive variables and pulls back the actual signed
arrays. Its calculated chart transports the common lifts and chronological maps.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:48–58,254–269,723–748`. -/
theorem retestFiniteRecipeDetermined_of_oneAffine_calculation (affine : JointGrowth.AffineCalculate)
    {E J : Endpoint source} (empty : E.path = [])
    (c : Space E.n) (L : Space E.n ≃L[ℝ] Space E.n)
    (old : ((Move.affine E.b c L).calculate E.slots).isSome)
    (primitive : Retention (E.affineTo c L old).first J) (sub : ℕ → ℕ) :
    RetestFiniteRecipeDetermined (E.affineTo c L old) J primitive sub := by
  intro matched _
  have original : (E.affineTo c L old).first = E :=
    (E.first_affineTo c L old).trans (by simp [Endpoint.first, empty])
  let p : Retention E J := original ▸ primitive
  obtain ⟨initial, nodes, frees⟩ := Retention.transport_primitive original primitive sub matched.1
  obtain ⟨c', L', retained⟩ := RetainedAffine.exists_extension p.ordinary E.b c L J.b p.base
  have new := affine (c := c') L' J.slots J.history.ready
  have start : p.chronological sub := by
    refine ⟨initial.2.2.2.1, initial.2.2.1, 0, by decide, by simp, ?_⟩
    simp [initial.1, initial.2.1]
  let D := J.affineTo c' L' new
  let out := p.affineMoved retained old new
  have first : D.first = J := (J.first_affineTo c' L' new).trans (by simp [Endpoint.first, initial.2.1])
  refine ⟨matched.1.receipt,
    D.reached _ ⟨first, out, sub, ?_, p.chronological_affineMoved retained old new start⟩⟩
  refine ⟨nodes.symm, frees.symm, matched.1.2.2.1, ?_⟩
  change J.n - (E.affineTo c L old).first.n = J.n - E.n
  rw [original]

theorem retestFiniteRecipeDetermined_of_oneAffine (record : JointGrowth.AffineListedLaw) {E J : Endpoint source}
    (empty : E.path = [])
    (c : Space E.n) (L : Space E.n ≃L[ℝ] Space E.n)
    (old : ((Move.affine E.b c L).calculate E.slots).isSome)
    (primitive : Retention (E.affineTo c L old).first J) (sub : ℕ → ℕ) :
    RetestFiniteRecipeDetermined (E.affineTo c L old) J primitive sub :=
  retestFiniteRecipeDetermined_of_oneAffine_calculation (JointGrowth.affineCalculate record) empty c L old primitive
    sub

#print axioms Retention.replay_affine
#print axioms retestFiniteRecipeDetermined_of_oneAffine

end Hilbert16.CleanRoom
