import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prepared comparison with the same reached chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def identity (E : ScheduledPreparedEndpoint source) : ScheduledPreparedRetention E E where
  node := (OrderIso.refl _).toOrderEmbedding
  free := (OrderIso.refl _).toOrderEmbedding
  ordinary := Function.Embedding.refl _
  slot := (OrderIso.refl _).toOrderEmbedding
  zero := rfl
  base := fun _ => rfl
  original := fun _ => rfl
  originalFree := fun _ => rfl
  freeNode := fun _ => rfl
  dependent := fun _ h => h
  coefficients := fun _ _ _ => rfl
  unused := fun _ _ j outside => (outside ⟨j, rfl⟩).elim

variable (E : ScheduledPreparedEndpoint source)

private theorem identity_project (x : Space (E.n + E.k)) : (identity E).project x = x :=
  Fin.append_castAdd_natAdd

private theorem identity_exponent (ν : Retest.FlagExponent E.m) : raiseExponent (identity E).node ν = ν := by
  have coeff : extendScaleCoefficient (identity E).node (exponentCoordinates E.m ν) = exponentCoordinates E.m ν := by
    funext j
    exact extendScaleCoefficient_old (identity E).node _ j
  rw [raiseExponent, coeff, exponentOfCoordinates_coordinates]

private theorem identity_coefficient (g : ComplexOrdinaryGerm E.b) :
    (identity E).coefficientPullback g = g := by
  apply Subtype.ext
  let L : Space E.n →L[ℝ] Space E.n := coordinateSelector (identity E).ordinary
  have base : L E.b = E.b := rfl
  have map : (L : Space E.n → Space E.n) = id := rfl
  have comp : g.val.compTendsto L (base ▸ L.continuous.continuousAt) =
      ((Quotient.out g.val ∘ L) : Germ (𝓝 E.b) ℂ) := by
    conv_lhs => rw [← Quotient.out_eq g.val]
    exact Germ.coe_compTendsto _ _
  change g.val.compTendsto L (base ▸ L.continuous.continuousAt) = g.val
  exact comp.trans (by rw [map, Function.comp_id]; exact Quotient.out_eq g.val)

/-- The selected comparison of a reached chart with itself uses its
actual product and anchors. It needs no new estimates or fields.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:35–48,256–262`. -/
theorem identity_sameStage : (identity E).SameStage id := by
  refine ⟨strictMono_id, Eventually.of_forall (fun a => identity_project E _),
    Eventually.of_forall (fun _ => rfl), ?_, ?_⟩
  · obtain ⟨r, hr, ordinary⟩ := Metric.mem_nhds_iff.mp
      (E.field.core.ordinaryDomain_open.mem_nhds E.field.core.ordinary_contains)
    refine ⟨r, hr, Eventually.of_forall fun a => ?_⟩
    have free : E.field.freeInput (E.anchors.point a) ∈ E.field.core.freeDomain :=
      ((E.field.core.real_domain_product _).mp (E.anchors.admissible a)).2
    obtain ⟨ε, hε, near⟩ := Metric.mem_nhds_iff.mp (E.field.core.freeDomain_open.mem_nhds free)
    refine ⟨ε, hε, fun x ht hy => ?_⟩
    have real : x ∈ E.field.core.realDomain :=
      (E.field.core.real_domain_product x).mpr ⟨ordinary (mem_ball.mpr ht), near (mem_ball.mpr hy)⟩
    refine ⟨real, ?_, ?_, ?_, ?_⟩
    · simpa only [identity_project E] using real
    · rw [identity_project E]
    · intro i
      rw [identity_project E]
      rfl
    · intro i
      rw [identity_project E]
      rfl
  · intro i
    refine ⟨?_, ?_⟩
    · intro sign ν
      rw [identity_exponent E, identity_coefficient E]
      rfl
    · intro sign ν outside
      exact (outside ⟨ν, identity_exponent E ν⟩).elim

#print axioms identity_sameStage

end Hilbert16.CleanRoom.ScheduledPreparedRetention
