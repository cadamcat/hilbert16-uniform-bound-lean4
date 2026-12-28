import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.PromotionPrimitiveRowReceipt
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Row models on the selected primitive

The models for the added dependent rows are carried by the
primitive certificate of the actual retested chart.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–673`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I W K : Endpoint source}

private def dependentRowIndices (F : Σ (m : ℕ) (k : ℕ), FlagSignature m k) : Set ℕ :=
  {a | ∃ i : Fin F.1, i.val = a ∧ i ∉ range F.2.2.freeNode}

/-- The new dependent rows are identified at the beginning of
the primitive history, on the passive ordinary variables. -/
def Retention.PrimitiveRowModels (p : Retention X I) : Prop :=
  ∀ a ∈ dependentRowIndices I.frame, a ∉ range (fun j => (p.node j).val) →
    ∃ f : Space (I.n - X.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow I.first (I.n - X.n) f a

private theorem nodeValue_range {d d' e e' : ℕ}
    {v : Fin d ↪o Fin e} {w : Fin d' ↪o Fin e'}
    (dom : d = d') (cod : e = e') (eq : HEq v w) :
    range (fun i => (v i).val) = range (fun i => (w i).val) := by
  subst d'
  subst e'
  obtain rfl := eq_of_heq eq
  rfl

/-- Two readings of the same primitive insertion give the same row
models at their shared primitive. -/
theorem Retention.PrimitiveRowModels.of_same_start {p : Retention W K} {q : Retention X I}
    (rows : p.PrimitiveRowModels) (kept : p.sameInsertion q)
    (first : I.first = K.first) (oldCount : X.m = W.m) : q.PrimitiveRowModels := by
  have frame : I.frame = K.frame := I.first_frame.symm.trans ((congrArg Endpoint.frame first).trans K.first_frame)
  have size : I.m = K.m := congrArg Sigma.fst frame
  have nodes := nodeValue_range oldCount size kept.1
  intro i dep fresh
  rw [frame] at dep
  rw [nodes] at fresh
  have models := rows i dep fresh
  rwa [← first, ← kept.2.2.2] at models

/-- Read the primitive row models from the actual floor realization
on which the selected computation started. -/
theorem FloorPlan.primitiveRowModels_at_start (R : FloorPlan X)
    {Tag : Type} {Y : Fin (X.d + 1) → RealPacketField Tag R.extension.signature
      R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
    (p : Retention X H.endpoint) (node : p.node = R.extension.oldNode)
    (receipt : R.PrimitiveRowsAtStart H.endpoint) : p.PrimitiveRowModels := by
  rintro a ⟨i, rfl, dep⟩ fresh
  have new : i ∉ range R.extension.oldNode := by
    rintro ⟨j, hx⟩
    apply fresh
    refine ⟨j, ?_⟩
    change (p.node j).val = i.val
    exact (congrArg (fun e : Fin X.m ↪o Fin R.extension.scaleCount => (e j).val) node).trans
      (congrArg Fin.val hx)
  obtain ⟨U, N, d, c, fields, D, primitive, first, size, rows⟩ := receipt
  obtain ⟨f, analytic, _, g, ag, agree, actual, _⟩ := rows i new dep
  have read : EndRow primitive.endpoint (R.extension.ordinaryCount - X.n) f i.val := by
    intro l hl _
    obtain rfl : l = i := Fin.ext hl
    refine ⟨size ▸ Nat.sub_le N X.first.n, fun V => ?_⟩
    filter_upwards [V.ordinary_converges.eventually agree] with a ha
    exact (actual _ (V.admissible a)).trans ha
  exact ⟨f, analytic, first.symm ▸ read⟩

theorem Retention.PrimitiveRowModels.at_dependent {p : Retention X I} (rows : p.PrimitiveRowModels)
    (i : Fin I.m) (fresh : i ∉ range p.node) (dep : i ∉ range I.F.freeNode) :
    ∃ f : Space (I.n - X.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow I.first (I.n - X.n) f i.val := by
  apply rows i.val ⟨i, rfl, dep⟩
  rintro ⟨j, hj⟩
  exact fresh ⟨j, Fin.ext hj⟩

#print axioms Retention.PrimitiveRowModels.of_same_start
#print axioms FloorPlan.primitiveRowModels_at_start
#print axioms Retention.PrimitiveRowModels.at_dependent

end Hilbert16.CleanRoom
