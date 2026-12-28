import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WorkingOrdinaryRoom
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The working room of the recorded comparison graph

After fixing the working order and the controls for reading the comparison
sheets, put the finite request in their ordinary room and in the terminal
branch domain, with positive slack.
Source: `04-calculus.tex:34–50,795–854,923–925`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The usable working request preserves the words, joins and backstep of
the demand and raises the auxiliary orders without changing the order of the
contracted trial. -/
theorem SheetGraph.exists_preparedComparisonRoom (G : SheetGraph X L weight)
    (demand : PacketRequest m n k b) (domains : OrdinaryRequirementsAtGerm demand)
    {identify accuracy N r : ℕ} (above : identify < N) (accurate : accuracy ≤ N) (jets : ℕ)
    (side : ℝ) {V : Set (Space n)} (openV : IsOpen V) (baseV : b ∈ V)
    {ρ : ℝ} (positive : 0 < ρ) :
    ∃ room : OrdinaryRoom n b,
      let Q := workingRequestIn demand room side (max (N + r + 2) jets) (max N jets)
      ComparisonRequestPrepared G.graph identify demand Q accuracy N r ∧
        G.InBox Q V ∧
        (∀ t ∈ Q.ordinary.larger, t ∈ L.complexDomain ∧
          L.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
        jets ≤ Q.jetOrder ∧ jets ≤ Q.taylorOrder ∧ side ≤ Q.minimumSideWeight := by
  let base : ComplexSpace n := Blueprint.complexify b
  let realProjection : ComplexSpace n → Space n := fun z j => (z j).re
  have realBase : realProjection base = b := by
    funext j
    exact Complex.ofReal_re _
  have realCont : Continuous realProjection := by
    unfold realProjection
    fun_prop
  have realNear : realProjection ⁻¹' V ∈ 𝓝 base :=
    (openV.preimage realCont).mem_nhds (show realProjection base ∈ V from realBase.symm ▸ baseV)
  have limitBase : L.complexInput base = Blueprint.complexify (Fin.append b u) := by
    change L.complexInput (fun j => (b j : ℂ)) = fun j => ((Fin.append b u j : ℝ) : ℂ)
    simpa only [L.real_base] using L.reality b L.real_contains
  have limitNear :
      L.complexInput ⁻¹' Metric.ball (Blueprint.complexify (Fin.append b u)) ρ ∈ 𝓝 base :=
    (L.complex_analytic _ L.complex_contains).continuousAt
      (Metric.isOpen_ball.mem_nhds (limitBase.symm ▸ Metric.mem_ball_self positive))
  let U : Set (ComplexSpace n) :=
    {z | realProjection z ∈ G.graph.ordinaryDomain ∧ z ∈ G.graph.ordinary.complexDomain} ∩
      (realProjection ⁻¹' V ∩ L.complexInput ⁻¹' Metric.ball (Blueprint.complexify (Fin.append b u)) ρ)
  have near : U ∈ 𝓝 base :=
    inter_mem (comparisonBox_neighborhood G.graph) (inter_mem realNear limitNear)
  obtain ⟨box, smaller, larger, fits, args⟩ := exists_workingOrdinaryRoom demand domains near
  let Q := workingRequestIn demand box side (max (N + r + 2) jets) (max N jets)
  have jet : max (N + r + 2) jets ≤ Q.jetOrder := le_max_right _ _
  have taylor : max N jets ≤ Q.taylorOrder := le_max_right _ _
  have auxiliary : N + r + 2 ≤ Q.jetOrder := (le_max_left _ _).trans jet
  have orders : WorkingOrders identify Q N r :=
    ⟨above, by omega, auxiliary, (le_max_left _ _).trans taylor⟩
  have realIn {x : Space n} (hx : Blueprint.complexify x ∈ closure box.larger) :
      x ∈ G.graph.ordinaryDomain ∧ x ∈ V := by
    have read := fits hx
    have same : realProjection (Blueprint.complexify x) = x := funext fun l => Complex.ofReal_re (x l)
    have graphPoint : realProjection (Blueprint.complexify x) ∈ G.graph.ordinaryDomain := read.1.1
    have roomPoint : realProjection (Blueprint.complexify x) ∈ V := read.2.1
    exact ⟨same ▸ graphPoint, same ▸ roomPoint⟩
  refine ⟨box, ⟨workingRequestIn_working demand smaller larger args _ _ _, accurate, orders,
    fun x hx => (realIn hx).1, fun _ hz => (fits hz).1.2⟩, ?_, ?_,
    (le_max_right _ _).trans jet, (le_max_right _ _).trans taylor, le_max_right _ _⟩
  · intro x hx
    obtain ⟨graph, near⟩ := realIn (subset_closure hx)
    exact ⟨near, graph⟩
  · intro t ht
    have read := fits (subset_closure ht)
    exact ⟨read.1.2, read.2.2⟩

#print axioms SheetGraph.exists_preparedComparisonRoom

end Hilbert16.CleanRoom
