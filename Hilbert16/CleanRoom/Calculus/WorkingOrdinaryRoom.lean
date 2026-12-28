import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.PulledBackRawsContract
import Hilbert16.CleanRoom.Calculus.WorkingRequests
/-! # Working boxes in the original analytic argument domains -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {b : Space n}

/-- The box of a finite demand can be shrunk with positive slack in all its specified
neighborhoods and another neighborhood of the ordinary germ.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–50,110–114`. -/
theorem exists_workingOrdinaryRoom (R : PacketRequest m n k b) (domains : OrdinaryRequirementsAtGerm R)
    {U : Set (ComplexSpace n)} (restriction : U ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ V : OrdinaryRoom n b, V.smaller ⊆ R.ordinary.smaller ∧ V.larger ⊆ R.ordinary.larger ∧
      closure V.larger ⊆ U ∧ ∀ D ∈ R.ordinaryDomainRequirements, closure V.larger ⊆ D := by
  have all : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), ∀ D ∈ R.ordinaryDomainRequirements, z ∈ D :=
    (eventually_all_finite R.ordinaryDomainRequirements.finite_toSet).mpr domains
  have locallyIn : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), z ∈ U := restriction
  obtain ⟨O, inside, openO, center⟩ := mem_nhds_iff.mp (locallyIn.and all)
  obtain ⟨Q, smallQ, insideQ, _⟩ := R.ordinary.bounded_refinement_within O openO center
  obtain ⟨V, smallV, _⟩ := Q.bounded_refinement
  have hV : V.larger ⊆ Q.larger := smallV.trans (subset_closure.trans Q.closure_inside)
  have sub : closure V.larger ⊆ O := ((closure_mono smallV).trans Q.closure_inside).trans insideQ
  have hQ : Q.larger ⊆ R.ordinary.larger := smallQ.trans (subset_closure.trans R.ordinary.closure_inside)
  exact ⟨V, (subset_closure.trans V.closure_inside).trans (hV.trans smallQ), hV.trans hQ,
    fun _ hz => (inside (sub hz)).1, fun D hD _ hz => (inside (sub hz)).2 D hD⟩

variable {Tag : Type} {q : ℕ} {F : FlagSignature m k} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}

/-- Both the real product room and the limiting analytic branch domain contain a
neighborhood of the complexified ordinary base point. Source: `04-calculus.tex:675–687,923–925`. -/
theorem comparisonBox_neighborhood (graph : LiftedImplicitGraph system room branch) :
    {z : ComplexSpace n | (fun j => (z j).re) ∈ graph.ordinaryDomain ∧ z ∈ graph.ordinary.complexDomain} ∈
      𝓝 (fun j => (b j : ℂ)) := by
  have re : Continuous (fun z : ComplexSpace n => fun j => (z j).re) := by fun_prop
  exact ((graph.ordinary_open.preimage re).inter graph.ordinary.complex_open).mem_nhds
    ⟨by simpa using graph.ordinary_contains, graph.ordinary.complex_contains⟩

/-- Every finite list of actual old operand domains has a common neighborhood on the
limiting branch. Source: `04-calculus.tex:46–50,675–687,1068–1087`. -/
theorem operandBox_neighborhood {Lift : Type} {s : ℕ}
    (graph : LiftedImplicitGraph system room branch)
    (operand : Fin s → PacketCore Lift F (n + q) (Fin.append b u)) :
    {z : ComplexSpace n | ∀ i, graph.ordinary.realInput (fun j => (z j).re) ∈ (operand i).ordinaryDomain} ∈
      𝓝 (fun j => (b j : ℂ)) := by
  have re : Continuous (fun z : ComplexSpace n => fun j => (z j).re) := by fun_prop
  have atBase : (fun j => ((b j : ℂ)).re) = b := by ext j; simp
  have cont := graph.ordinary.real_analytic.continuousAt.comp_of_eq re.continuousAt atBase
  have each (i : Fin s) : ∀ᶠ z : ComplexSpace n in 𝓝 (fun j => (b j : ℂ)),
      graph.ordinary.realInput (fun j => (z j).re) ∈ (operand i).ordinaryDomain :=
    cont.eventually ((operand i).ordinaryDomain_open.mem_nhds (by
      simpa only [Function.comp_apply, atBase, graph.ordinary.real_base] using
        (operand i).ordinary_contains))
  exact Filter.eventually_all.mpr each

/-- Once a calculation specifies its required side weight, jet order and operand list,
there is a working request whose box fits the same graph and every listed operand.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:46–50,821–855,1068–1087`. -/
theorem exists_comparisonRequestPrepared {Lift : Type} {s : ℕ}
    (graph : LiftedImplicitGraph system room branch)
    (demand : PacketRequest m n k b) (identify accuracy r : ℕ) (side : ℝ)
    (domains : OrdinaryRequirementsAtGerm demand)
    (operand : Fin s → PacketCore Lift F (n + q) (Fin.append b u))
    {U : Set (ComplexSpace n)} (restriction : U ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (W : PacketRequest m n k b) (N : ℕ),
      ComparisonRequestPrepared graph identify demand W accuracy N r ∧
      side ≤ W.minimumSideWeight ∧ (∀ i, OperandBoxFits graph W (operand i)) ∧
      closure W.ordinary.larger ⊆ U ∧ W.transitions = demand.transitions ∧
      W.labels = demand.labels ∧ W.domainUses = demand.domainUses ∧
      W.ordinaryDomainRequirements = demand.ordinaryDomainRequirements := by
  obtain ⟨V, small, large, fit, explicit⟩ := exists_workingOrdinaryRoom demand domains
    (inter_mem (comparisonBox_neighborhood graph) (inter_mem (operandBox_neighborhood graph operand) restriction))
  let N := max (identify + 1) accuracy
  let W := workingRequestIn demand V side (N + r + 2) N
  have above : identify < N := (Nat.lt_succ_self identify).trans_le (le_max_left _ _)
  have jetOrder : N + r + 2 ≤ W.jetOrder := le_max_right _ _
  have orders : WorkingOrders identify W N r := ⟨above, by omega, jetOrder, le_max_right _ _⟩
  have realBox : ∀ x : Space n, (fun j => (x j : ℂ)) ∈ closure V.larger → x ∈ graph.ordinaryDomain := by
    intro x hx
    simpa using (fit hx).1.1
  refine ⟨W, N, ⟨workingRequestIn_working demand small large explicit _ _ _, le_max_right _ _, orders,
    realBox, fun _ hz => (fit hz).1.2⟩, le_max_right _ _, ?_, fun _ hz => (fit hz).2.2,
    rfl, rfl, rfl, rfl⟩
  intro i x hx
  simpa using (fit hx).2.1 i

#print axioms exists_workingOrdinaryRoom
#print axioms comparisonBox_neighborhood
#print axioms operandBox_neighborhood
#print axioms exists_comparisonRequestPrepared

end Hilbert16.CleanRoom
