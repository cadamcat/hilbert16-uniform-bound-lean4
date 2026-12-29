import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.CleanRoom.GraphAssembly
import Hilbert16.ImplicitRoots.Defects
import Hilbert16.CleanRoom.Calculus.HistoryResidual
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
/-! # Working boxes in the original analytic argument domains -/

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

end Hilbert16.CleanRoom
