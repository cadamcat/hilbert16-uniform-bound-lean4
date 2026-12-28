import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.SourceDomains.Lists
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAtlas
import Hilbert16.CleanRoom.AnalyticCore
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.AnalyticLifts
import Hilbert16.CleanRoom.AnalyticRaw
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LabelBandDomains
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The calculated source for one regular analytic operation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))

/-- Register all ordinary input dependencies of the actual
raw labels, uses and transition windows.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,95–158,623–652`. -/
def analyticSource (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i)) :
    PacketCore Tag G N c :=
  { H.analyticScalar ok adm laws with
    transitionDomains := H.analyticTransitions ok adm laws
    labelDomains := H.analyticLabels ok adm laws
    useDomains := H.analyticUses ok adm laws
    transitionDomains_nhds := fun t V h => (H.transitions_valid ok adm laws t V h).1
    labelDomains_nhds := fun x V h => (H.labels_valid ok adm laws x V h).1
    useDomains_nhds := fun u V h => (H.uses_valid ok adm laws u V h).1
    transitionDomains_open := fun t V h => (H.transitions_valid ok adm laws t V h).2
    labelDomains_open := fun x V h => (H.labels_valid ok adm laws x V h).2
    useDomains_open := fun u V h => (H.uses_valid ok adm laws u V h).2
    transitionDomains_budget := H.transitions_mono ok adm laws }

/-- All the domains of the main band use are named by the analytic label. -/
theorem analyticSource_label_band (x : Bool × PacketLabel M) (h : x.2.1.val < M)
    (V : Set (ComplexSpace N)) (used : V ∈ (H.analyticSource ok adm laws).useDomains
      ⟨x.1, x.2, none, ⟨x.2.1.val, h⟩, .band⟩) :
    V ∈ (H.analyticSource ok adm laws).labelDomains x :=
  List.mem_append_right _ (List.mem_cons_of_mem _
    (labelBandDomains_mem (H.analyticUses ok adm laws) x h V used))

#print axioms analyticSource_label_band

theorem analyticSource_restriction :
    PacketRestriction (Y 0).core (H.analyticSource ok adm laws) := by
  have cut := H.analyticScalar_restriction ok adm laws
  exact ⟨rfl,rfl,rfl,rfl,cut.real_subset,cut.cofinal⟩

/-- All independent-coordinate identities of the analytic
formula hold on their actual rooms, including the operations
on the zero prefixes of the two lateral determinations.
Source: `04-calculus.tex:95–109,197–209,245–285,623–652`. -/
theorem analyticSource_step :
    Calculation.analyticStep (Y 0).core (fun i => (H.argument ok i).core) f U
      (H.analyticSource ok adm laws) := by
  obtain ⟨agree,pos,valid⟩ := H.analytic_inputs fs ok f U adm
  have allowed := adm
  unfold Stage.wellFormed at allowed
  rw [PacketFormula.Admissible] at allowed
  refine ⟨agree,allowed.1,allowed.2.1,allowed.2.2.1,
    fun i => ⟨pos i,(H.arguments_inside ok adm i).2.2.2⟩,valid true,
    fun x hx => ⟨(H.analytic_values ok adm x hx).1,rfl⟩,?_,?_,
    H.analyticAtlas_positive ok adm laws,fun _ _ => rfl⟩
  · intro r x hx
    refine ⟨r.room U,r.input,isOpen_interior,hx,Subset.rfl,fun i =>
      ⟨r.same_lift i,fun _ hy => mem_iInter.mp (interior_subset hy).1 i⟩,?_⟩
    exact fun _ hy => ⟨(interior_subset hy).2,rfl⟩
  · intro sign j
    have eq : (H.analyticSource ok adm laws).raw sign ⟨j.castSucc,0⟩ =
        H.zeroRaw ok adm sign ⟨j.castSucc,0⟩ :=
      H.analyticRaw_band ok adm laws sign j
    rw [eq]
    intro r x hx
    refine ⟨r.room U,r.input,isOpen_interior,hx,Subset.rfl,fun i =>
      ⟨r.same_lift i,fun _ hy => mem_iInter.mp (interior_subset hy).1 i⟩,?_⟩
    exact fun _ hy => ⟨(interior_subset hy).2,rfl⟩

/-- The analytic calculation from the separate datum law of the selected source.
Source: `04-calculus.tex:197–209,223–241,623–652`. -/
def AnalyticOfLaw (_ : ComplexDatumLaw (H.analyticSource ok adm laws)) : Prop :=
  (H.packet (.analytic s f U fs)).isSome

#print axioms analyticSource
#print axioms analyticSource_restriction
#print axioms analyticSource_step

end Hilbert16.CleanRoom.RawStack
