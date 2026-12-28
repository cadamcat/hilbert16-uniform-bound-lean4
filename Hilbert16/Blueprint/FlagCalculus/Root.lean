import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.AnnouncedInitialSourcePlan
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part2
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootCentralValue
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootUniform
/-!
# Starting the finite coupling

The initial state has no selected joins. A finite enlargement requests the
root functions and their needed jets, and the resulting coupling retains the
actual central holomorphic function on the original independent path.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- A root coupling begins on the supplied path and can move its working
anchor to enter the finitely many requested ordinary rooms. No inner join
has yet been fixed. Source: 03-separation.tex:78–112,270–294,435–452. -/
structure RootCoupling (V : PacketPathSupply C D) (h : V.History) where
  root : SelectedCoupledPrefix V C.firstBand 0
  extension : LaterRequestExtension (V.state h).request root.request
  same_path : SamePacketPath ((V.state h).family.test ()) root.test
  anchor : ((V.state h).family.test ()).workingAnchor ≤ root.test.workingAnchor
  lifts : (root.evaluation ()).lift = ((V.state h).evaluation ()).lift
  /-- The requested root label supplies a central representative in the working window.
  Source: 03-separation.tex:91–120,270–294. -/
  central_coverage : ∀ sign z, z ∈ coupledDomain root.test.geometry sign C.firstBand →
    root.test.InWindow root.coupled.bounds.threshold z.re →
    Nonempty (RepresentativeAt C.central ((root.evaluation ()).lift sign C.firstBand)
      (root.test.input z))
  central_identity : ∀ sign z, z ∈ coupledDomain root.test.geometry sign C.firstBand →
    ∀ r : RepresentativeAt C.central ((root.evaluation ()).lift sign C.firstBand)
      (root.test.input z), (root.coupled.packet () sign).value z = r.value

/-- The first coupling has no retained inner joins. -/
theorem rootCoupling_no_joins {h : V.History} (G : RootCoupling V h) :
    G.root.request.retainedJoins = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hlt := G.root.no_later_joins j hj
  have hz := C.firstBand_zero
  change j.val < C.firstBand.val at hlt
  omega

namespace Packages

/-- Request the zero-prefix raw functions, first jets, finite geometry powers
and rate comparisons on an already selected complete path, then start the
coupling with the actual central function. The initial request has no joins;
an external final request can retain other indices after this initial step.
Source: 03-separation.tex:78–112,270–294,435–452,1211–1224. -/
theorem separation_root_coupling (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) (h : V.History)
    (no_joins : (V.state h).request.retainedJoins = ∅) :
    Nonempty (RootCoupling V h) := by
  let R := (V.state h).request
  let R' : PacketRequest m n k b :=
    PacketRequest.withMainBandUses { R with
      labels := R.labels ∪ Hilbert16.RootTargets.rootLabels m
      derivatives := R.derivatives ∪ Hilbert16.RootTargets.rootDerivativeWords (n + k)
      derivatives_sublist := R.derivatives_sublist.union
        (Hilbert16.RootTargets.rootDerivativeWords_sublistClosed (n + k))
      minimumSideWeight := max R.minimumSideWeight (Hilbert16.RootTargets.leadingSideWeight F)
      minimumSideWeight_positive :=
        lt_of_lt_of_le R.minimumSideWeight_positive (le_max_left _ _)
      jetOrder := max R.jetOrder 2 }
  have hlater : LaterRequestExtension R R' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ht _ => ht⟩
    · refine ⟨fun _ hx => Finset.mem_union_left _ hx, fun _ hx => hx,
        fun _ hx => Finset.mem_union_left _ hx,
        fun _ hx => List.mem_append_left _ hx, le_max_left _ _, fun _ => le_rfl, fun _ hx => hx,
        fun _ hx => hx, le_max_left _ _, le_rfl, le_rfl, fun _ hx => hx, fun _ hx => hx, fun _ h => h⟩
    · intro j hj
      exact le_rfl
    · intro p hp
      exact hp
    · exact le_rfl
    · exact le_rfl
    · intro r hr hnew j hj l hlj
      exact False.elim (hnew hr)
  have words : HeldDemandsKept R R' := HeldDemandsKept.of_joinless no_joins
  let h' := V.next h R' hlater words
  have hrequested := V.requested h R' hlater words
  rcases hrequested with ⟨hlabels, _, hderivs, _, hweight, _, _, _, hjet, _, _, _, _⟩
  have hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ (V.state h').request.labels :=
    fun sign => hlabels (Finset.mem_union_right _ (Hilbert16.RootTargets.rootLabels_mem m sign))
  have hzeroth : [] ∈ (V.state h').request.derivatives :=
    hderivs (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_zeroth (n + k)))
  have hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ (V.state h').request.derivatives :=
    fun slot => hderivs (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_first (n + k) slot))
  have hsideweight : Hilbert16.RootTargets.leadingSideWeight F ≤ (V.state h').request.minimumSideWeight :=
    (le_max_right _ _).trans hweight
  have hjetorder : 2 ≤ (V.state h').request.jetOrder :=
    (le_max_right _ _).trans hjet
  obtain ⟨B', U⟩ := Hilbert16.RootTargets.unitFamilyRaisedUniform (V.state h').family (V.state h').evaluation
    (V.state h').bounds hlabel hzeroth hfirst hsideweight hjetorder
  let G := Hilbert16.RootTargets.rootFamilyWithCentralValue B' U
  let Q := Hilbert16.RootTargets.rootControlWithCentralValue B' U
  have hjoins : (V.state h').request.retainedJoins = ∅ := by
    have hext := V.extension_joins h R' hlater words
    rw [hext]
    exact no_joins
  let root_prefix : SelectedCoupledPrefix V C.firstBand 0 := {
    history := h'
    coupled := G
    control := Q
    no_later_joins := by
      intro j hj
      rw [hjoins] at hj
      exact (Finset.notMem_empty j hj).elim
  }
  exact ⟨{
    root := root_prefix
    extension := V.compatible h R' hlater words
    same_path := V.same_path h R' hlater words
    anchor := V.anchor h R' hlater words
    lifts := V.lifts h R' hlater words
    central_coverage := Hilbert16.RootTargets.central_coverage_of_root_bounds B' U.raw_root ()
    central_identity := fun sign z _ r =>
      Hilbert16.RootTargets.rootFamily_central_identity B' U () sign z r
  }⟩

end Packages

/-- Root construction supplies the same finite controls consumed by the
source-envelope, proxy, growth and source-ratio packages. -/
theorem root_coupled_analytic_estimates (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) (h : V.History)
    (no_joins : (V.state h).request.retainedJoins = ∅) :
    ∃ G : RootCoupling V h,
      ∃ S : CoupledSourceEnvelope G.root.coupled,
        ∃ B : CoupledProxyFamily G.root.coupled,
          Nonempty (CoupledGrowth G.root.coupled) ∧
            ∃ growth : CoupledProxyGrowth G.root.coupled B,
              Nonempty (CoupledSourceRatios G.root.coupled B) := by
  let G := (Packages.separation_root_coupling C D V h no_joins).some
  obtain ⟨S, B, raw, growth, ratios⟩ :=
    coupled_analytic_estimates G.root.coupled G.root.control
  exact ⟨G, S, B, raw, growth, ratios⟩

#print axioms rootCoupling_no_joins
#print axioms Packages.separation_root_coupling
#print axioms root_coupled_analytic_estimates

end Hilbert16.Blueprint
