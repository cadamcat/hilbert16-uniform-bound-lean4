import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestedAdmittedProduct
import Hilbert16.CleanRoom.Tools.RetestedBackgroundEdge
import Hilbert16.CleanRoom.Tools.RetestedProjectedRoom
import Hilbert16.CleanRoom.Tools.RetestedSuffixMapsOnRooms
/-! # The common real cut at a matched promotion

The retained free projection is admitted on the selected product.
A bounded residual edge which is absent on the original chart
therefore remains absent on the cut chart.
Source: `05-elimination.tex:103–117,138–155,495–526,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The selected common cut gives the bounded-background test
simultaneously for all retained dependent rows. -/
theorem MatchesAlongFree.background_cut (cmp : p.MatchesAlongFree) (same : p.SameStage s) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (U : Set (Space D.n)) (V : Set (Space D.k))
      (cut : Stage.cuttable D.slots U V) (keep : ∀ a, D.anchors.point (t a) ∈ productSet U V),
      let W := (D.selectedCut ht cut keep).endpoint
      (∀ i ∉ range E.F.freeNode, ∀ ξ : Fin (E.n+E.k),
        noBackgroundEdge E.anchors.point E.field.core.realDomain ξ
          (fun x => E.field.core.realBackgroundFunction x i) →
        noBackgroundEdge W.anchors.point W.field.core.realDomain (p.position ξ)
          (fun x => W.field.core.realBackgroundFunction x (p.node i))) := by
  have trivialTest : p.AlongFree (fun _ => True) := fun _ =>
    Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => True.intro
  obtain ⟨N,U,V,cut,points,all,_,_,_⟩ := trivialTest.admitted_product same
  let t (a : ℕ) := a+N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  refine ⟨t,ht,U,V,cut,points,?_⟩
  intro W i dep ξ old
  obtain ⟨q,hq,radius⟩ := (cmp.background_germs i dep).uniform_radius
  obtain ⟨r,hr,edge⟩ := old
  refine ⟨min q r,lt_min hq hr,?_⟩
  filter_upwards [ht.tendsto_atTop.eventually radius,ht.tendsto_atTop.eventually same.2.1,
    (same.1.comp ht).tendsto_atTop.eventually edge] with a here anchor absent x hx close
  have product : x ∈ productSet U V := hx
  have oldRoom := (cut.choose 0).2.2.2 product
  change dist x (D.anchors.point (t a)) < min q r at close
  obtain ⟨hy,germ⟩ := here x oldRoom (close.trans_le (min_le_left _ _)) (all x product).1
  change fderiv ℝ (fun y => D.field.core.realBackgroundFunction y (p.node i)) x
    (Pi.single (p.position ξ) 1) = 0
  rw [p.derivative (f := fun y => D.field.core.realBackgroundFunction y (p.node i))
    (g := fun y => E.field.core.realBackgroundFunction y i) germ ξ]
  apply absent _ hy
  change dist (p.project x) (E.anchors.point (s (t a))) < r
  rw [← anchor]
  exact (p.project_dist_le x (D.anchors.point (t a))).trans_lt (close.trans_le (min_le_right _ _))

#print axioms MatchesAlongFree.background_cut

end Hilbert16.CleanRoom.Retention
