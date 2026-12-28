import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberChronology
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.PromotionRetainedCalculated
import Hilbert16.CleanRoom.Tools.PromotionRetainedDerivativeTest
/-! # The retained fiber test on the prescribed physical anchors

Selections and ordinary reanchoring keep the actual calculated
fields. Consequently the local fiber property, proved along every
regime, applies at the physical reference and gives its uniform
retained logarithmic derivative test.
Source: `05-elimination.tex:138–155,383–401,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D G H : Endpoint source} {p : Retention E D} {q : Retention G H}

/-- The same calculated fields and retained index embeddings
have the very same local fiber property. -/
theorem LocalFibers.reanchored (h : p.LocalFibers) (old : E.SameCalculatedFields G)
    (new : D.SameCalculatedFields H) (node : HEq q.node p.node) (free : HEq q.free p.free)
    (ord : HEq q.ordinary p.ordinary) (slot : HEq q.slot p.slot) : q.LocalFibers := by
  rcases E with ⟨TE,ME,KE,NE,dE,FE,bE,YE,BE,HE⟩
  rcases D with ⟨TD,MD,KD,ND,dD,FD,bD,YD,BD,HD⟩
  obtain ⟨_,_,rfl⟩ := old
  obtain ⟨_,_,rfl⟩ := new
  have nodes := eq_of_heq node
  have frees := eq_of_heq free
  have ordinary := eq_of_heq ord
  have slots : q.slot = p.slot := eq_of_heq slot
  have project : q.project (𝕜 := ℝ) = p.project := by
    funext x
    change Fin.append (fun j => x (Fin.castAdd KD (q.ordinary j)))
      (fun j => x (Fin.natAdd ND (q.free j))) =
      Fin.append (fun j => x (Fin.castAdd KD (p.ordinary j)))
        (fun j => x (Fin.natAdd ND (p.free j)))
    rw [ordinary,frees] <;> rfl
  have projection : q.selector = p.selector := by
    apply ContinuousLinearMap.ext
    intro x
    exact (q.selector_apply x).trans ((congrFun project x).trans (p.selector_apply x).symm)
  intro W
  filter_upwards [h W] with a ha
  obtain ⟨U,op,hu,inside,fiber⟩ := ha
  refine ⟨U,op,hu,inside,?_⟩
  unfold Retention.FibersOn at fiber ⊢
  rw [projection,nodes,slots]
  change (∀ i : Fin (dE+1), FiberConstant p.selector U (YD (p.slot i)).value) ∧
    ∀ i : Fin ME, FiberConstant p.selector U (fun x => (YD 0).scale x (p.node i))
  exact fiber

/-- The local retained fiber constancy gives exactly the uniform
edge and actual free-partial tests of the selected promotion. -/
theorem LocalFibers.derivative_test {l : ℕ} (h : p.LocalFibers)
    (pr : Promotion l D.m D.k) (ξ : Fin (D.n+D.k)) (fresh : ξ ∉ range p.position) :
    RetainedDerivativeTest p pr ξ := by
  have edge (i : Fin D.m) (dep : i ∉ range D.F.freeNode) (old : i ∈ range p.node) :
      noBackgroundEdge D.anchors.point D.field.core.realDomain ξ (fun x => D.field.core.realBackgroundFunction x i) := by
    obtain ⟨j,rfl⟩ := old
    have oldDep : j ∉ range E.F.freeNode := by
      rintro ⟨a,rfl⟩
      exact dep ⟨p.free a,(p.freeNode a).symm⟩
    exact LocalFibers.retained_edge p h fresh j oldDep
  constructor
  · intro j hj
    apply eventually_all.mpr
    intro i
    by_cases h : i ∉ range D.F.freeNode ∧ i ∈ range p.node
    · obtain ⟨s,hs,near⟩ := edge i h.1 h.2
      filter_upwards [near] with a ha _ _
      exact ha _ (D.anchors.admissible a) (by rwa [dist_self])
    · exact Eventually.of_forall fun _ dep old => (h ⟨dep,old⟩).elim
  · exact fun _ _ i used old => edge i used.1 old

#print axioms LocalFibers.reanchored
#print axioms LocalFibers.derivative_test

end Hilbert16.CleanRoom.Retention
