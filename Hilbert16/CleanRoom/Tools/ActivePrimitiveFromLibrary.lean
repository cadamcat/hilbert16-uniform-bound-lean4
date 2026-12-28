import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ActiveFlagRebase
import Hilbert16.CleanRoom.Tools.ActiveFloorAssembly
import Hilbert16.CleanRoom.Tools.ActivePrimitiveReference
import Hilbert16.CleanRoom.Tools.CorrectedPrimitiveTests
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! From the relative primitive library on the rebased flag to
the permitted active numerical insertion. Source:
`04-calculus.tex:1107–1137`, `05-elimination.tex:593–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source}

/-- The selected rebased saturation is an eligible relative test.
Matching its retained primitive to the active numerical plan uses
the row functions and the common reference clock of that very rebase. -/
theorem primitiveReference_of_library (R : FloorPlan X) (rows : Rows R.extension (fun _ _ => True))
    (library : RelativePrimitiveLibrary source) : R.PrimitiveReference := by
  let D := X.first
  let h := X.first_earlier_active
  obtain ⟨u,W,free,size,hu,nodes,frees,signature,node,fre,clock,eligible,ordinary,freeValues,rowEq⟩ := R.rebase_at_first rows
  have relative := library X.first W free X.first_empty eligible
  have hm : X.first.m = X.m := congrArg (fun q : Σ (m : ℕ) (k : ℕ), FlagSignature m k => q.1) X.first_frame
  have hk : X.first.k = X.k := X.first_k
  rcases W with ⟨⟨⟨M,K,N,G,flag,sub,strict,embed,scale,dependent,background,coefficient,unused⟩,sat⟩,retOrd,retValues⟩
  change M = R.extension.scaleCount at nodes
  change K = R.extension.freeCount at frees
  subst M
  subst K
  change HEq G R.extension.signature at signature
  obtain rfl := eq_of_heq signature
  obtain ⟨U,Z,B,H,g,s,t,prim,common,gnode,gfree,gord,ht,time,points,added,slice⟩ := relative
  have gnode' : HEq g.node R.extension.oldNode := (heq_of_eq gnode).trans node
  have gfree' : HEq g.free R.free := (heq_of_eq gfree).trans fre
  have addedSize : N - X.first.n = R.extension.ordinaryCount - X.n := by
    change N = R.extension.ordinaryCount - X.n + X.first.n at size
    omega
  let π := coordinateSelector (𝕜 := ℝ) (Fin.castLE (addedSize ▸ Nat.sub_le N X.first.n) : Fin (R.extension.ordinaryCount-X.n) → Fin N)
  have prefixZero : π flag.ordinaryLimit = 0 := by
    funext j
    change flag.ordinaryLimit (Fin.castLE _ j) = 0
    apply eligible.2.2.2.1
    rintro ⟨i,eq⟩
    have e := eligible.2.2.1 i
    change (retOrd i).val = (N - X.first.n) + i.val at e
    change retOrd i = Fin.castLE _ j at eq
    rw [eq,Fin.val_castLE] at e
    omega
  have row : R.primitiveRows (Z 0).core (addedSize ▸ Nat.sub_le N X.first.n) := by
    intro i fresh dep
    obtain ⟨f,an,values,read⟩ := rowEq i fresh dep
    have freshW : i ∉ range embed := by
      have ranges : range embed = range R.extension.oldNode := heq_range hm node
      exact ranges ▸ fresh
    obtain ⟨g',an',U,openU,baseU,eq,real,formal⟩ := added i freshW dep
    refine ⟨f,an,values,g',an',?_,real,formal⟩
    have anComp : AnalyticAt ℝ (f ∘ π) flag.ordinaryLimit := by
      have af : AnalyticAt ℝ f (π flag.ordinaryLimit) := by rw [prefixZero]; exact an
      exact af.comp (π.analyticAt _)
    apply germ_of_flag flag an' anComp
    filter_upwards [read i rfl, openU.mem_nhds baseU] with x hx hU z inside
    have oldOrd : packetOrdinaryInput (n := N) (k := R.extension.scaleCount) (Fin.append x z) = x :=
      funext fun l => Fin.append_left _ _ _
    have e := eq (Fin.append x z) inside (oldOrd.symm ▸ hU)
    rw [oldOrd] at e
    exact e.symm.trans (hx z inside)
  let v := R.extension.subsequence ∘ (u ∘ t)
  refine ⟨U,N, X.first.d,flag.ordinaryLimit,Z,B,H,g,s,addedSize,prim,common,gnode',gfree',row,
    u ∘ t,v,id,hu.comp ht,R.extension.strictMono.comp (hu.comp ht),strictMono_id,?_,slice⟩
  intro a
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · have eq := time a
    rw [clock] at eq
    exact eq.trans ((congrFun h.index_eq (v a)).symm)
  · intro j fresh l same
    have small : j.val < R.extension.ordinaryCount-X.n := by
      by_contra! hlarge
      have hi : j.val - (R.extension.ordinaryCount-X.n) < X.first.n := by
        have hj := j.isLt
        change j.val < N at hj
        change N = R.extension.ordinaryCount-X.n+X.first.n at size
        omega
      let i : Fin X.first.n := ⟨j.val-(R.extension.ordinaryCount-X.n),hi⟩
      apply fresh
      refine ⟨i,?_⟩
      rw [gord]
      apply Fin.ext
      have e := eligible.2.2.1 i
      change (retOrd i).val = N-X.first.n+i.val at e
      change N = R.extension.ordinaryCount-X.n+X.first.n at size
      change (retOrd i).val = N-X.first.n+(j.val-(R.extension.ordinaryCount-X.n)) at e
      change (retOrd i).val = j.val
      omega
    change B.point a (Fin.castAdd R.extension.freeCount j) = _
    rw [points a]
    exact (Fin.append_left _ _ _).trans (ordinary (t a) j l same small)
  · intro j fresh
    have freshR : j ∉ range R.free := by
      have ranges : range g.free = range R.free := heq_range hk gfree'
      exact fun belongs => fresh (ranges ▸ belongs)
    change B.point a (Fin.natAdd N j) = _
    rw [points a]
    exact (Fin.append_right _ _ _).trans (freeValues (t a) j j rfl freshR)

/-- The relative primitive-library statement suffices for insertion
on every reached chart. -/
theorem _root_.Hilbert16.CleanRoom.InductionCases.insertFloor_of_relativeLibrary
    (library : RelativePrimitiveLibrary source) : InductionCases.InsertFloor source := by
  apply InductionCases.insertFloor_of_relativePrimitive
  intro X δ
  exact primitiveReference_of_library _ (InductionCases.activeFloorPlan_specs X δ).2.2 library

#print axioms primitiveReference_of_library
#print axioms InductionCases.insertFloor_of_relativeLibrary

end Hilbert16.CleanRoom.FloorPlan
