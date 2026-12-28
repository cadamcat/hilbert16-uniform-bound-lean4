import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.RawTaylorSupport
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestFormalOwningSlices
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentUnknownArrays
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The finite formal raw Taylor collision sum on full later arrays -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

local notation "array" => Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))

/-- The complete formal weight of a raw Taylor collision uses a finite
unknown derivative word and the actual ambient correction arrays. -/
def formalRawTaylorWeight (symbols : OwningDerivativeSymbols S.context)
    (T : PacketTree m (n+q) (Fin.append b u)) (j : Fin m) (sign : Bool)
    (tails : AmbientCoefficientTails S) (c : FlagExponent 1 × List (FlagExponent 1)) : array :=
  ∑ color : Fin c.2.length → Fin q,
    Retest.CoefficientArray.constantHom m _ (tailScalarGerm _ (1 / (c.2.length.factorial : ℂ))) *
      unknownArrayJet symbols sign (List.ofFn color) (owningSliceArray T sign j (ofLex c.1).1) *
        ∏ t : Fin c.2.length, ((tails j (ofLex (c.2.get t)).1 (color t)).atlas.tree.array sign)

/-- The original formal raw coefficient has exactly the finite collision
sum, with each complete later-array weight. -/
def formalRawTaylorCoefficient (symbols : OwningDerivativeSymbols S.context)
    (T : PacketTree m (n+q) (Fin.append b u)) (j : Fin m) (a : ℝ) (sign : Bool)
    (tails : AmbientCoefficientTails S) : array :=
  ∑ c ∈ rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a,
    formalRawTaylorWeight symbols T j sign tails c

/-- A raw collision vanishes if its original child is absent or one of
its positive increment factors has zero array. -/
theorem formalRawTaylorWeight_absent (symbols : OwningDerivativeSymbols S.context)
    (T : PacketTree m (n+q) (Fin.append b u)) (j : Fin m) (sign : Bool)
    (tails : AmbientCoefficientTails S) (c : FlagExponent 1 × List (FlagExponent 1))
    (absent : (ofLex c.1).1 ∉ T.children sign j 0 ∨
      ∃ g ∈ c.2, ∀ i, ((tails j (ofLex g).1 i).atlas.tree.array sign) = 0) :
    formalRawTaylorWeight symbols T j sign tails c = 0 := by
  unfold formalRawTaylorWeight
  apply Finset.sum_eq_zero
  intro color _
  rcases absent with child | ⟨g,hg,zero⟩
  · rw [owningSliceArray_absent T sign j _ child,unknownArrayJet_zero,mul_zero,zero_mul]
  · obtain ⟨t,read⟩ := List.mem_iff_get.mp hg
    have factor : ((tails j (ofLex (c.2.get t)).1 (color t)).atlas.tree.array sign) = 0 := by
      rw [read]
      exact zero _
    rw [Finset.prod_eq_zero (Finset.mem_univ t) factor,mul_zero]

/-- The derivative and the finite collision sum preserve a zero full
original signed array. -/
theorem formalRawTaylorCoefficient_zero (symbols : OwningDerivativeSymbols S.context)
    (T : PacketTree m (n+q) (Fin.append b u)) (j : Fin m) (a : ℝ) (sign : Bool)
    (tails : AmbientCoefficientTails S) (zero : T.array sign = 0) :
    formalRawTaylorCoefficient symbols T j a sign tails = 0 := by
  unfold formalRawTaylorCoefficient
  apply Finset.sum_eq_zero
  intro c hc
  unfold formalRawTaylorWeight
  apply Finset.sum_eq_zero
  intro color _
  rw [owningSliceArray_zero T sign j _ zero,unknownArrayJet_zero,mul_zero,zero_mul]

/-- If all owning corrections vanish in the formal ring, the only
nonzero collision is the original child with the empty increment word. -/
theorem formalRawTaylorCoefficient_of_zeroCorrections (symbols : OwningDerivativeSymbols S.context)
    (T : PacketTree m (n+q) (Fin.append b u)) (j : Fin m) (a : ℝ) (sign : Bool)
    (tails : AmbientCoefficientTails S)
    (zero : ∀ g ∈ implicitPositiveClosure (fullOwningSeeds P sign j), ∀ i,
      ((tails j (ofLex g).1 i).atlas.tree.array sign) = 0) :
    formalRawTaylorCoefficient symbols T j a sign tails = owningSliceArray T sign j a := by
  let fiber := rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a
  let c₀ : FlagExponent 1 × List (FlagExponent 1) := (owningExponent a,[])
  have nil_unique (c : FlagExponent 1 × List (FlagExponent 1)) (mem : c ∈ fiber) (nil : c.2 = []) : c = c₀ := by
    have read := (mem_rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a c).mp mem
    have eq : c.1 = owningExponent a := by simpa [nil] using read.2.2
    exact Prod.ext eq nil
  have nonempty_zero (c : FlagExponent 1 × List (FlagExponent 1)) (mem : c ∈ fiber) (other : c ≠ c₀) :
      formalRawTaylorWeight symbols T j sign tails c = 0 := by
    have nonempty : c.2 ≠ [] := fun nil => other (nil_unique c mem nil)
    obtain ⟨g,w,read⟩ := List.exists_cons_of_ne_nil nonempty
    have hg : g ∈ c.2 := by rw [read]; exact List.mem_cons_self
    have rule := (mem_rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a c).mp mem
    exact formalRawTaylorWeight_absent symbols T j sign tails c (Or.inr ⟨g,hg,zero g (rule.2.1 g hg)⟩)
  have selected : formalRawTaylorWeight symbols T j sign tails c₀ = owningSliceArray T sign j a := by
    unfold formalRawTaylorWeight
    dsimp [c₀]
    rw [Fintype.sum_unique]
    have one : tailScalarGerm (Fin.append b u) 1 = 1 := by
      apply Subtype.ext
      rfl
    simp [unknownArrayJet,one,owningExponent]
  by_cases present : a ∈ T.children sign j 0
  · have mem : c₀ ∈ fiber := (mem_rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a c₀).mpr
      ⟨present,fun _ h => (List.not_mem_nil h).elim,by simp [c₀]⟩
    unfold formalRawTaylorCoefficient
    rw [Finset.sum_eq_single c₀ (fun c hc hne => nonempty_zero c hc hne) (fun hn => (hn mem).elim),selected]
  · rw [owningSliceArray_absent T sign j a present]
    unfold formalRawTaylorCoefficient
    apply Finset.sum_eq_zero
    intro c mem
    apply nonempty_zero c mem
    intro eq
    subst c
    exact present ((mem_rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a c₀).mp mem).1

#print axioms formalRawTaylorCoefficient_zero
#print axioms formalRawTaylorCoefficient_of_zeroCorrections

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
  (U : PacketTree E.m (E.n+q) (Fin.append E.b u)) (V : PacketTree D.m (D.n+q) (Fin.append D.b u))
  (j : Fin E.m) (sign : Bool)
  (symbolsU : OwningDerivativeSymbols SU.context) (symbolsW : OwningDerivativeSymbols SW.context)
  (tailsU : AmbientCoefficientTails SU) (tailsW : AmbientCoefficientTails SW)

local notation "reindex" => p.independentReindexSeries π base

/-- With the actual ambient symbols and ambient correction arrays
compared, every complete raw Taylor weight is retained. -/
theorem formalRawTaylorWeight_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (arrays : p.IndependentArrays π base U V)
    (symbols : ∀ i l imaginary,
      ((symbolsW (p.node l) (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries =
        reindex ((symbolsU l (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries)
    (correction : ∀ a i, ((tailsW (p.node j) a i).atlas.tree.array sign).toHahnSeries =
      reindex ((tailsU j a i).atlas.tree.array sign).toHahnSeries)
    (c : FlagExponent 1 × List (FlagExponent 1)) :
    (formalRawTaylorWeight symbolsW V (p.node j) sign tailsW c).toHahnSeries =
      reindex (formalRawTaylorWeight symbolsU U j sign tailsU c).toHahnSeries := by
  change Retest.CoefficientArray.toHahnSeriesHom (formalRawTaylorWeight symbolsW V (p.node j) sign tailsW c) =
    reindex (Retest.CoefficientArray.toHahnSeriesHom (formalRawTaylorWeight symbolsU U j sign tailsU c))
  simp only [formalRawTaylorWeight,map_sum,map_mul,map_prod,Retest.CoefficientArray.toHahnSeriesHom_apply,
    p.independentReindex_constant π base]
  apply Finset.sum_congr rfl
  intro color _
  rw [p.unknownArrayJet_series π base symbolsU symbolsW select sign (List.ofFn color)
    (p.owningSliceArray_retained π base arrays sign j (ofLex c.1).1) symbols]
  simp only [correction]

/-- The finite formal raw Taylor coefficient respects the independent
array map even when the two syntactic collision fibers differ. Additional
children or increment letters outside support have zero complete weights. -/
theorem formalRawTaylorCoefficient_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (arrays : p.IndependentArrays π base U V)
    (symbols : ∀ i l imaginary,
      ((symbolsW (p.node l) (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries =
        reindex ((symbolsU l (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries)
    (correction : ∀ a i, ((tailsW (p.node j) a i).atlas.tree.array sign).toHahnSeries =
      reindex ((tailsU j a i).atlas.tree.array sign).toHahnSeries)
    (zeroU : ∀ g ∉ implicitPositiveClosure (fullOwningSeeds PU sign j), ∀ i,
      ((tailsU j (ofLex g).1 i).atlas.tree.array sign) = 0)
    (zeroW : ∀ g ∉ implicitPositiveClosure (fullOwningSeeds PW sign (p.node j)), ∀ i,
      ((tailsW (p.node j) (ofLex g).1 i).atlas.tree.array sign) = 0) (a : ℝ) :
    (formalRawTaylorCoefficient symbolsW V (p.node j) a sign tailsW).toHahnSeries =
      reindex (formalRawTaylorCoefficient symbolsU U j a sign tailsU).toHahnSeries := by
  classical
  let X := rawOwningTaylorFiber U (fullOwningSeeds PU sign j) sign j 0 a
  let Y := rawOwningTaylorFiber V (fullOwningSeeds PW sign (p.node j)) sign (p.node j) 0 a
  let w := fun c => (formalRawTaylorWeight symbolsW V (p.node j) sign tailsW c).toHahnSeries
  let v := fun c => reindex (formalRawTaylorWeight symbolsU U j sign tailsU c).toHahnSeries
  have newZero (c) (old : c ∈ X) (fresh : c ∉ Y) : w c = 0 := by
    have read := (mem_rawOwningTaylorFiber U (fullOwningSeeds PU sign j) sign j 0 a c).mp old
    have absent : (ofLex c.1).1 ∉ V.children sign (p.node j) 0 ∨
        ∃ g ∈ c.2, g ∉ implicitPositiveClosure (fullOwningSeeds PW sign (p.node j)) := by
      by_contra! h
      exact fresh ((mem_rawOwningTaylorFiber V (fullOwningSeeds PW sign (p.node j)) sign (p.node j) 0 a c).mpr
        ⟨h.1,h.2,read.2.2⟩)
    dsimp only [w]
    rw [formalRawTaylorWeight_absent symbolsW V (p.node j) sign tailsW c
      (absent.imp id (fun ⟨g,hg,hn⟩ => ⟨g,hg,zeroW g hn⟩)),Retest.CoefficientArray.toHahnSeries_zero]
  have oldZero (c) (new : c ∈ Y) (fresh : c ∉ X) : v c = 0 := by
    have read := (mem_rawOwningTaylorFiber V (fullOwningSeeds PW sign (p.node j)) sign (p.node j) 0 a c).mp new
    have absent : (ofLex c.1).1 ∉ U.children sign j 0 ∨
        ∃ g ∈ c.2, g ∉ implicitPositiveClosure (fullOwningSeeds PU sign j) := by
      by_contra! h
      exact fresh ((mem_rawOwningTaylorFiber U (fullOwningSeeds PU sign j) sign j 0 a c).mpr
        ⟨h.1,h.2,read.2.2⟩)
    dsimp only [v]
    rw [formalRawTaylorWeight_absent symbolsU U j sign tailsU c
      (absent.imp id (fun ⟨g,hg,hn⟩ => ⟨g,hg,zeroU g hn⟩)),Retest.CoefficientArray.toHahnSeries_zero,map_zero]
  have compare (c) : w c = v c := p.formalRawTaylorWeight_compare π base U V j sign symbolsU symbolsW tailsU tailsW
    select arrays symbols correction c
  change Retest.CoefficientArray.toHahnSeriesHom (formalRawTaylorCoefficient symbolsW V (p.node j) a sign tailsW) =
    reindex (Retest.CoefficientArray.toHahnSeriesHom (formalRawTaylorCoefficient symbolsU U j a sign tailsU))
  simp only [formalRawTaylorCoefficient,map_sum,Retest.CoefficientArray.toHahnSeriesHom_apply]
  change ∑ c ∈ Y, w c = ∑ c ∈ X, v c
  calc
    _ = ∑ c ∈ X ∪ Y, w c := Finset.sum_subset Finset.subset_union_right (by
      intro c hc hn
      exact newZero c ((Finset.mem_union.mp hc).resolve_right hn) hn)
    _ = ∑ c ∈ X ∪ Y, v c := Finset.sum_congr rfl (fun c _ => compare c)
    _ = _ := (Finset.sum_subset Finset.subset_union_left (by
      intro c hc hn
      exact oldZero c ((Finset.mem_union.mp hc).resolve_left hn) hn)).symm

#print axioms formalRawTaylorCoefficient_compare

end Hilbert16.CleanRoom.Retention
