import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestSymbolRows
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailPowers
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient symbol rows coefficient comparisons -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {q : ℕ} {u : Space q} {TU TW : Type}
  {C : PacketCore TU E.F (E.n+q) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+q) (Fin.append D.b u)}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {L : PacketData C} {L' : PacketData C'} {i : Fin E.m} {i' : Fin D.m}
  {hi : i.val+1 < E.m} {hi' : i'.val+1 < D.m}

/-- The linear combination over the later nodes of a retained dependent
row has the same formal coefficients. Only retained entries of the
triangular row contribute. -/
theorem independentLaterLinear_retained (l : Fin E.m) (dep : l ∉ range E.F.freeNode)
    (Z : Fin E.m → TailSeries C L i hi) (Z' : Fin D.m → TailSeries C' L' i' hi')
    (retained : ∀ q, l < q → p.IndependentTailSeriesRetained π base (Z q) (Z' (p.node q))) :
    p.IndependentTailSeriesRetained π base
      (TailSeries.listSum C L i hi ((Finset.univ.filter (l < ·)).toList.map fun q =>
        TailSeries.scale (E.F.coefficient l q : ℂ) (Z q)))
      (TailSeries.listSum C' L' i' hi' ((Finset.univ.filter (p.node l < ·)).toList.map fun q =>
        TailSeries.scale (D.F.coefficient (p.node l) q : ℂ) (Z' q))) := by
  classical
  intro a sign
  rw [TailSeries.hahnCoefficient_listSum,TailSeries.hahnCoefficient_listSum,List.map_map,List.map_map,
    Finset.sum_map_toList,Finset.sum_map_toList,map_sum]
  let U := Finset.univ.filter (l < ·)
  let V := Finset.univ.filter (p.node l < ·)
  let W := U.map p.node.toEmbedding
  let f := fun q : Fin D.m => (TailSeries.scale (D.F.coefficient (p.node l) q : ℂ) (Z' q)).hahnCoefficient a sign
  let g := fun q : Fin E.m => p.independentReindexSeries π base ((TailSeries.scale (E.F.coefficient l q : ℂ) (Z q)).hahnCoefficient a sign)
  change ∑ q ∈ V, f q = ∑ q ∈ U, g q
  have sub : W ⊆ V := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.node.strictMono (Finset.mem_filter.mp hj).2⟩
  calc
    _ = ∑ q ∈ W, f q := by
      symm
      apply Finset.sum_subset sub
      intro q hq hn
      have fresh : q ∉ range p.node := by
        rintro ⟨j,rfl⟩
        apply hn
        exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          p.node.lt_iff_lt.mp (Finset.mem_filter.mp hq).2⟩,rfl⟩
      dsimp [f]
      rw [p.unused l dep q fresh,Complex.ofReal_zero,TailSeries.hahnCoefficient_scale]
      change HahnSeries.single 0 (0 : ComplexOrdinaryGerm (Fin.append D.b u)) * _ = 0
      rw [HahnSeries.single_eq_zero,zero_mul]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro q hq
      change f (p.node q) = g q
      dsimp [f,g]
      rw [p.coefficients l dep q]
      exact ((retained q (Finset.mem_filter.mp hq).2).scale (E.F.coefficient l q : ℂ)) a sign

#print axioms independentLaterLinear_retained

end Hilbert16.CleanRoom.Retention
