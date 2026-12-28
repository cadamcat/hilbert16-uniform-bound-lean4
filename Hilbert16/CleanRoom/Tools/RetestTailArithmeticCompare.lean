import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.Retest.PrefixSupport
/-! # Retaining the finite coefficient arithmetic across inserted flag nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}
  {L : PacketData C} {L' : PacketData C'} {i : Fin E.m} {i' : Fin D.m}
  {hi : i.val+1 < E.m} {hi' : i'.val+1 < D.m}

/-- The selected coefficient tails of two owning-band series agree
at each extracted exponent, with the full terminal coefficient arrays
and the inserted zero coordinates retained. -/
def TailSeriesRetained (x : TailSeries C L i hi) (x' : TailSeries C' L' i' hi') : Prop :=
  ∀ a sign, x'.hahnCoefficient a sign = p.reindexSeries (x.hahnCoefficient a sign)

namespace TailSeriesRetained

variable {p} {x y : TailSeries C L i hi} {x' y' : TailSeries C' L' i' hi'}

theorem zero : p.TailSeriesRetained (TailSeries.zero C L i hi) (TailSeries.zero C' L' i' hi') := by
  intro a sign
  rw [TailSeries.hahnCoefficient_zero,TailSeries.hahnCoefficient_zero,map_zero]

theorem add (h : p.TailSeriesRetained x x') (g : p.TailSeriesRetained y y') :
    p.TailSeriesRetained (x.add y) (x'.add y') := by
  intro a sign
  rw [TailSeries.hahnCoefficient_add,TailSeries.hahnCoefficient_add,h,g,map_add]

/-- Extra syntactic support pairs contribute zero in the actual
product coefficient when one of the opposite factors is absent. -/
theorem mul (h : p.TailSeriesRetained x x') (g : p.TailSeriesRetained y y')
    (control : x.ProductControl y) (control' : x'.ProductControl y') :
    p.TailSeriesRetained (x.mul y control) (x'.mul y' control') := by
  classical
  intro a sign
  rw [TailSeries.hahnCoefficient_mul,TailSeries.hahnCoefficient_mul,map_sum]
  let U := (TailSeries.pairs_finite x y a).toFinset
  let V := (TailSeries.pairs_finite x' y' a).toFinset
  let f := fun q : ℝ × ℝ => x'.hahnCoefficient q.1 sign * y'.hahnCoefficient q.2 sign
  let f₀ := fun q : ℝ × ℝ => p.reindexSeries (x.hahnCoefficient q.1 sign * y.hahnCoefficient q.2 sign)
  change ∑ q ∈ V, f q = ∑ q ∈ U, f₀ q
  have same (q : ℝ × ℝ) : f q = f₀ q := by
    dsimp [f,f₀]
    rw [h,g,map_mul]
  have onlyU : ∀ q ∈ U, q ∉ U ∩ V → f₀ q = 0 := by
    intro q hq hn
    have no : q ∉ V := fun hv => hn (Finset.mem_inter.mpr ⟨hq,hv⟩)
    have sum := ((Set.Finite.mem_toFinset _).mp hq).2.2
    rw [← same]
    dsimp [f]
    by_cases keep : q.1 ∈ x'.support
    · have absent : q.2 ∉ y'.support := fun hy => no ((Set.Finite.mem_toFinset _).mpr ⟨keep,hy,sum⟩)
      rw [TailSeries.hahnCoefficient_absent _ absent,mul_zero]
    · rw [TailSeries.hahnCoefficient_absent _ keep,zero_mul]
  have onlyV : ∀ q ∈ V, q ∉ U ∩ V → f q = 0 := by
    intro q hq hn
    have no : q ∉ U := fun hu => hn (Finset.mem_inter.mpr ⟨hu,hq⟩)
    have sum := ((Set.Finite.mem_toFinset _).mp hq).2.2
    rw [same]
    dsimp [f₀]
    by_cases keep : q.1 ∈ x.support
    · have absent : q.2 ∉ y.support := fun hy => no ((Set.Finite.mem_toFinset _).mpr ⟨keep,hy,sum⟩)
      rw [TailSeries.hahnCoefficient_absent _ absent,mul_zero,map_zero]
    · rw [TailSeries.hahnCoefficient_absent _ keep,zero_mul,map_zero]
  calc
    _ = ∑ q ∈ U ∩ V, f q := (Finset.sum_subset Finset.inter_subset_right onlyV).symm
    _ = ∑ q ∈ U ∩ V, f₀ q := Finset.sum_congr rfl fun q _ => same q
    _ = _ := Finset.sum_subset Finset.inter_subset_left onlyU

/-- The actual local finite sums remain retained even when their two
positive support bounds select different numbers of summands. -/
theorem locSum (x : ℕ → TailSeries C L i hi) (x' : ℕ → TailSeries C' L' i' hi')
    (h : ∀ j, p.TailSeriesRetained (x j) (x' j))
    (δ δ' : ℝ) (pos : 0 < δ) (pos' : 0 < δ')
    (bound : ∀ j a, a ∈ (x j).support → j * δ ≤ a)
    (bound' : ∀ j a, a ∈ (x' j).support → j * δ' ≤ a) :
    p.TailSeriesRetained (TailSeries.locSum x δ pos bound) (TailSeries.locSum x' δ' pos' bound') := by
  classical
  intro a sign
  rw [TailSeries.hahnCoefficient_locSum,TailSeries.hahnCoefficient_locSum,map_sum]
  let U := Finset.range (⌊a / δ⌋₊+1)
  let V := Finset.range (⌊a / δ'⌋₊+1)
  let f := fun j => (x' j).hahnCoefficient a sign
  let f₀ := fun j => p.reindexSeries ((x j).hahnCoefficient a sign)
  change ∑ j ∈ V, f j = ∑ j ∈ U, f₀ j
  have absent {w : TailSeries C L i hi} {d : ℝ} (hd : 0 < d) {j : ℕ}
      (lower : a ∈ w.support → j * d ≤ a) (late : j ∉ Finset.range (⌊a/d⌋₊+1)) :
      a ∉ w.support := by
    intro ha
    apply late
    have read := (le_div_iff₀ hd).mpr (lower ha)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor read))
  have onlyU : ∀ j ∈ U, j ∉ U ∩ V → f₀ j = 0 := by
    intro j hj hn
    have late : j ∉ V := fun hm => hn (Finset.mem_inter.mpr ⟨hj,hm⟩)
    have no : a ∉ (x' j).support := by
      intro ha
      apply late
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ pos').mpr (bound' j a ha))))
    change p.reindexSeries ((x j).hahnCoefficient a sign) = 0
    rw [← h j a sign,TailSeries.hahnCoefficient_absent _ no]
  have onlyV : ∀ j ∈ V, j ∉ U ∩ V → f j = 0 := by
    intro j hj hn
    have late : j ∉ U := fun hm => hn (Finset.mem_inter.mpr ⟨hm,hj⟩)
    have no := absent pos (bound j a) late
    change (x' j).hahnCoefficient a sign = 0
    rw [h j a sign,TailSeries.hahnCoefficient_absent _ no,map_zero]
  calc
    _ = ∑ j ∈ U ∩ V, f j := (Finset.sum_subset Finset.inter_subset_right onlyV).symm
    _ = ∑ j ∈ U ∩ V, f₀ j := Finset.sum_congr rfl fun j _ => h j a sign
    _ = _ := Finset.sum_subset Finset.inter_subset_left onlyU

end TailSeriesRetained

#print axioms TailSeriesRetained.mul
#print axioms TailSeriesRetained.locSum

end Hilbert16.CleanRoom.Retention
