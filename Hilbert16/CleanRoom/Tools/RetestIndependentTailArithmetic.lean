import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentUnknownArrays
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailPowers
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
  {q : ℕ} {u : Space q} {TU TW : Type}
  {C : PacketCore TU E.F (E.n+q) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+q) (Fin.append D.b u)}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {L : PacketData C} {L' : PacketData C'} {i : Fin E.m} {i' : Fin D.m}
  {hi : i.val+1 < E.m} {hi' : i'.val+1 < D.m}

/-- The selected coefficient tails of two owning-band series agree
at each extracted exponent, with the full terminal coefficient arrays
and the inserted zero coordinates retained. -/
def IndependentTailSeriesRetained (x : TailSeries C L i hi) (x' : TailSeries C' L' i' hi') : Prop :=
  ∀ a sign, x'.hahnCoefficient a sign = p.independentReindexSeries π base (x.hahnCoefficient a sign)

namespace IndependentTailSeriesRetained

variable {p π base} {x y : TailSeries C L i hi} {x' y' : TailSeries C' L' i' hi'}

theorem zero : p.IndependentTailSeriesRetained π base (TailSeries.zero C L i hi) (TailSeries.zero C' L' i' hi') := by
  intro a sign
  rw [TailSeries.hahnCoefficient_zero,TailSeries.hahnCoefficient_zero,map_zero]

theorem add (h : p.IndependentTailSeriesRetained π base x x') (g : p.IndependentTailSeriesRetained π base y y') :
    p.IndependentTailSeriesRetained π base (x.add y) (x'.add y') := by
  intro a sign
  rw [TailSeries.hahnCoefficient_add,TailSeries.hahnCoefficient_add,h,g,map_add]

/-- Extra syntactic support pairs contribute zero in the actual
product coefficient when one of the opposite factors is absent. -/
theorem mul (h : p.IndependentTailSeriesRetained π base x x') (g : p.IndependentTailSeriesRetained π base y y')
    (control : x.ProductControl y) (control' : x'.ProductControl y') :
    p.IndependentTailSeriesRetained π base (x.mul y control) (x'.mul y' control') := by
  classical
  intro a sign
  rw [TailSeries.hahnCoefficient_mul,TailSeries.hahnCoefficient_mul,map_sum]
  let U := (TailSeries.pairs_finite x y a).toFinset
  let V := (TailSeries.pairs_finite x' y' a).toFinset
  let f := fun q : ℝ × ℝ => x'.hahnCoefficient q.1 sign * y'.hahnCoefficient q.2 sign
  let f₀ := fun q : ℝ × ℝ => p.independentReindexSeries π base (x.hahnCoefficient q.1 sign * y.hahnCoefficient q.2 sign)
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
    (h : ∀ j, p.IndependentTailSeriesRetained π base (x j) (x' j))
    (δ δ' : ℝ) (pos : 0 < δ) (pos' : 0 < δ')
    (bound : ∀ j a, a ∈ (x j).support → j * δ ≤ a)
    (bound' : ∀ j a, a ∈ (x' j).support → j * δ' ≤ a) :
    p.IndependentTailSeriesRetained π base (TailSeries.locSum x δ pos bound) (TailSeries.locSum x' δ' pos' bound') := by
  classical
  intro a sign
  rw [TailSeries.hahnCoefficient_locSum,TailSeries.hahnCoefficient_locSum,map_sum]
  let U := Finset.range (⌊a / δ⌋₊+1)
  let V := Finset.range (⌊a / δ'⌋₊+1)
  let f := fun j => (x' j).hahnCoefficient a sign
  let f₀ := fun j => p.independentReindexSeries π base ((x j).hahnCoefficient a sign)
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
    change p.independentReindexSeries π base ((x j).hahnCoefficient a sign) = 0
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

private theorem constantSeries (c : ℂ) :
    p.independentReindexSeries π base (HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space (E.n+q) => c) analyticAt_const)) =
      HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun _ : Space (D.n+q) => c) analyticAt_const) := by
  rw [p.independentReindex_single π base,show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero]
  rfl

theorem constant (c : ℂ) : p.IndependentTailSeriesRetained π base (TailSeries.constant C L i hi c) (TailSeries.constant C' L' i' hi' c) := by
  intro a sign
  rw [TailSeries.hahnCoefficient_constant,TailSeries.hahnCoefficient_constant]
  split_ifs with h
  · exact (constantSeries (p := p) (π := π) (base := base) c).symm
  · exact (map_zero _).symm

theorem scale (h : p.IndependentTailSeriesRetained π base x x') (c : ℂ) :
    p.IndependentTailSeriesRetained π base (x.scale c) (x'.scale c) := by
  intro a sign
  rw [TailSeries.hahnCoefficient_scale,TailSeries.hahnCoefficient_scale,h,map_mul,constantSeries]

theorem posPart (h : p.IndependentTailSeriesRetained π base x x') : p.IndependentTailSeriesRetained π base x.posPart x'.posPart := by
  intro a sign
  rw [TailSeries.hahnCoefficient_posPart,TailSeries.hahnCoefficient_posPart]
  split_ifs
  · exact (map_zero _).symm
  · exact h a sign

theorem euler (h : p.IndependentTailSeriesRetained π base x x') : p.IndependentTailSeriesRetained π base x.euler x'.euler := by
  intro a sign
  rw [TailSeries.hahnCoefficient_euler,TailSeries.hahnCoefficient_euler,h,map_mul,constantSeries]

/-- The selected finite powers retain their actual convolution
coefficients, even with separate estimates at every product. -/
theorem pow (h : p.IndependentTailSeriesRetained π base x x') : ∀ (j : ℕ) (u : x.PowerControl j) (v : x'.PowerControl j),
    p.IndependentTailSeriesRetained π base (x.pow j u) (x'.pow j v) := by
  intro j
  induction j with
  | zero => intro u v; exact constant 1
  | succ j ih =>
    intro u v
    rw [TailSeries.pow_succ,TailSeries.pow_succ]
    exact (ih u.1 v.1).mul h _ _

/-- The full locally finite geometric and exponential power sums
have the retained formal coefficients of the actual owning-band terms. -/
theorem geom (h : p.IndependentTailSeriesRetained π base x x') (hx : x.Positive) (hx' : x'.Positive)
    (u : ∀ j, x.PowerControl j) (v : ∀ j, x'.PowerControl j) :
    p.IndependentTailSeriesRetained π base (x.geom hx u) (x'.geom hx' v) := by
  unfold TailSeries.geom
  exact locSum _ _ (fun j => h.pow j (u j) (v j)) _ _ _ _ _ _

theorem exp (h : p.IndependentTailSeriesRetained π base x x') (hx : x.Positive) (hx' : x'.Positive)
    (u : ∀ j, x.PowerControl j) (v : ∀ j, x'.PowerControl j) :
    p.IndependentTailSeriesRetained π base (x.exp hx u) (x'.exp hx' v) := by
  unfold TailSeries.exp
  exact locSum _ _ (fun j => (h.pow j (u j) (v j)).scale ((j.factorial : ℂ)⁻¹)) _ _ _ _ _ _

#print axioms geom
#print axioms exp


end IndependentTailSeriesRetained

#print axioms IndependentTailSeriesRetained.mul
#print axioms IndependentTailSeriesRetained.locSum

end Hilbert16.CleanRoom.Retention
