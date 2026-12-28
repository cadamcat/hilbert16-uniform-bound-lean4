import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSeriesTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeSeriesInputSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RateIncrementSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesAdd
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesConstant
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesEuler
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesExponential
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesScale
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
/-!
# Completeness in representatives of the symbol series

Source: 04-calculus.tex:315–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Outside the support every coefficient of these series is a zero tail or a finite sum of
zero tails: `CoefTail.zero` has the function `liftedConst 0`-like value with representatives
at every lift with domain everywhere (`tailZero_exists`, Pending/TailZero.lean); sums and products of such have
`AddRep`s. Prove closure of `RepComplete` under `add`, `scale`, `posPart`, `euler`, `mul`
(absent: no pairs, empty sum), `listSum`, `pow`, `locSum` (each summand absent), `later`,
`constant`, `zero`, then induct on `stageZ`/`stageAB`; `backgroundSeries` and
`derivativeSeries` have zero tails outside their support.
Tools: OwningSymbols/TailSeries.lean, TailAlgebra.lean, SymbolBand.lean definitions. -/

/-- The zero coefficient is the constant function `0`, defined at every lift. -/
private theorem coefZero_fn {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} :
    (CoefTail.zero C D p π).fn = fun _ => liftedConstant Tag (n + k) 0 := rfl

private theorem coefZero_rep {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (sign : Bool) (t : Tag) (x : ComplexSpace (n + k)) :
    Nonempty (RepresentativeAt ((CoefTail.zero C D p π).fn sign) t x) := by
  refine ⟨(⟨t, Set.mem_univ x, rfl⟩ :
      RepresentativeAt (liftedConstant Tag (n + k) 0) t x).cast
    (congrFun coefZero_fn sign).symm⟩

private theorem rep_cast_coef {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {u v : CoefTail C D p π} (h : u = v) {sign : Bool} {t : Tag}
    {x : ComplexSpace (n + k)} (hv : Nonempty (RepresentativeAt (v.fn sign) t x)) :
    Nonempty (RepresentativeAt (u.fn sign) t x) := by
  obtain ⟨r⟩ := hv
  exact ⟨r.cast (congrArg (fun z => z.fn sign) h).symm⟩

private theorem coefAdd_fn {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (u v : CoefTail C D p π) :
    (u.add v).fn = fun sign => liftedAdd (u.fn sign) (v.fn sign) := rfl

private theorem coefAdd_rep {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (u v : CoefTail C D p π) {sign : Bool} {t : Tag}
    {x : ComplexSpace (n + k)} (hu : Nonempty (RepresentativeAt (u.fn sign) t x))
    (hv : Nonempty (RepresentativeAt (v.fn sign) t x)) :
    Nonempty (RepresentativeAt ((u.add v).fn sign) t x) := by
  obtain ⟨ru⟩ := hu
  obtain ⟨rv⟩ := hv
  let R : AddRep (u.fn sign) (v.fn sign) :=
    { lift := t
      repF := ru.representative
      repG := rv.representative
      coherentF := ru.same_lift
      coherentG := rv.same_lift }
  exact ⟨(⟨R, ⟨ru.contains, rv.contains⟩, rfl⟩ :
      RepresentativeAt (liftedAdd (u.fn sign) (v.fn sign)) t x).cast
    (congrFun (coefAdd_fn u v) sign).symm⟩

private theorem coefSum_rep {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (xs : List (CoefTail C D p π))
    (h : ∀ y ∈ xs, ∀ (sign : Bool) (t : Tag) (x : ComplexSpace (n + k)),
      Nonempty (RepresentativeAt (y.fn sign) t x))
    (sign : Bool) (t : Tag) (x : ComplexSpace (n + k)) :
    Nonempty (RepresentativeAt ((CoefTail.sum xs).fn sign) t x) := by
  induction xs with
  | nil => exact coefZero_rep sign t x
  | cons y ys ih =>
    exact coefAdd_rep y (CoefTail.sum ys) (h y (List.mem_cons_self ..) sign t x)
      (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem sum_attach_map_nil {α : Type} {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π : Space p.val} {l : List α} (hl : l = [])
    (f : {x : α // x ∈ l} → CoefTail C D p π) :
    CoefTail.sum (l.attach.map f) = CoefTail.zero C D p π := by
  cases hl
  rfl

private theorem zero_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} : (TailSeries.zero C D i hi).RepComplete := by
  intro _a _ha sign t x
  exact coefZero_rep sign t x

private theorem add_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {x y : TailSeries C D i hi} (hx : x.RepComplete)
    (hy : y.RepComplete) : (x.add y).RepComplete := by
  intro a ha sign t z
  exact coefAdd_rep (x.coef a) (y.coef a)
    (hx a (fun h => ha (Or.inl h)) sign t z) (hy a (fun h => ha (Or.inr h)) sign t z)

private theorem listSum_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (xs : List (TailSeries C D i hi)) (h : ∀ s ∈ xs, s.RepComplete) :
    (TailSeries.listSum C D i hi xs).RepComplete := by
  induction xs with
  | nil => exact zero_repComplete
  | cons s xs ih =>
    exact add_repComplete (h s (List.mem_cons_self ..))
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem later_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (y : CoefTail C D ⟨i.val + 1, hi⟩ 0) :
    (TailSeries.later y).RepComplete := by
  intro a ha sign t x
  unfold TailSeries.later at ha
  have h0 : a ≠ 0 := ha
  simp only [TailSeries.later, h0, ↓reduceDIte]
  exact coefZero_rep sign t x

private theorem constant_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (c : ℂ) : (TailSeries.constant C D i hi c).RepComplete :=
  later_repComplete (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 c)

private theorem scale_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (c : ℂ) (x : TailSeries C D i hi) :
    (TailSeries.scale c x).RepComplete := by
  intro a ha sign t z
  unfold TailSeries.scale at ha
  simp only [TailSeries.scale, ha, ↓reduceDIte]
  exact coefZero_rep sign t z

private theorem posPart_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {x : TailSeries C D i hi} (hx : x.RepComplete) :
    x.posPart.RepComplete := by
  intro a ha sign t z
  by_cases h0 : a = 0
  · simp only [TailSeries.posPart, h0, ↓reduceIte]
    exact coefZero_rep sign t z
  · have hxa : a ∉ x.support := by
      intro hmem
      exact ha (Set.mem_sdiff_of_mem hmem (by simpa [Set.mem_singleton_iff] using h0))
    simp only [TailSeries.posPart, h0, ↓reduceIte]
    exact hx a hxa sign t z

private theorem euler_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (x : TailSeries C D i hi) : x.euler.RepComplete := by
  intro a ha sign t z
  unfold TailSeries.euler at ha
  simp only [TailSeries.euler, ha, ↓reduceDIte]
  exact coefZero_rep sign t z

/-- Outside the product support there are no pairs, so the coefficient is the empty sum. -/
private theorem mul_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (x y : TailSeries C D i hi) (pay : x.ProductControl y) :
    (x.mul y pay).RepComplete := by
  intro a ha sign t z
  have hempty : TailSeries.pairs x y a = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro q hq
    simp only [TailSeries.pairs, Set.mem_ofPred_eq] at hq
    exact ha (Set.mem_image2.mpr ⟨q.1, hq.1, q.2, hq.2.1, hq.2.2⟩)
  have hl : (TailSeries.pairs_finite x y a).toFinset.toList = [] := by
    rw [(Set.Finite.toFinset_eq_empty (h := TailSeries.pairs_finite x y a)).mpr hempty]
    exact Finset.toList_empty
  have hcoef : (x.mul y pay).coef a =
      CoefTail.zero C D ⟨i.val + 1, hi⟩ (childPrefix i a) := by
    unfold TailSeries.mul
    exact sum_attach_map_nil hl _
  exact rep_cast_coef hcoef (coefZero_rep sign t z)

private theorem pow_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (x : TailSeries C D i hi) (n : ℕ) (pay : x.PowerControl n) :
    (x.pow n pay).RepComplete := by
  cases n with
  | zero =>
    simp only [TailSeries.pow, TailSeries.powerConstruction]
    exact constant_repComplete 1
  | succ _ =>
    rw [TailSeries.pow_succ]
    exact mul_repComplete _ _ _

private theorem locSum_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {s : ℕ → TailSeries C D i hi} {δ : ℝ} {hδ : 0 < δ}
    {hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a} (hc : ∀ n, (s n).RepComplete) :
    (TailSeries.locSum s δ hδ hs).RepComplete := by
  intro a ha sign t x
  have hmem : ∀ y ∈ (List.range (⌊a / δ⌋₊ + 1)).map fun n => (s n).coef a,
      ∀ sign t x, Nonempty (RepresentativeAt (y.fn sign) t x) := by
    intro y hy sign t x
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hy
    exact hc n a (fun h => ha (Set.mem_iUnion.mpr ⟨n, h⟩)) sign t x
  simpa only [TailSeries.locSum] using coefSum_rep _ hmem sign t x

private theorem geom_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {x : TailSeries C D i hi} (hx : x.Positive)
    (pay : ∀ n, x.PowerControl n) : (x.geom hx pay).RepComplete := by
  simpa only [TailSeries.geom] using locSum_repComplete (fun n => pow_repComplete x n (pay n))

private theorem exp_repComplete {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {x : TailSeries C D i hi} (hx : x.Positive)
    (pay : ∀ n, x.PowerControl n) : (x.exp hx pay).RepComplete := by
  simpa only [TailSeries.exp] using
    locSum_repComplete (fun n => scale_repComplete ((n.factorial : ℂ)⁻¹) (x.pow n (pay n)))

private theorem backgroundSeries_repComplete {C : PacketCore Tag F n b} {D : PacketData C}
    {i : Fin m} {hi : i.val + 1 < m} (l : Fin m) :
    (backgroundSeries C D i hi l).RepComplete := by
  intro a ha sign t z
  unfold backgroundSeries at ha
  simp only [backgroundSeries, ha, ↓reduceIte]
  exact coefZero_rep sign t z

private theorem derivativeSeries_repComplete {C : PacketCore Tag F n b} {D : PacketData C}
    {i : Fin m} {hi : i.val + 1 < m} (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
      SymbolTail C D q slot')
    (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) : (derivativeSeries C D i hi slot σ hsource l).RepComplete := by
  intro a ha sign t z
  unfold derivativeSeries at ha
  simp only [derivativeSeries, ha, ↓reduceIte]
  exact coefZero_rep sign t z

private theorem rateIncrement_repComplete {C : PacketCore Tag F n b} {D : PacketData C}
    {i : Fin m} {hi : i.val + 1 < m} (Z : Fin m → TailSeries C D i hi)
    (hZ : ∀ q, (Z q).RepComplete) (l : Fin m) :
    (rateIncrement C D i hi Z l).RepComplete := by
  unfold rateIncrement
  refine add_repComplete ?_ (posPart_repComplete (backgroundSeries_repComplete l))
  refine listSum_repComplete _ ?_
  intro s hs
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
  have _hpos : (Z q).posPart.RepComplete := posPart_repComplete (hZ q)
  exact scale_repComplete (F.coefficient l q : ℂ) (Z q).posPart

private theorem stageZ_repComplete {C : PacketCore Tag F n b} {D : PacketData C}
    {i : Fin m} {hi : i.val + 1 < m} (d : ℕ) (l : Fin m) :
    (stageZ C D i hi d l).RepComplete := by
  cases d with
  | zero =>
    simp only [stageZ, scaleDescent]
    exact zero_repComplete
  | succ _ =>
    by_cases h : i ≤ l ∧ l ∉ Set.range F.freeNode
    · simp only [stageZ, scaleDescent, dif_pos h]
      apply mul_repComplete
    · simp only [stageZ, scaleDescent, h, ↓reduceDIte]
      exact zero_repComplete

private theorem stageAB_repComplete {C : PacketCore Tag F n b} {D : PacketData C}
    {i : Fin m} {hi : i.val + 1 < m} (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
      SymbolTail C D q slot')
    (hsource : LaterSlotSources C D i hi slot σ)
    (d : ℕ) (l : Fin m) :
    (stageAB C D i hi slot σ hsource d l).1.RepComplete ∧
      (stageAB C D i hi slot σ hsource d l).2.RepComplete := by
  cases d with
  | zero =>
    simp only [stageAB, affineDescent]
    exact ⟨zero_repComplete, zero_repComplete⟩
  | succ _ =>
    by_cases h : l ∈ Set.range F.freeNode
    · simp only [stageAB, affineDescent, h, ↓reduceIte]
      exact ⟨constant_repComplete _, zero_repComplete⟩
    · simp only [stageAB, affineDescent, h, ↓reduceIte]
      exact ⟨mul_repComplete _ _ _, mul_repComplete _ _ _⟩

/-- The background, derivative, scale and stage series of an owning symbol are complete in
representatives. -/
theorem symbolSeries_repComplete (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
      SymbolTail C D q slot')
    (hsource : LaterSlotSources C D i hi slot σ) :
    (∀ l, (backgroundSeries C D i hi l).RepComplete) ∧
    (∀ l, (derivativeSeries C D i hi slot σ hsource l).RepComplete) ∧
    (∀ d l, (stageZ C D i hi d l).RepComplete) ∧
    (∀ (Z : Fin m → TailSeries C D i hi), (∀ q, (Z q).RepComplete) → ∀ l,
      (rateIncrement C D i hi Z l).RepComplete) ∧
    (∀ d l, (stageAB C D i hi slot σ hsource d l).1.RepComplete ∧
      (stageAB C D i hi slot σ hsource d l).2.RepComplete) ∧
    (symbolSeries C D i hi slot σ hsource).RepComplete := by
  refine ⟨fun l => backgroundSeries_repComplete l,
    fun l => derivativeSeries_repComplete slot σ hsource l,
    fun d l => stageZ_repComplete d l,
    fun Z hZ l => rateIncrement_repComplete Z hZ l,
    fun d l => stageAB_repComplete slot σ hsource d l, ?_⟩
  unfold symbolSeries symbolDescent
  exact scale_repComplete (-1) _

end Hilbert16.OwningSymbols
