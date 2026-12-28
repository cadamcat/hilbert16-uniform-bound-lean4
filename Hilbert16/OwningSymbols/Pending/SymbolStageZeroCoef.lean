import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RateIncrementSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ScaleSeriesSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesExponential
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.ScaleTailProduction
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Order-zero coefficients of the stage scales and backgrounds

Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Set Filter
open scoped Topology
open Classical

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem repValue_overlap {d : ℕ} (f : LiftedFunction Tag d) (t : Tag)
    (x : ComplexSpace d) (r s : RepresentativeAt f t x) :
    f.value r.representative =ᶠ[nhds x] f.value s.representative := by
  filter_upwards [((f.domain_open r.representative).inter
      (f.domain_open s.representative)).mem_nhds ⟨r.contains, s.contains⟩] with y hy
  exact f.overlap r.representative s.representative (r.same_lift.trans s.same_lift.symm) hy

private theorem repValue_of_representative {d : ℕ} (f : LiftedFunction Tag d) (t : Tag)
    (x : ComplexSpace d) (r : RepresentativeAt f t x) :
    repValue f t x =ᶠ[nhds x] f.value r.representative := by
  have hne : Nonempty (RepresentativeAt f t x) := ⟨r⟩
  unfold repValue
  rw [dif_pos hne]
  exact repValue_overlap f t x hne.some r

private theorem repValue_const {d : ℕ} (c : ℂ) (t : Tag) (x : ComplexSpace d) :
    repValue (liftedConstant Tag d c) t x = fun _ => c := by
  have r : RepresentativeAt (liftedConstant Tag d c) t x :=
    { representative := t
      contains := Set.mem_univ x
      same_lift := rfl }
  unfold repValue
  rw [dif_pos ⟨r⟩]
  rfl

private theorem coef_add_fn {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (u v : CoefTail C D p π) (sign : Bool) :
    (u.add v).fn sign = liftedAdd (u.fn sign) (v.fn sign) := rfl

private theorem coef_mul_fn {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} (u : CoefTail C D p π) (v : CoefTail C D p π')
    (hπ : ∀ j, 0 ≤ π j) (hπ' : ∀ j, 0 ≤ π' j)
    (control : IndependentDerivatives.TailProductControl u.tail v.tail) (sign : Bool) :
    (u.mul v hπ hπ' control).fn sign = liftedMul (u.fn sign) (v.fn sign) := rfl

private theorem coef_zero_fn {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    (π : Space p.val) (sign : Bool) :
    (CoefTail.zero C D p π).fn sign = liftedConstant Tag (n + k) 0 := rfl

private theorem sum_singleton_fn {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (u : CoefTail C D p π) (sign : Bool) :
    (CoefTail.sum [u]).fn sign =
      liftedAdd (u.fn sign) (liftedConstant Tag (n + k) 0) := by
  simp only [CoefTail.sum, List.foldr_cons, List.foldr_nil]
  rw [coef_add_fn, coef_zero_fn]

/-- The constant `1`, as the order-zero term `1/0! · 1` of an exponential, plus the
zero tail that a one-term coefficient sum adds. -/
private abbrev oneNest : LiftedFunction Tag (n + k) :=
  liftedAdd
    (liftedMul (liftedConstant Tag (n + k) 1) (liftedConstant Tag (n + k) 1))
    (liftedConstant Tag (n + k) 0)

private theorem sum_attach_one_fn {C : PacketCore Tag F n b} {D : PacketData C}
    {α : Type} {p : Fin m} {π : Space p.val} (l : List α)
    (f : {q // q ∈ l} → CoefTail C D p π) (target : LiftedFunction Tag (n + k))
    (hlen : l.length = 1) (sign : Bool) (hfn : ∀ q, (f q).fn sign = target) :
    (CoefTail.sum (l.attach.map f)).fn sign =
      liftedAdd target (liftedConstant Tag (n + k) 0) := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  subst ha
  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.map_map,
    CoefTail.sum, List.foldr_cons, List.foldr_nil, coef_add_fn, coef_zero_fn]
  exact congrArg (fun g => liftedAdd g (liftedConstant Tag (n + k) 0)) (hfn _)

private theorem constant_coef_zero_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (c : ℂ) (sign : Bool) :
    ((TailSeries.constant C D i hi c).coef 0).fn sign =
      liftedConstant Tag (n + k) c := by
  unfold TailSeries.constant TailSeries.later
  dsimp only
  rw [dite_eq_left rfl, CoefTail.cast_fn]
  rfl

private theorem scale_coef_zero_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (c : ℂ) (y : TailSeries C D i hi)
    (hy : (0 : ℝ) ∈ y.support) (sign : Bool) :
    ((TailSeries.scale c y).coef 0).fn sign =
      liftedMul (liftedConstant Tag (n + k) c) ((y.coef 0).fn sign) := by
  unfold TailSeries.scale
  dsimp only
  rw [dite_eq_left hy, CoefTail.cast_fn]
  rfl

private theorem exp_zero_mem_support (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (y : TailSeries C D i hi) (hy : y.Positive)
    (pay : ∀ n, y.PowerControl n) :
    (0 : ℝ) ∈ (TailSeries.exp y hy pay).support := by
  refine Set.mem_iUnion.mpr ⟨0, ?_⟩
  exact Set.mem_singleton 0

private theorem exp_coef_zero_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (y : TailSeries C D i hi) (hy : y.Positive)
    (pay : ∀ n, y.PowerControl n)
    (sign : Bool) :
    ((TailSeries.exp y hy pay).coef 0).fn sign = oneNest := by
  have hfloor : ⌊(0 : ℝ) / (y.exists_lower hy).choose⌋₊ = 0 := by
    rw [zero_div]
    exact Nat.floor_zero
  change (CoefTail.sum
      ((List.range (⌊(0 : ℝ) / (y.exists_lower hy).choose⌋₊ + 1)).map fun n =>
        (TailSeries.scale ((n.factorial : ℂ)⁻¹) (TailSeries.pow y n (pay n))).coef 0)).fn sign =
    oneNest
  have hrange : List.range (⌊(0 : ℝ) / (y.exists_lower hy).choose⌋₊ + 1) = [0] := by
    rw [hfloor]
    change List.range 1 = [0]
    exact List.range_one
  rw [hrange, List.map_singleton]
  simp only [CoefTail.sum, List.foldr_cons, List.foldr_nil, coef_add_fn, coef_zero_fn]
  have hpow : (0 : ℝ) ∈ (TailSeries.pow y 0 (pay 0)).support := Set.mem_singleton 0
  rw [scale_coef_zero_fn C D i hi _ _ hpow sign]
  rw [show TailSeries.pow y 0 (pay 0) = TailSeries.constant C D i hi 1 from rfl]
  rw [constant_coef_zero_fn C D i hi 1 sign, Nat.factorial_zero, Nat.cast_one, inv_one]

private theorem scale_exp_pairs (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (y : TailSeries C D i hi) (hy : y.Positive)
    (pay : ∀ n, y.PowerControl n)
    (l : Fin m) (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode) :
    TailSeries.pairs (scaleSeries C D i hi l hl hdep) (TailSeries.exp y hy pay) 0 =
      {(0, 0)} := by
  ext q
  simp only [TailSeries.pairs, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, _, hadd⟩
    have h1' : q.1 = 0 := by
      have hsup : (scaleSeries C D i hi l hl hdep).support = {0} := rfl
      rw [hsup, Set.mem_singleton_iff] at h1
      exact h1
    have h2' : q.2 = 0 := by
      rw [h1', zero_add] at hadd
      exact hadd
    exact Prod.ext h1' h2'
  · intro hq
    rw [hq]
    refine ⟨?_, exp_zero_mem_support C D i hi y hy pay, zero_add 0⟩
    have hsup : (scaleSeries C D i hi l hl hdep).support = {0} := rfl
    rw [hsup]
    exact Set.mem_singleton 0

private theorem scaleSeries_coef_zero_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l)
    (hdep : l ∉ Set.range F.freeNode) (sign : Bool) :
    ((scaleSeries C D i hi l hl hdep).coef 0).fn sign =
      bandScale C sign ⟨i.val + 1, hi⟩ l := by
  unfold scaleSeries TailSeries.later
  dsimp only
  rw [dite_eq_left rfl, CoefTail.cast_fn]

private theorem mul_coef_zero_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (x y : TailSeries C D i hi)
    (control : x.ProductControl y) (hpairs : TailSeries.pairs x y 0 = {(0, 0)}) (sign : Bool) :
    ((TailSeries.mul x y control).coef 0).fn sign =
      liftedAdd (liftedMul ((x.coef 0).fn sign) ((y.coef 0).fn sign))
        (liftedConstant Tag (n + k) 0) := by
  unfold TailSeries.mul
  dsimp only
  refine sum_attach_one_fn _ _ (liftedMul ((x.coef 0).fn sign) ((y.coef 0).fn sign)) ?_ sign ?_
  · rw [Finset.length_toList]
    apply le_antisymm
    · rw [Finset.card_le_one]
      intro a ha b hb
      have ha' : a ∈ TailSeries.pairs x y 0 := (Set.Finite.mem_toFinset _).mp ha
      have hb' : b ∈ TailSeries.pairs x y 0 := (Set.Finite.mem_toFinset _).mp hb
      rw [hpairs, Set.mem_singleton_iff] at ha' hb'
      rw [ha', hb']
    · rw [Finset.one_le_card]
      refine ⟨(0, 0), ?_⟩
      rw [Set.Finite.mem_toFinset, hpairs]
      exact Set.mem_singleton 0
  · intro q
    rw [CoefTail.cast_fn, coef_mul_fn]
    have hq0 : q.1 = (0, 0) := by
      have hmem : q.1 ∈ TailSeries.pairs x y 0 :=
        (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp q.2)
      exact Set.mem_singleton_iff.mp (hpairs ▸ hmem)
    rw [hq0]

/-- The order-zero coefficient of `Z_{l,i+1} · exp(positive)`: the later scale,
times the constant `1`, plus the zero tail of the one-term sum. -/
private abbrev stageZeroTarget (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (sign : Bool) (l : Fin m) : LiftedFunction Tag (n + k) :=
  liftedAdd (liftedMul (bandScale C sign ⟨i.val + 1, hi⟩ l) oneNest)
    (liftedConstant Tag (n + k) 0)

private theorem stageTarget_value (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (sign : Bool) (l : Fin m)
    (R : (stageZeroTarget C i hi sign l).Representative) (y : ComplexSpace (n + k)) :
    (stageZeroTarget C i hi sign l).value R y =
      (bandScale C sign ⟨i.val + 1, hi⟩ l).value R.repF.repF y := by
  dsimp only [stageZeroTarget, oneNest, liftedAdd, liftedMul, liftedConstant]
  simp only [one_mul, mul_one, add_zero]

private theorem stageTarget_nonempty (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (sign : Bool) (l : Fin m) (t : Tag) (x : ComplexSpace (n + k))
    (rZ : RepresentativeAt (bandScale C sign ⟨i.val + 1, hi⟩ l) t x) :
    Nonempty (RepresentativeAt (stageZeroTarget C i hi sign l) t x) := by
  let c1 := liftedConstant Tag (n + k) (1 : ℂ)
  let c0 := liftedConstant Tag (n + k) (0 : ℂ)
  let r1 : RepresentativeAt c1 t x :=
    { representative := t, contains := Set.mem_univ x, same_lift := rfl }
  let r0 : RepresentativeAt c0 t x :=
    { representative := t, contains := Set.mem_univ x, same_lift := rfl }
  let r11 : RepresentativeAt (liftedMul c1 c1) t x :=
    { representative :=
        { lift := t, repF := r1.representative, repG := r1.representative,
          coherentF := r1.same_lift, coherentG := r1.same_lift }
      contains := ⟨r1.contains, r1.contains⟩
      same_lift := rfl }
  let rOne : RepresentativeAt oneNest t x :=
    { representative :=
        { lift := t, repF := r11.representative, repG := r0.representative,
          coherentF := r11.same_lift, coherentG := r0.same_lift }
      contains := ⟨r11.contains, r0.contains⟩
      same_lift := rfl }
  let rMul : RepresentativeAt
      (liftedMul (bandScale C sign ⟨i.val + 1, hi⟩ l) oneNest) t x :=
    { representative :=
        { lift := t, repF := rZ.representative, repG := rOne.representative,
          coherentF := rZ.same_lift, coherentG := rOne.same_lift }
      contains := ⟨rZ.contains, rOne.contains⟩
      same_lift := rfl }
  let rStage : RepresentativeAt (stageZeroTarget C i hi sign l) t x :=
    { representative :=
        { lift := t, repF := rMul.representative, repG := r0.representative,
          coherentF := rMul.same_lift, coherentG := r0.same_lift }
      contains := ⟨rMul.contains, r0.contains⟩
      same_lift := rfl }
  exact ⟨rStage⟩

private theorem stageTarget_repValue (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (sign : Bool) (l : Fin m) (t : Tag) (x : ComplexSpace (n + k))
    (rZ : RepresentativeAt (bandScale C sign ⟨i.val + 1, hi⟩ l) t x) :
    repValue (stageZeroTarget C i hi sign l) t x =ᶠ[nhds x]
      repValue (bandScale C sign ⟨i.val + 1, hi⟩ l) t x := by
  have hne := stageTarget_nonempty C i hi sign l t x rZ
  unfold repValue
  rw [dif_pos hne]
  let S : RepresentativeAt (stageZeroTarget C i hi sign l) t x := hne.some
  let room : RepresentativeAt (bandScale C sign ⟨i.val + 1, hi⟩ l) t x :=
    { representative := S.representative.repF.repF
      contains := by
        dsimp only [stageZeroTarget, oneNest, liftedAdd, liftedMul, liftedConstant] at S
        exact S.contains.1.1
      same_lift := by
        dsimp only [stageZeroTarget, oneNest, liftedAdd, liftedMul, liftedConstant] at S
        exact S.representative.repF.coherentF.trans
          (S.representative.coherentF.trans S.same_lift) }
  have hval : (stageZeroTarget C i hi sign l).value S.representative =
      (bandScale C sign ⟨i.val + 1, hi⟩ l).value room.representative := by
    funext y
    exact stageTarget_value C i hi sign l S.representative y
  exact ((EventuallyEq.of_eq hval).trans (repValue_overlap _ t x room rZ)).trans
    (repValue_of_representative _ t x rZ).symm

private theorem child_zero_prefix (i : Fin m) (hi : i.val + 1 < m) :
    PacketLabel.child i (0 : Space i.val) 0 =
      (⟨(⟨i.val + 1, hi⟩ : Fin m).castSucc, (0 : Space (i.val + 1))⟩ : PacketLabel m) := by
  have coordinates : Fin.snoc (0 : Space i.val) (0 : ℝ) = (0 : Space (i.val + 1)) := by
    funext t
    refine Fin.lastCases ?_ ?_ t
    · simp [Fin.snoc_last]
    · intro j
      simp [Fin.snoc_castSucc]
  exact congrArg (fun α : Space (i.val + 1) =>
    (⟨(⟨i.val + 1, hi⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) coordinates

private theorem background_coef_zero_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (sign : Bool)
    (h0 : (0 : ℝ) ∈ (backgroundSeries C D i hi l).support) :
    ((backgroundSeries C D i hi l).coef 0).fn sign =
      C.background sign ⟨i.val + 1, hi⟩ l := by
  dsimp only [backgroundSeries]
  have hmem : (0 : ℝ) ∈ (C.backgroundAtlas l).tree.children true i 0 ∪
      (C.backgroundAtlas l).tree.children false i 0 := h0
  rw [ite_eq_left hmem]
  have hfn : (backgroundCoef C D i hi l 0).fn sign =
      (C.backgroundAtlas l).raw sign ⟨(nextBand i hi).castSucc, childPrefix i 0⟩ := rfl
  rw [hfn, childPrefix_zero i]
  exact (C.background_raw_identity sign ⟨i.val + 1, hi⟩ l).symm

private theorem background_coef_zero_absent_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (sign : Bool)
    (h0 : (0 : ℝ) ∉ (backgroundSeries C D i hi l).support) :
    ((backgroundSeries C D i hi l).coef 0).fn sign = liftedConstant Tag (n + k) 0 := by
  dsimp only [backgroundSeries]
  have hmem : (0 : ℝ) ∉ (C.backgroundAtlas l).tree.children true i 0 ∪
      (C.backgroundAtlas l).tree.children false i 0 := h0
  rw [ite_eq_right hmem]
  rfl

private theorem background_absent_zero (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (sign : Bool)
    (h0 : (0 : ℝ) ∉ (backgroundSeries C D i hi l).support) :
    ∀ r : (C.background sign ⟨i.val + 1, hi⟩ l).Representative,
      ∀ y ∈ (C.background sign ⟨i.val + 1, hi⟩ l).domain r,
        (C.background sign ⟨i.val + 1, hi⟩ l).value r y = 0 := by
  have habsent : (0 : ℝ) ∉ (C.backgroundAtlas l).tree.children sign i 0 := by
    intro hchild
    apply h0
    cases sign with
    | true => exact Set.mem_union_left _ hchild
    | false => exact Set.mem_union_right _ hchild
  have hbg : C.background sign ⟨i.val + 1, hi⟩ l =
      (C.backgroundAtlas l).raw sign (PacketLabel.child i (0 : Space i.val) 0) :=
    (C.background_raw_identity sign ⟨i.val + 1, hi⟩ l).trans
      (congrArg ((C.backgroundAtlas l).raw sign) (child_zero_prefix i hi).symm)
  exact hbg.symm ▸ (C.backgroundAtlas l).absent_raw sign i (0 : Space i.val) 0 habsent

/- Proof sketch. `stageZ (d+1) l = mul (scaleSeries l) (exp (rateIncrement ..))`; its coefficient at `0` is
the sum over the single pair `(0, 0)` of the product of the later scale coefficient
(`bandScale (i+1) l`) and the order-zero coefficient of the exponential series, which is
`scale (1/0!) (pow _ 0) = constant 1` at `0` (the other powers have positive order): the value
is `Z_{l,i+1} * (1 * 1) + 0`-type, i.e. `Z_{l,i+1}` near the point (unfold `CoefTail.sum`,
`CoefTail.mul`, `CoefTail.cast_fn`, `CoefTail.const`, representatives as `AddRep`s and
`LiftedFunction.overlap`). The background coefficient at `0` is the background atlas raw at the
child label `⟨i+1, snoc 0 0⟩ = ⟨i+1, 0⟩`, i.e. `C.background sign (i+1) l`
(`background_raw_identity`), or the zero tail when `0` is not a child of either sign, where the
raw at that label vanishes on its domains (`absent_raw`).
Tools: OwningSymbols/TailSeries.lean, TailAlgebra.lean, SymbolBand.lean, LiftedConstants.lean. -/
/-- Near a point with representatives at the lift `L`: the order-zero coefficient of the stage
scale of a dependent node `l ≥ i` is the later scale `Z_{l,i+1}`, and that of the background
series of `l` is the background `b_{l,i+1}`. -/
theorem symbolStage_zeroCoef (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (sign : Bool) (L : Tag) (x : ComplexSpace (n + k)) :
    (∀ d l (hl : i ≤ l) (hdep : l ∉ Set.range F.freeNode),
      Nonempty (RepresentativeAt (bandScale C sign ⟨i.val + 1, hi⟩ l) L x) →
      repValue (((stageZ C D i hi (d + 1) l).coef 0).fn sign) L x =ᶠ[nhds x]
        repValue (bandScale C sign ⟨i.val + 1, hi⟩ l) L x) ∧
    (∀ l, Nonempty (RepresentativeAt (C.background sign ⟨i.val + 1, hi⟩ l) L x) →
      repValue (((backgroundSeries C D i hi l).coef 0).fn sign) L x =ᶠ[nhds x]
        repValue (C.background sign ⟨i.val + 1, hi⟩ l) L x) := by
  constructor
  · intro d l hl hdep hZ
    obtain ⟨rZ⟩ := hZ
    have hfn : ((stageZ C D i hi (d + 1) l).coef 0).fn sign =
        stageZeroTarget C i hi sign l := by
      let Z := stageZ C D i hi d
      let y := rateIncrement C D i hi Z l
      have hy : y.Positive := rateIncrement_positive C D i hi Z l
      have src : IndependentDerivatives.TailSeriesSourceControls y :=
        IndependentDerivatives.rateIncrement_source_controls C D i hi Z
          (fun q => (scaleDescent C D i hi (laterScaleInput C D i hi) d q).property) l
      have pay : ∀ n, y.PowerControl n := IndependentDerivatives.seriesPowerControl src
      have control : (scaleSeries C D i hi l hl hdep).ProductControl (y.exp hy pay) :=
        IndependentDerivatives.seriesProductControl
          (IndependentDerivatives.scaleSeries_source_controls C D i hi l hl hdep)
          (IndependentDerivatives.tailSeriesExp_source_controls y hy src)
      have eq : stageZ C D i hi (d + 1) l =
          (scaleSeries C D i hi l hl hdep).mul (y.exp hy pay) control := by
        simp only [stageZ, scaleDescent, dif_pos (show i ≤ l ∧ l ∉ Set.range F.freeNode from ⟨hl, hdep⟩)]
        rfl
      rw [eq, mul_coef_zero_fn C D i hi _ _ control
        (scale_exp_pairs C D i hi y hy pay l hl hdep) sign,
        scaleSeries_coef_zero_fn C D i hi l hl hdep sign, exp_coef_zero_fn C D i hi y hy pay sign]
    rw [hfn]
    exact stageTarget_repValue C i hi sign l L x rZ
  · intro l hbg
    by_cases h0 : (0 : ℝ) ∈ (backgroundSeries C D i hi l).support
    · rw [background_coef_zero_fn C D i hi l sign h0]
    · rw [background_coef_zero_absent_fn C D i hi l sign h0, repValue_const]
      obtain ⟨r⟩ := hbg
      refine ((repValue_of_representative _ L x r).trans ?_).symm
      filter_upwards [((C.background sign ⟨i.val + 1, hi⟩ l).domain_open
        r.representative).mem_nhds r.contains] with y hy
      exact background_absent_zero C D i hi l sign h0 r.representative y hy

end Hilbert16.OwningSymbols
