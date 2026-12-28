import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Tools.RetestGraftedSeries
import Hilbert16.CleanRoom.Tools.RetestIndependentLastExp
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestLastExp
import Hilbert16.CleanRoom.Tools.RetestLastExpArithmetic
import Hilbert16.CleanRoom.Tools.RetestLastExpCompare
import Hilbert16.CleanRoom.Tools.RetestLastExpMixed
import Hilbert16.CleanRoom.Tools.RetestLastExpZero
import Hilbert16.CleanRoom.Tools.RetestLeafTailMixed
import Hilbert16.CleanRoom.Tools.RetestSymbolBackground
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailZero
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedLastExp
/-! # Independent ambient background exponential coefficient retention -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.FlagSequences
open Hilbert16.RetestCompatibility.DerivativePassive
open private LeafSeries.coef LeafCoef.germ LeafCoef.exp LeafSeries.exp LeafSeries.posPart
  LeafSeries.posPart_positive LeafSeries.mulCoef lastBackgroundSeries lastExpSeries
  lastLeaf lastLeaf_self lastLeaf_ne expGerm
  from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  (i l : Fin E.m) (last : i.val+1 = E.m) (hi' : (p.node i).val+1 < D.m)
  (L' : PacketData C')

include last

/-- At the final old band a retained original exponent with the given
zero prefix is its unique leaf exponent. -/
private theorem lastLeaf_iff (μ : Retest.FlagExponent E.m) (a : ℝ) :
    (∀ q : Fin E.m, q.val < i.val → exponentCoordinates E.m μ q = 0) ∧
      exponentCoordinates E.m μ i = a ↔ μ = leafExponent i a := by
  constructor
  · rintro ⟨before,atRate⟩
    apply (exponentCoordinateEquiv E.m).symm.injective
    change exponentCoordinates E.m μ = exponentCoordinates E.m (leafExponent i a)
    simp only [leafExponent,exponentCoordinates_ofCoordinates]
    funext j
    by_cases h : j = i
    · subst j; rw [lastLeaf_self]; exact atRate
    · have lt : j.val < i.val := by have := j.isLt; have := Fin.val_ne_of_ne h; omega
      rw [lastLeaf_ne i a h]
      exact before j lt
  · intro eq
    subst μ
    simp only [leafExponent,exponentCoordinates_ofCoordinates,lastLeaf_self]
    exact ⟨fun q hq => lastLeaf_ne i a (Fin.ne_of_lt hq),trivial⟩

/-- At a final old band that has been followed by new nodes, every
retained current background coefficient is still a single ordinary
coefficient at its owning exponent. -/
theorem independentLastBackground_mixed
    (background : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) (sign : Bool) :
    LeafTailRetained (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (lastBackgroundSeries C i l sign)
      (backgroundSeries C' L' (p.node i) hi' (p.node l)) := by
  classical
  intro a
  unfold TailSeries.hahnCoefficient
  rw [backgroundSeries_coef_array,lastBackground_germ]
  apply HahnSeries.ext
  funext ν
  change ((backgroundCoef C' L' (p.node i) hi' (p.node l) a).tail.atlas.tree.array sign).coeff ν =
    (HahnSeries.single (leafExponent (p.node i) a) ((ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)
      (((C.backgroundAtlas l).tree.array sign).coeff (leafExponent i a)))).coeff ν
  rw [backgroundCoef_coeff,HahnSeries.coeff_single]
  have raise : raiseExponent p.node (leafExponent i a) = leafExponent (p.node i) a :=
    p.raiseExponent_lastLeaf i a
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    have ex : exponentCoordinates D.m (raiseExponent p.node μ) (p.node i) = exponentCoordinates E.m μ i := by
      simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old]
    have cond : ((∀ q : Fin D.m, q.val < (p.node i).val → exponentCoordinates D.m (raiseExponent p.node μ) q = 0) ∧
          exponentCoordinates D.m (raiseExponent p.node μ) (p.node i) = a) ↔ μ = leafExponent i a :=
      (and_congr (p.exponent_prefix_zero i μ) (by rw [ex])).trans (lastLeaf_iff i last μ a)
    have eq : raiseExponent p.node μ = leafExponent (p.node i) a ↔ μ = leafExponent i a := by
      rw [← raise]
      exact (raiseExponent_strictMono p.node).injective.eq_iff
    by_cases h : μ = leafExponent i a
    · rw [if_pos (cond.mpr h),if_pos (eq.mpr h)]
      subst μ
      have read := congrArg (fun z => z.coeff (raiseExponent p.node (leafExponent i a))) (background sign)
      rw [p.independentReindex_retained π base] at read
      exact read
    · rw [if_neg (mt cond.mp h),if_neg (mt eq.mp h)]
  · rw [if_neg (fun eq : ν = leafExponent (p.node i) a => kept ⟨leafExponent i a,raise.trans eq.symm⟩)]
    split_ifs with h
    · have read := congrArg (fun z => z.coeff ν) (background sign)
      rw [p.independentReindex_new π base _ kept] at read
      exact read
    · rfl

/-- All strictly later new bands after the image of the final old band
have only the ordinary exponential coefficient. -/
theorem independentLastBackground_later_exp_constant
    (background : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) (sign : Bool) :
    ((retainedExpCoef C' L' (nextBand (p.node i) hi') (Nat.succ_pos _) (p.node l)).tail.atlas.tree.array sign).toHahnSeries =
      HahnSeries.single 0 ((ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (expGerm (((C.backgroundAtlas l).tree.array sign).coeff 0))) := by
  rw [retainedExpCoef_constant L' (nextBand (p.node i) hi') (p.node l) (Nat.succ_pos _) sign]
  · have read := congrArg (fun z => z.coeff (raiseExponent p.node 0)) (background sign)
    rw [p.independentReindex_retained π base,show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero] at read
    change ((C'.backgroundAtlas (p.node l)).tree.array sign).coeff 0 =
      (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (((C.backgroundAtlas l).tree.array sign).coeff 0) at read
    rw [read]
    congr 1
    exact (expGerm_pullback π base _).symm
  · intro ν hn before
    by_cases kept : ν ∈ range (raiseExponent p.node)
    · obtain ⟨μ,rfl⟩ := kept
      have zero : exponentCoordinates E.m μ = 0 := by
        funext q
        have lt : (p.node q).val < (nextBand (p.node i) hi').val := by
          have le : q ≤ i := Fin.le_iff_val_le_val.mpr (by have := q.isLt; omega)
          exact Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (p.node.monotone le))
        have read := before (p.node q) lt
        simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old,Pi.zero_apply] using read
      have eq : μ = 0 := by rw [← exponentOfCoordinates_coordinates E.m μ,zero,exponentOfCoordinates_zero]
      subst μ
      exact (hn (raiseExponentAdd p.node).map_zero).elim
    · have read := congrArg (fun z => z.coeff ν) (background sign)
      rwa [p.independentReindex_new π base _ kept] at read

/-- The selected exponential band coefficients compare when the old
band is terminal and all additional later nodes are inserted. -/
theorem independentLastExp_mixed_coefficients
    (background : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) (sign : Bool) :
    let next := retainedExpCoef C' L' (nextBand (p.node i) hi') (Nat.succ_pos _) (p.node l)
    let control := expBackgroundProductControl_of_source C' L' (p.node i) hi' (p.node l) next
      (retainedExpCoef_sources C' L' (nextBand (p.node i) hi') (Nat.succ_pos _) (p.node l))
    LeafTailRetained (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (lastExpSeries C i l sign)
      (retainedExpSeries C' L' (p.node i) hi' (p.node l) next control) := by
  intro next control a
  have bg := p.independentLastBackground_mixed π base i l last hi' L' background sign
  have constants (z : ℂ) : (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (ComplexOrdinaryGerm.ofFun (fun _ : Space (E.n+r) => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space (D.n+r) => z) analyticAt_const := rfl
  have power := bg.posPart.exp constants (LeafSeries.posPart_positive _) (TailSeries.posPart_positive _)
    (expBackgroundPowerControl C' L' (p.node i) hi' (p.node l))
  change (TailSeries.mul (TailSeries.later next)
    (TailSeries.exp (backgroundSeries C' L' (p.node i) hi' (p.node l)).posPart (TailSeries.posPart_positive _)
      (expBackgroundPowerControl C' L' (p.node i) hi' (p.node l))) control).hahnCoefficient a sign = _
  rw [TailSeries.hahnCoefficient_mul_later,p.independentLastBackground_later_exp_constant π base i l last hi' L' background sign,power a]
  unfold lastExpSeries
  rw [leafMulCoef_germ]
  have z : lastLeaf i 0 = 0 := by
    funext j
    by_cases hj : j = i
    · subst j; exact lastLeaf_self i 0
    · exact lastLeaf_ne i 0 hj
  change HahnSeries.single 0 _ * _ = leafEmbed (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (p.node i) a
    (expGerm (leafGermAt (lastBackgroundSeries C i l sign) 0) * _)
  rw [lastBackground_germ,z,exponentOfCoordinates_zero]
  rw [← leafExponent_zero (p.node i)]
  change leafEmbed (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (p.node i) 0 (expGerm (((C.backgroundAtlas l).tree.array sign).coeff 0)) * _ = _
  rw [leafEmbed_mul,zero_add]

include hi'

/-- The full selected array also commutes in the mixed terminal case,
by grafting the single-exponent retained coefficients. -/
theorem independentRetainedExpCoef_last_mixed (L : PacketData C) (pos : 0 < i.val) (pos' : 0 < (p.node i).val)
    (background : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) (sign : Bool) :
    ((retainedExpCoef C' L' (p.node i) pos' (p.node l)).tail.atlas.tree.array sign).toHahnSeries =
      p.independentReindexSeries π base (((retainedExpCoef C L i pos l).tail.atlas.tree.array sign).toHahnSeries) := by
  classical
  have leafEq (j : Fin D.m) (ν : Retest.FlagExponent D.m) :
      ν = leafExponent j (exponentCoordinates D.m ν j) ↔
        ∀ q : Fin D.m, q ≠ j → exponentCoordinates D.m ν q = 0 := by
    constructor
    · intro h q ne
      conv_lhs => rw [h]
      simp only [leafExponent,exponentCoordinates_ofCoordinates,lastLeaf_ne j _ ne]
    · intro h
      apply (exponentCoordinateEquiv D.m).symm.injective
      change exponentCoordinates D.m ν = exponentCoordinates D.m (leafExponent j (exponentCoordinates D.m ν j))
      simp only [leafExponent,exponentCoordinates_ofCoordinates]
      funext q
      by_cases eq : q = j
      · subst q; rw [lastLeaf_self]
      · rw [lastLeaf_ne j _ eq]
        exact h q eq
  have newCoeff (ν : Retest.FlagExponent D.m) :
      ((retainedExpCoef C' L' (p.node i) pos' (p.node l)).tail.atlas.tree.array sign).coeff ν =
        if ∀ q : Fin D.m, q ≠ p.node i → exponentCoordinates D.m ν q = 0 then
          (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (lastExpCoefficient C i l sign (exponentCoordinates D.m ν (p.node i))) else 0 := by
    rw [retainedExpCoef_step C' L' (p.node i) pos' hi' (p.node l) sign]
    have read := congrArg (fun z => z.coeff ν) ((p.independentLastExp_mixed_coefficients π base i l last hi' L' background sign)
      (exponentCoordinates D.m ν (p.node i)))
    change (( _ : Retest.CoefficientArray D.m (ComplexOrdinaryGerm (Fin.append D.b u)))).coeff ν =
      (HahnSeries.single (leafExponent (p.node i) (exponentCoordinates D.m ν (p.node i)))
        ((ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (lastExpCoefficient C i l sign (exponentCoordinates D.m ν (p.node i))))).coeff ν at read
    rw [read,HahnSeries.coeff_single]
    by_cases h : ∀ q : Fin D.m, q ≠ p.node i → exponentCoordinates D.m ν q = 0
    · have before : ∀ q : Fin D.m, q.val < (p.node i).val → exponentCoordinates D.m ν q = 0 := fun q hq => h q (Fin.ne_of_lt hq)
      rw [if_pos h,if_pos ((leafEq (p.node i) ν).mpr h),if_pos before]
    · rw [if_neg h,if_neg (mt (leafEq (p.node i) ν).mp h)]
      split_ifs <;> rfl
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    rw [p.independentReindex_retained π base]
    change ((retainedExpCoef C' L' (p.node i) pos' (p.node l)).tail.atlas.tree.array sign).coeff (raiseExponent p.node μ) =
      (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (((retainedExpCoef C L i pos l).tail.atlas.tree.array sign).coeff μ)
    rw [newCoeff,retainedExpCoef_last C L i pos last l sign]
    have same : (∀ q : Fin D.m, q ≠ p.node i → exponentCoordinates D.m (raiseExponent p.node μ) q = 0) ↔
        (∀ q : Fin E.m, q ≠ i → exponentCoordinates E.m μ q = 0) := by
      constructor
      · intro h q ne
        have read := h (p.node q) (fun eq => ne (p.node.injective eq))
        simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old] using read
      · intro h q ne
        by_cases hit : q ∈ range p.node
        · obtain ⟨j,rfl⟩ := hit
          simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old] using h j (fun eq => ne (congrArg p.node eq))
        · simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ hit]
    by_cases h : ∀ q : Fin E.m, q ≠ i → exponentCoordinates E.m μ q = 0
    · rw [if_pos h,if_pos (same.mpr h)]
      simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old]
    · rw [if_neg h,if_neg (mt same.mp h),map_zero]
  · rw [p.independentReindex_new π base _ kept]
    change ((retainedExpCoef C' L' (p.node i) pos' (p.node l)).tail.atlas.tree.array sign).coeff ν = 0
    rw [newCoeff]
    split_ifs with h
    · exact (kept (raiseExponent_of_supported p.node ν (fun j fresh => h j (fun eq => fresh ⟨i,eq.symm⟩)))).elim
    · rfl

#print axioms independentRetainedExpCoef_last_mixed

#print axioms independentLastBackground_mixed
#print axioms independentLastBackground_later_exp_constant
#print axioms independentLastExp_mixed_coefficients

end Hilbert16.CleanRoom.Retention
