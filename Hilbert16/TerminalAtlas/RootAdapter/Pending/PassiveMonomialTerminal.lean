import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.PassivePolynomialTerminal
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveSupport
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Terminal coefficients of the normalizing monomials and ordinary leaves

On a chart frame the backgrounds have the zero child only, so a displayed
monomial has one signed terminal coefficient, the unit at its exponent. The
insertion of unused nodes keeps this array, that of an ordinary germ and that
of a normalized product.
Source: `04-calculus.tex:185–209,245–285,315–354,1107–1137`, `11-counting.tex:870–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Set Hilbert16.Blueprint TaylorSeries BandExpansion

private theorem backgroundIncrement_of_zero_children {m d : ℕ} (K : BandChildren m d)
    (zero : ∀ l a, a ∈ K.kids l 0 → a = 0) (l : Fin m) :
    BandExpansion.backgroundIncrement K l = [] := by
  have empty : ((K.kids l 0).toList.filter fun a => decide (0 < a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp [zero l a (Finset.mem_toList.mp ha)]
  simp only [BandExpansion.backgroundIncrement, empty, List.map_nil]

private theorem rateDifference_of_zero_children {m k d : ℕ} (F : FlagSignature m k)
    (K : BandChildren m d) (zero : ∀ l a, a ∈ K.kids l 0 → a = 0) (M : ℝ) (l : Fin m) :
    rateDifference F K M l = [] := by
  induction hl : m - l.val using Nat.strong_induction_on generalizing l with
  | _ r ih =>
    rw [rateDifference]
    split_ifs with hfree
    · rfl
    · have hnil : ((List.finRange m).attach.flatMap (fun q =>
          if _h : l < q.1 then
            TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K M q.1)
          else [])) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro q _
        split_ifs with hq
        · rw [ih (m - q.1.val) (by omega) q.1 rfl]
          rfl
        · rfl
      rw [hnil, backgroundIncrement_of_zero_children K zero]
      simp [TaylorSeries.expSubOne, TaylorSeries.powTrunc, TaylorSeries.mulTrunc,
        TaylorSeries.truncate, TaylorSeries.mul, TaylorSeries.smul]

private theorem expandTerm_main_of_zero_children {m k d : ℕ} (F : FlagSignature m k)
    (K : BandChildren m d) (zero : ∀ l a, a ∈ K.kids l 0 → a = 0)
    (hd : d < m) (γ : Space m) {M : ℝ} (hM : γ ⟨d,hd⟩ < M) :
    expandTerm F K hd M (mainTerm γ d) = [(γ ⟨d,hd⟩, mainTerm γ (d + 1))] := by
  let cutoff := M - γ ⟨d,hd⟩
  have positive : 0 < cutoff := sub_pos.mpr hM
  have oneTrunc : truncate cutoff (TaylorSeries.one : TaylorSeries m (d + 1)) =
      TaylorSeries.one := by simp [truncate, TaylorSeries.one, positive]
  have backgrounds (ls : List (Fin m)) :
      ls.foldr (fun l acc => mulTrunc cutoff (backgroundFactor K cutoff (mainTerm γ d) l) acc)
        TaylorSeries.one = TaylorSeries.one := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [List.foldr_cons, ih, backgroundFactor, ite_eq_left (show (mainTerm γ d).background l = 0 from rfl),
        mulTrunc, mul_one_right, oneTrunc]
  have rates : ((List.finRange m).flatMap fun l =>
      if d < l.val then TaylorSeries.smul (-((mainTerm γ d).rate l : ℂ))
        (rateDifference F K cutoff l) else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro l _
    split_ifs
    · rw [rateDifference_of_zero_children F K zero]
      rfl
    · rfl
  have rate : (mainTerm γ d).rate ⟨d,hd⟩ = γ ⟨d,hd⟩ := by simp [mainTerm]
  have factors : (mainTerm γ d).factors = [] := rfl
  have minimum : minExponent (TaylorSeries.one : TaylorSeries m (d + 1)) = 0 := by
    simp [minExponent, TaylorSeries.one]
  unfold expandTerm
  simp only [rate, factors, List.foldr_nil, minimum, min_self, sub_zero]
  rw [backgrounds, rates, expTrunc_nil, mulTrunc, mul_one_right, oneTrunc]
  simp [TaylorSeries.mul, TaylorSeries.one, shift, truncate, TaylorTerm.mul_one, baseTerm_main, hM]

private theorem onPath_child_eq_of_zero_children {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (B : PacketCore Tag F n b)
    (zero : ∀ l sign j α, (B.backgroundAtlas l).tree.children sign j α = {0})
    (γ : Space m) (sign : Bool) (j : Fin m) {a : ℝ}
    (ha : a ∈ taylorChildren B γ sign j (PacketLabel.takePrefix γ j)) : a = γ j := by
  by_contra different
  have smaller := lt_of_le_of_ne (onPath_child_ge B γ sign j ha) (Ne.symm different)
  obtain ⟨τ,hτ,t,ht⟩ := exists_of_mem_taylorChildren ha
  have terms : prefixTerms B γ sign j (PacketLabel.takePrefix γ j) = [mainTerm γ j.val] :=
    labelTerms_onPath B γ sign j.val j.isLt.le
  rw [terms, List.mem_singleton] at hτ
  subst τ
  let K := coreChildren B sign j.val j.isLt
    (childCutoff a + coreKidShift B sign j.val j.isLt (mainTerm γ j.val))
  have kids (l : Fin m) (c : ℝ) (hc : c ∈ K.kids l 0) : c = 0 := by
    have present : c ∈ (B.backgroundAtlas l).tree.children sign j 0 :=
      ((Set.Finite.mem_toFinset _).mp ((Finset.mem_filter.mp hc).1)).1
    rwa [zero l sign j 0] at present
  change (a,t) ∈ expandTerm F K j.isLt (childCutoff a) (mainTerm γ j.val) at ht
  rw [expandTerm_main_of_zero_children F K kids j.isLt γ (smaller.trans (lt_childCutoff a))] at ht
  exact different (congrArg Prod.fst (List.mem_singleton.mp ht))

/-- When the chart backgrounds have only zero children, the displayed
exponential has one signed terminal coefficient, the unit at its exponent.
Source: `04-calculus.tex:315–354`. -/
theorem taylorTree_series_of_zero_background_children {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (B : PacketCore Tag F n b)
    (zero : ∀ l sign j α, (B.backgroundAtlas l).tree.children sign j α = {0})
    (γ : Space m) (sign : Bool) :
    ((taylorTree B γ).array sign).toHahnSeries =
      HahnSeries.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) := by
  classical
  have support (ν : Space m) (leaf : AdmittedLeaf B γ sign ν) (j : Fin m) : ν j = γ j := by
    induction hj : j.val using Nat.strong_induction_on generalizing j with
    | _ r ih =>
      have hprefix : PacketLabel.takePrefix ν j = PacketLabel.takePrefix γ j := by
        funext q
        exact ih q.val (by omega) ⟨q.val,lt_trans q.isLt j.isLt⟩ rfl
      have child := leaf j
      rw [hprefix] at child
      exact onPath_child_eq_of_zero_children B zero γ sign j child
  apply HahnSeries.ext
  funext ν
  change leafGerm B sign (leafTerms B γ sign (exponentCoordinates m ν)) = _
  by_cases same : ν = exponentOfCoordinates m γ
  · subst ν
    simp [exponentCoordinates_ofCoordinates, leafGerm_onPath]
  · have off : leafGerm B sign (leafTerms B γ sign (exponentCoordinates m ν)) = 0 := by
      by_contra nonzero
      have leaf := admitted_of_leafGerm_ne_zero B γ sign _ nonzero
      have coords := funext (support _ leaf)
      exact same (by rw [← coords, exponentOfCoordinates_coordinates])
    simp [same, off]

#print axioms taylorTree_series_of_zero_background_children

end Hilbert16.ExponentialMonomial

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.EliminationCharts
open scoped Topology
open private passiveCoefficientPullback passiveSeries terminal_iff_passiveSeries from
  Hilbert16.CleanRoom.Tools.PassivePolynomialTerminal

variable {Tag T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}

private theorem displayed_series_of_frame {A : Type} {p q r : ℕ}
    {G : FlagSignature p r} {a : Space q} {C : RealFlagCoordinates G q a}
    {K Q : PacketCore A G q a} {γ : Space p}
    (frame : RootFrame C K) (atlas : Q.backgroundAtlas = K.backgroundAtlas)
    (displayed : RootExpression.displayed γ Q) (sign : Bool) :
    (Q.tree.array sign).toHahnSeries =
      HahnSeries.single (exponentOfCoordinates p γ) (1 : ComplexOrdinaryGerm a) := by
  obtain ⟨B,⟨formula⟩,array⟩ := displayed
  obtain ⟨tag,E,reg,_,frameAtlases,_⟩ := frame
  subst A
  have zero (l : Fin p) (sign : Bool) (j : Fin p) (α : Space j.val) :
      (B.backgroundAtlas l).tree.children sign j α = {0} := by
    rw [← formula.restriction.backgroundAtlas, atlas, eq_of_heq frameAtlases]
    rfl
  rw [array]
  exact Hilbert16.ExponentialMonomial.taylorTree_series_of_zero_background_children B zero γ sign

/-- Normalizing monomials built in the two chart frames have the same
signed terminal arrays under passive insertion.
Source: `04-calculus.tex:315–354,1121–1133`, `11-counting.tex:870–894`. -/
theorem terminal_of_displayed_monomials
    {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {carrier old : PacketCore Tag F n b}
    {carrier' new : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {γ : Space m} (base : ordinary S S.flag.ordinaryLimit = b)
    (oldFrame : RootFrame C carrier) (newFrame : RootFrame D carrier')
    (oldAtlas : old.backgroundAtlas = carrier.backgroundAtlas)
    (newAtlas : new.backgroundAtlas = carrier'.backgroundAtlas)
    (before : RootExpression.displayed γ old)
    (after : RootExpression.displayed (extendScaleCoefficient S.oldNode γ) new) :
    Terminal S old.toPacketAtlas new.toPacketAtlas := by
  apply (terminal_iff_passiveSeries base _ _).mpr
  intro sign
  rw [displayed_series_of_frame oldFrame oldAtlas before sign,
    displayed_series_of_frame newFrame newAtlas after sign]
  let insertion := OrderEmbedding.ofStrictMono (raiseExponent S.oldNode) (raiseExponent_strictMono S.oldNode)
  let coeff := passiveCoefficientPullback base
  change _ = (HahnSeries.embDomain insertion
    (HahnSeries.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b))).map coeff.toZeroHom
  rw [HahnSeries.embDomain_single, HahnSeries.map_single]
  change _ = HahnSeries.single (insertion (exponentOfCoordinates m γ)) (coeff 1)
  rw [map_one coeff]
  simp [insertion, raiseExponent, exponentCoordinates_ofCoordinates]

private theorem series_of_ordinary {Tag' : Type} {p q r : ℕ} {G : FlagSignature p r}
    {a : Space q} {Q : PacketCore Tag' G q a}
    {f : Space q → ℝ} {f' : ComplexSpace q → ℂ} {hf : AnalyticAt ℝ f a}
    (core : RootExpression.ordinary f f' hf Q) (sign : Bool) :
    (Q.tree.array sign).toHahnSeries = HahnSeries.single 0 (realCoefficientGerm f hf) := by
  apply HahnSeries.ext
  funext ν
  change (Q.tree.array sign).coeff ν = _
  by_cases zero : ν = 0
  · subst ν
    simpa using core.2.1 sign
  · rw [core.2.2 sign ν zero, HahnSeries.coeff_single_of_ne zero]

/-- The terminal coefficient of a fixed ordinary germ follows the actual
projection of the ordinary coordinates.
Source: `04-calculus.tex:185–209,1107–1133`. -/
theorem terminal_of_ordinary_pullback
    {old : PacketCore Tag F n b}
    {new : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {g : Space n → ℝ} {G : ComplexSpace n → ℂ}
    {G' : ComplexSpace S.ordinaryCount → ℂ}
    {hg : AnalyticAt ℝ g b} {hg' : AnalyticAt ℝ (g ∘ ordinary S) S.flag.ordinaryLimit}
    (base : ordinary S S.flag.ordinaryLimit = b)
    (before : RootExpression.ordinary g G hg old)
    (after : RootExpression.ordinary (g ∘ ordinary S) G' hg' new) :
    Terminal S old.toPacketAtlas new.toPacketAtlas := by
  apply (terminal_iff_passiveSeries base _ _).mpr
  intro sign
  rw [series_of_ordinary before sign, series_of_ordinary after sign]
  let insertion := OrderEmbedding.ofStrictMono (raiseExponent S.oldNode) (raiseExponent_strictMono S.oldNode)
  let coeff := passiveCoefficientPullback base
  have germ : coeff (realCoefficientGerm g hg) = realCoefficientGerm (g ∘ ordinary S) hg' := by
    apply Subtype.ext
    have tends : Tendsto (ordinary S) (𝓝 S.flag.ordinaryLimit) (𝓝 b) := by
      simpa only [base] using (ordinary S).continuous.tendsto S.flag.ordinaryLimit
    change ((fun t : Space n => (g t : ℂ)) : Germ (𝓝 b) ℂ).compTendsto (ordinary S) tends = _
    exact Germ.coe_compTendsto _ _
  change _ = (HahnSeries.embDomain insertion (HahnSeries.single 0
    (realCoefficientGerm g hg))).map coeff.toZeroHom
  rw [HahnSeries.embDomain_single, HahnSeries.map_single]
  change _ = HahnSeries.single (insertion 0) (coeff (realCoefficientGerm g hg))
  have zero : insertion 0 = 0 := (raiseExponentAdd S.oldNode).map_zero
  rw [zero, germ]

/-- The selected normalization product retains the two signed arrays once
its residual has been retested on the same pair of chart frames.
Source: `04-calculus.tex:245–285,315–354,1121–1133`, `11-counting.tex:870–894`. -/
theorem terminal_of_normalized_product
    {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {X : Fin 2 → PacketCore Tag F n b}
    {Y : Fin 2 → PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {old : PacketCore Tag F n b}
    {new : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {γ : Space m} (base : ordinary S S.flag.ordinaryLimit = b)
    (oldFrame : RootFrame C old) (newFrame : RootFrame D new)
    (before : RootExpression.joint (.mul (.input 0) (.input 1)) X old)
    (after : RootExpression.joint (.mul (.input 0) (.input 1)) Y new)
    (oldWeight : RootExpression.displayed γ (X 1))
    (newWeight : RootExpression.displayed (extendScaleCoefficient S.oldNode γ) (Y 1))
    (residual : Terminal S (X 0).toPacketAtlas (Y 0).toPacketAtlas) :
    Terminal S old.toPacketAtlas new.toPacketAtlas := by
  refine terminal_of_joint_polynomials _ base ?_ before after
  intro i
  fin_cases i
  · exact residual
  · exact terminal_of_displayed_monomials base oldFrame newFrame
      (before.2.2.2.2 1).2.1 (after.2.2.2.2 1).2.1 oldWeight newWeight

#print axioms terminal_of_displayed_monomials
#print axioms terminal_of_ordinary_pullback
#print axioms terminal_of_normalized_product

end Hilbert16.CleanRoom.Refinement
