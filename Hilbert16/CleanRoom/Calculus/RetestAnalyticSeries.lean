import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestTaylorWords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
/-! # Exact signed Taylor coefficients under primitive retest -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private def positiveSupport {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    (Y : Fin s → PacketCore T F n b) (sign : Bool) : Set (Retest.FlagExponent m) :=
  {ν | 0 < ν ∧ ∃ i, ((Y i).tree.array sign).coeff ν ≠ 0}

private theorem finiteTaylorWords {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    (Y : Fin s → PacketCore T F n b) (sign : Bool) (ν : Retest.FlagExponent m) :
    (Retest.coefficientWords (positiveSupport Y sign) ν).Finite := by
  have union : Retest.PrefixLeftFinite
      (⋃ i ∈ (univ : Set (Fin s)), {μ | ((Y i).tree.array sign).coeff μ ≠ 0}) :=
    Retest.PrefixLeftFinite.biUnion finite_univ (fun i _ => ((Y i).tree.array sign).prefixLeftFinite)
  have support : Retest.PrefixLeftFinite (positiveSupport Y sign) := union.mono (by
    intro μ h
    obtain ⟨i, hi⟩ := h.2
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨mem_univ i, hi⟩⟩)
  exact Retest.finite_coefficientWords support.isPWO (fun _ h => h.1) ν

private def taylorWord {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    (Y : Fin s → PacketCore T F n b) (G : ComplexSpace s → ℂ) (sign : Bool)
    (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s) : Germ (𝓝 b) ℂ :=
  ((fun t : Space n => (1 / (word.length.factorial : ℂ)) *
    analyticCoordinateJet (List.ofFn color) G
      (fun i => ((Y i).coefficient true 0).value (fun j => (t j : ℂ)))) : Germ (𝓝 b) ℂ) *
    ∏ j : Fin word.length, (((Y (color j)).tree.array sign).coeff (word.get j) : Germ (𝓝 b) ℂ)

namespace Retention

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D)

private theorem selector_tendsto :
    Tendsto (coordinateSelector (𝕜 := ℝ) p.ordinary) (𝓝 D.b) (𝓝 E.b) := by
  have hit : coordinateSelector (𝕜 := ℝ) p.ordinary D.b = E.b := funext p.base
  exact hit ▸ (coordinateSelector (𝕜 := ℝ) p.ordinary).continuous.continuousAt

/-- Pull back ordinary germs through the projection of the actual retained coordinates.
Source: `04-calculus.tex:1121–1133`. -/
def germPullback : Germ (𝓝 E.b) ℂ →+* Germ (𝓝 D.b) ℂ where
  toFun := fun f => f.compTendsto (coordinateSelector (𝕜 := ℝ) p.ordinary) p.selector_tendsto
  map_one' := rfl
  map_zero' := rfl
  map_mul' f g := f.inductionOn₂ g (fun _ _ => rfl)
  map_add' f g := f.inductionOn₂ g (fun _ _ => rfl)

private theorem germPullback_coe (f : Space E.n → ℂ) :
    p.germPullback (f : Germ (𝓝 E.b) ℂ) =
      ((f ∘ (coordinateSelector (𝕜 := ℝ) p.ordinary) : Space D.n → ℂ) : Germ (𝓝 D.b) ℂ) := rfl

private theorem germPullback_injective : Function.Injective p.germPullback := by
  classical
  let select := coordinateSelector (𝕜 := ℝ) p.ordinary
  let insert : Space E.n → Space D.n := fun x j =>
    if h : j ∈ range p.ordinary then x h.choose else D.b j
  have continuousInsert : Continuous insert := by
    refine continuous_pi fun j => ?_
    by_cases h : j ∈ range p.ordinary
    · simpa only [insert, dif_pos h] using
        (continuous_apply h.choose : Continuous (fun x : Space E.n => x h.choose))
    · simpa only [insert, dif_neg h] using
        (continuous_const : Continuous (fun _ : Space E.n => D.b j))
  have center : insert E.b = D.b := by
    funext j
    by_cases h : j ∈ range p.ordinary
    · simpa only [insert, dif_pos h, h.choose_spec] using (p.base h.choose).symm
    · simp only [insert, dif_neg h]
  have retained (x : Space E.n) : select (insert x) = x := by
    funext i
    have h : p.ordinary i ∈ range p.ordinary := ⟨i, rfl⟩
    change (if h : p.ordinary i ∈ range p.ordinary then x h.choose else D.b (p.ordinary i)) = x i
    rw [dif_pos h, p.ordinary.injective h.choose_spec]
  have tends : Tendsto insert (𝓝 E.b) (𝓝 D.b) := center ▸ continuousInsert.continuousAt
  intro f g
  refine f.inductionOn₂ g (fun f g h => ?_)
  rw [germPullback_coe, germPullback_coe] at h
  apply Germ.coe_eq.mpr
  filter_upwards [tends.eventually (Germ.coe_eq.mp h)] with x hx
  change f (select (insert x)) = g (select (insert x)) at hx
  simpa only [retained] using hx

private theorem arrays_germ {i : Fin (E.d + 1)} (a : p.arrays i) (sign : Bool) (ν : Retest.FlagExponent E.m) :
    (((D.slots (p.slot i)).core.tree.array sign).coeff (raiseExponent p.node ν) : Germ (𝓝 D.b) ℂ) =
      p.germPullback (((E.slots i).core.tree.array sign).coeff ν : Germ (𝓝 E.b) ℂ) := by
  let f : Germ (𝓝 E.b) ℂ := (((E.slots i).core.tree.array sign).coeff ν : Germ (𝓝 E.b) ℂ)
  calc
    _ = ((Quotient.out f ∘ coordinateSelector (𝕜 := ℝ) p.ordinary : Space D.n → ℂ) : Germ (𝓝 D.b) ℂ) := by
      simpa only [raiseExponent, f, exponentOfCoordinates_coordinates] using a.1 sign (exponentCoordinates E.m ν)
    _ = p.germPullback (Quotient.out f : Space E.n → ℂ) := (p.germPullback_coe _).symm
    _ = p.germPullback f := congrArg p.germPullback (Quotient.out_eq f)

private theorem arrays_germ_zero {i : Fin (E.d + 1)} (a : p.arrays i) (sign : Bool) (ν : Retest.FlagExponent E.m) :
    ((D.slots (p.slot i)).core.tree.array sign).coeff (raiseExponent p.node ν) = 0 ↔
      ((E.slots i).core.tree.array sign).coeff ν = 0 := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  change (((D.slots (p.slot i)).core.tree.array sign).coeff (raiseExponent p.node ν) : Germ (𝓝 D.b) ℂ) = 0 ↔
    (((E.slots i).core.tree.array sign).coeff ν : Germ (𝓝 E.b) ℂ) = 0
  rw [p.arrays_germ a sign ν, ← map_zero p.germPullback]
  exact p.germPullback_injective.eq_iff

variable {s : ℕ} (slots : Fin s → Fin (E.d + 1)) (a : ∀ i, p.arrays (slots i))

private def oldCores : Fin s → PacketCore E.Tag E.F E.n E.b := fun i => (E.slots (slots i)).core
private def newCores : Fin s → PacketCore D.Tag D.F D.n D.b := fun i => (D.slots (p.slot (slots i))).core

include a

private theorem positiveSupport_match (sign : Bool) :
    positiveSupport (p.newCores slots) sign =
      raiseExponentAdd p.node '' positiveSupport (oldCores slots) sign := by
  ext ν
  have mono := raiseExponent_strictMono p.node
  have zero : raiseExponent p.node 0 = 0 := (raiseExponentAdd p.node).map_zero
  constructor
  · intro hn
    obtain ⟨pos, i, ne⟩ := hn
    have retained : ν ∈ range (raiseExponent p.node) := by
      by_contra outside
      have comparison := arrays.reindexSeries p (a i) sign
      exact ne ((congrArg (fun h => h.coeff ν) comparison).trans (p.reindexSeries_new _ outside))
    obtain ⟨μ, rfl⟩ := retained
    have oldPos : 0 < μ := mono.lt_iff_lt.mp (by simpa only [zero] using pos)
    exact ⟨μ, ⟨oldPos, i, fun hz => ne ((p.arrays_germ_zero (a i) sign μ).mpr hz)⟩, rfl⟩
  · rintro ⟨μ, ⟨pos, i, ne⟩, rfl⟩
    have newPos := mono pos
    rw [zero] at newPos
    exact ⟨newPos, i, fun hz => ne ((p.arrays_germ_zero (a i) sign μ).mp hz)⟩

private theorem center_retained : ∀ᶠ t : Space D.n in 𝓝 D.b, ∀ i : Fin s,
    (((p.newCores slots i).coefficient true 0).value (fun j => (t j : ℂ))) =
      (((oldCores slots i).coefficient true 0).value (fun j => ((coordinateSelector (𝕜 := ℝ) p.ordinary t j) : ℂ))) := by
  apply eventually_all.mpr
  intro i
  let f := fun t : Space E.n => ((oldCores slots i).coefficient true 0).value (fun j => (t j : ℂ))
  let g := fun t : Space D.n => ((p.newCores slots i).coefficient true 0).value (fun j => (t j : ℂ))
  have old := ((oldCores slots i).coefficient true 0).coefficient_germ
  have new := ((p.newCores slots i).coefficient true 0).coefficient_germ
  simp only [exponentOfCoordinates_zero] at old new
  have compare := arrays_germ p (a i) true 0
  have zero : raiseExponent p.node 0 = 0 := (raiseExponentAdd p.node).map_zero
  rw [zero] at compare
  have germs : (g : Germ (𝓝 D.b) ℂ) = p.germPullback (f : Germ (𝓝 E.b) ℂ) :=
    new.trans (compare.trans (congrArg p.germPullback old.symm))
  rw [germPullback_coe] at germs
  exact Germ.coe_eq.mp germs

private theorem taylorColors_match (G : ComplexSpace s → ℂ) (sign : Bool)
    (word : List (Retest.FlagExponent E.m)) :
    (∑ color, taylorWord (p.newCores slots) G sign (word.map (raiseExponentAdd p.node)) color) =
      p.germPullback (∑ color, taylorWord (oldCores slots) G sign word color) := by
  classical
  let new := p.newCores slots
  let old := oldCores slots
  let lifted := word.map (raiseExponentAdd p.node)
  have length : lifted.length = word.length := List.length_map _
  let index : Fin word.length ≃ Fin lifted.length := finCongr length.symm
  let colors : (Fin lifted.length → Fin s) ≃ (Fin word.length → Fin s) :=
    { toFun := fun c => c ∘ index
      invFun := fun c => c ∘ index.symm
      left_inv := fun c => funext fun j => congrArg c (index.apply_symm_apply j)
      right_inv := fun c => funext fun j => congrArg c (index.symm_apply_apply j) }
  change (∑ color, taylorWord new G sign lifted color) =
    p.germPullback (∑ color, taylorWord old G sign word color)
  rw [map_sum]
  apply Fintype.sum_equiv colors
  intro c
  have sameWord : List.ofFn c = List.ofFn (colors c) := List.ofFn_congr length c
  unfold taylorWord
  rw [map_mul]
  congr 1
  · rw [germPullback_coe]
    apply Germ.coe_eq.mpr
    filter_upwards [p.center_retained slots a] with t same
    have inputs : (fun i => ((new i).coefficient true 0).value (fun j => (t j : ℂ))) =
        (fun i => ((old i).coefficient true 0).value
          (fun j => ((coordinateSelector (𝕜 := ℝ) p.ordinary t j) : ℂ))) := funext same
    change (1 / (lifted.length.factorial : ℂ)) * analyticCoordinateJet (List.ofFn c) G _ =
      (1 / (word.length.factorial : ℂ)) * analyticCoordinateJet (List.ofFn (colors c)) G _
    rw [congrArg (fun d : ℕ => (d.factorial : ℂ)) length, sameWord, inputs]
  · rw [map_prod]
    apply Fintype.prod_equiv index.symm
    intro j
    have entry : lifted.get j = raiseExponent p.node (word.get (index.symm j)) := by
      change (List.map (raiseExponentAdd p.node) word)[j.val]'j.isLt =
        raiseExponent p.node (word[(index.symm j).val]'(index.symm j).isLt)
      rw [List.getElem_map] <;> rfl
    rw [entry]
    have color : colors c (index.symm j) = c j := congrArg c (index.apply_symm_apply j)
    rw [color]
    exact p.arrays_germ (a (c j)) sign (word.get (index.symm j))

/-- At a retained exponent, analytic substitution uses exactly the pullback of its old
finite coefficient formula. The finite Taylor words, their colors and the ordinary
center of every independent derivative correspond. Source:
`04-calculus.tex:245–285,623–652,1121–1133`. -/
theorem analytic_coefficient_retained (G : ComplexSpace s → ℂ) (sign : Bool) (ν : Retest.FlagExponent E.m) :
    Calculation.coefficient (p.newCores slots) G sign (raiseExponent p.node ν) =
      p.germPullback (Calculation.coefficient (oldCores slots) G sign ν) := by
  classical
  let e := raiseExponentAdd p.node
  have injective : Function.Injective e := (raiseExponent_strictMono p.node).injective
  let mapWord : List (Retest.FlagExponent E.m) ↪ List (Retest.FlagExponent D.m) :=
    ⟨List.map e, List.map_injective_iff.mpr injective⟩
  let old := oldCores slots
  let new := p.newCores slots
  let oldWords := (finiteTaylorWords old sign ν).toFinset
  let newWords := (finiteTaylorWords new sign (e ν)).toFinset
  have fibers : newWords = oldWords.map mapWord := by
    ext w
    change w ∈ (finiteTaylorWords new sign (e ν)).toFinset ↔ w ∈ oldWords.map mapWord
    rw [Finite.mem_toFinset, Finset.mem_map]
    change w ∈ Retest.coefficientWords (positiveSupport (p.newCores slots) sign) (e ν) ↔ _
    rw [p.positiveSupport_match slots a sign, coefficientWords_image e injective]
    simp only [mem_image, oldWords, old, Finite.mem_toFinset, mapWord, Function.Embedding.coeFn_mk]
  change (∑ w ∈ newWords, ∑ color, taylorWord new G sign w color) =
    p.germPullback (∑ w ∈ oldWords, ∑ color, taylorWord old G sign w color)
  rw [fibers, Finset.sum_map, map_sum]
  exact Finset.sum_congr rfl (fun w _ => p.taylorColors_match slots a G sign w)

/-- No analytic Taylor term can introduce an exponent outside the retained positions.
This refers to the actual Taylor calculation on the refined stage's slots.
Source: `04-calculus.tex:245–285,623–652,1121–1133`. -/
theorem analytic_coefficient_outside (G : ComplexSpace s → ℂ) (sign : Bool)
    {ν : Retest.FlagExponent D.m} (outside : ν ∉ range (raiseExponent p.node)) :
    Calculation.coefficient (p.newCores slots) G sign ν = 0 := by
  classical
  let new := p.newCores slots
  let words := (finiteTaylorWords new sign ν).toFinset
  have none : words = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have lies := (finiteTaylorWords new sign ν).mem_toFinset.mp hw
    change w ∈ Retest.coefficientWords (positiveSupport (p.newCores slots) sign) ν at lies
    rw [p.positiveSupport_match slots a sign, coefficientWords_outside _ _ outside] at lies
    exact lies
  change (∑ w ∈ words, ∑ color, taylorWord new G sign w color) = 0
  simp [none]

/-- The two signed terminal arrays of the actual analytic computations agree on retained
exponents, and vanish at all other exponents. Source:
`04-calculus.tex:245–285,623–652,1121–1133`. -/
theorem analytic_step_germs (G : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
    {Q : PacketCore E.Tag E.F E.n E.b} {Q' : PacketCore D.Tag D.F D.n D.b}
    (old : Calculation.analyticStep E.field.core (oldCores slots) G U Q)
    (new : Calculation.analyticStep D.field.core (p.newCores slots) G U Q') :
    (∀ sign ν, ((Q'.tree.array sign).coeff (raiseExponent p.node ν) : Germ (𝓝 D.b) ℂ) =
      p.germPullback ((Q.tree.array sign).coeff ν : Germ (𝓝 E.b) ℂ)) ∧
    ∀ sign ν, ν ∉ range (raiseExponent p.node) → (Q'.tree.array sign).coeff ν = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, oldRule⟩ := old
  obtain ⟨_, _, _, _, _, _, _, _, _, _, newRule⟩ := new
  constructor
  · intro sign ν
    rw [oldRule, newRule]
    exact p.analytic_coefficient_retained slots a G sign ν
  · intro sign ν outside
    apply Subtype.ext
    rw [newRule]
    exact p.analytic_coefficient_outside slots a G sign outside

/-- The actual analytic calculations are related by insertion on both signed series.
This is the series identity used when storing the result of a retested formula.
Source: `04-calculus.tex:245–285,623–652,1121–1133`. -/
theorem analytic_step_series (G : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
    {Q : PacketCore E.Tag E.F E.n E.b} {Q' : PacketCore D.Tag D.F D.n D.b}
    (old : Calculation.analyticStep E.field.core (oldCores slots) G U Q)
    (new : Calculation.analyticStep D.field.core (p.newCores slots) G U Q') (sign : Bool) :
    (Q'.tree.array sign).toHahnSeries = p.reindexSeries (Q.tree.array sign).toHahnSeries := by
  have germs := p.analytic_step_germs slots a G U old new
  apply HahnSeries.ext
  funext ν
  by_cases retained : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ, rfl⟩ := retained
    rw [p.reindexSeries_retained]
    apply Subtype.ext
    rw [p.coefficientPullback_val]
    refine (germs.1 sign μ).trans ?_
    let c : Germ (𝓝 E.b) ℂ := ((Q.tree.array sign).coeff μ : Germ (𝓝 E.b) ℂ)
    change p.germPullback c =
      ((Quotient.out c ∘ coordinateSelector (𝕜 := ℝ) p.ordinary : Space D.n → ℂ) : Germ (𝓝 D.b) ℂ)
    conv_lhs => rw [← Quotient.out_eq c]
    exact p.germPullback_coe (Quotient.out c)
  · rw [p.reindexSeries_new _ retained]
    exact germs.2 sign ν retained

#print axioms Retention.germPullback
#print axioms Retention.analytic_coefficient_retained
#print axioms Retention.analytic_coefficient_outside
#print axioms Retention.analytic_step_germs
#print axioms Retention.analytic_step_series

end Retention

end Hilbert16.CleanRoom
