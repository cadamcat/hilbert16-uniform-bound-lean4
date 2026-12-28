import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.Retest

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallArray_exponentCoordinates_add (m : ℕ)
    (x y : Retest.FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
      have hhead : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := rfl
      have htail : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := rfl
      funext i
      refine Fin.cases ?_ ?_ i
      · simp only [exponentCoordinates, Fin.cons_zero, Pi.add_apply, hhead]
      · intro j
        simp only [exponentCoordinates, Fin.cons_succ, Pi.add_apply, htail, ih]

private theorem smallArray_exponentCoordinates_neg (m : ℕ)
    (x : Retest.FlagExponent m) :
    exponentCoordinates m (-x) = -exponentCoordinates m x := by
  have h := smallArray_exponentCoordinates_add m (-x) x
  rw [neg_add_cancel] at h
  have hzero : exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
    simpa only [exponentOfCoordinates_zero] using
      exponentCoordinates_ofCoordinates m (0 : Space m)
  rw [hzero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem smallArray_flagConstant_zero (m : ℕ) {n : ℕ} {b : Space n} :
    flagConstant m (b := b) (fun _ => (0 : ℂ)) = 0 := by
  have hz : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
    classical
    dsimp [ordinaryGermAt]
    split_ifs with h
    · change ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ)) h = 0
      apply Subtype.ext
      exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
    · rfl
  change CoefficientArray.constantHom m _ (ordinaryGermAt b (fun _ => (0 : ℂ))) = 0
  rw [hz, map_zero]

private theorem smallArray_orderedMixedTree_countable (S : MixedSpec) :
    Countable (OrderedMixedTree S) := by
  classical
  let treeCode : Type :=
    Σ r : ℕ, (Fin r → MixedFastIndex S) × (Fin r → List (Option (Fin r)))
  have hcode : Countable treeCode := by
    dsimp [treeCode]
    infer_instance
  let encode : OrderedMixedTree S → treeCode :=
    fun T => ⟨T.eventCount, (T.index, T.children)⟩
  have hinjective : Function.Injective encode := by
    intro T U h
    cases T with
    | mk n hp idx child chron occ noInput fast =>
      cases U with
      | mk n' hp' idx' child' chron' occ' noInput' fast' =>
        change (⟨n, (idx, child)⟩ : treeCode) = ⟨n', (idx', child')⟩ at h
        have hcount : n = n' := congrArg Sigma.fst h
        subst n'
        cases h
        rfl
  exact hinjective.countable

local instance (priority := 2000) smallArray_orderedMixedTree_countable_inst
    (S : MixedSpec) : Countable (OrderedMixedTree S) :=
  smallArray_orderedMixedTree_countable S

/- Proof sketch. Small-damping data (`Weighted/SmallPresentation.lean`, `SmallPreChartData.lean`): dominant clock `0` (`P = L`, `R = W`), slots `FastSlotIndex g` with the charge slot `Z_lead^{P(ν)} e^{-νL} D^{-σ(ν)}` (`smallSlotExponent`/`smallSlotFactor`; every other slot as `fastSlotExponent`/`fastSlotFactor` with `ω = smallOmega S`), retained ratio `fastPoleRatio g E` (value `L/W`).
Unfold `mixedTerminalArray`, `mixedTerm` for the separated recipe at slope `0`
(`mixedSeparatedRecipe C 0`, `SeparatedRecipe.lean`: monomials `e^{-νL - BW} L^{l-e} W^e` and the free term
`e^{-W}` or `1`): every coefficient-nonzero exponent is a combination of `a_P`, `a_R` and flag rows `F.coefficient l`
of scales in the row supports; all vanish before `g.leadingNode 0` (rows vanish before their leading nodes,
`g.dominant_earlier`, `F.coefficient l l' = 0` for `l' ≤ l`). Compare the separated producer's `array_before`
(`SeparatedInstance.lean`) — it is the same array with `c₀ = 0`. Products and powers preserve this support condition;
inverse clocks do as well by the unit identity, and a countable sum has support inside the union of its term supports.
Source: `08-mixed.tex:1138–1183`. -/
/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem smallPreChart_array_before {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a)) (g : MixedUnbalancedGeometry A 0) :
    ∀ (sign : Bool) (e : Space m),
      (mixedTerminalArray (fun (x : MixedRegime) => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign).coeff
            (exponentOfCoordinates m e) ≠
          0 →
        ∀ l < g.leadingNode 0, e l = 0 := by
  classical
  let M : AddSubgroup (Retest.FlagExponent m) :=
    { carrier := {x | ∀ l, l < g.leadingNode 0 →
        exponentCoordinates m x l = 0}
      zero_mem' := by
        intro l hl
        have hz : exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
          simpa only [exponentOfCoordinates_zero] using
            exponentCoordinates_ofCoordinates m (0 : Space m)
        rw [hz]
        simp
      add_mem' := by
        intro x y hx hy l hl
        rw [smallArray_exponentCoordinates_add]
        simp [hx l hl, hy l hl]
      neg_mem' := by
        intro x hx l hl
        rw [smallArray_exponentCoordinates_neg]
        simp [hx l hl] }
  have hvector (v : Space m) (hv : ∀ l < g.leadingNode 0, v l = 0) :
      exponentOfCoordinates m v ∈ M := by
    intro l hl
    rw [exponentCoordinates_ofCoordinates]
    exact hv l hl
  have hmul (x y : FlagArray m n b)
      (hx : Function.support x.coeff ⊆ M) (hy : Function.support y.coeff ⊆ M) :
      Function.support (x * y).coeff ⊆ M := by
    intro e he
    rcases CoefficientArray.support_mul_subset x y he with ⟨u, hu, v, hv, rfl⟩
    exact M.add_mem (hx hu) (hy hv)
  have hadd (x y : FlagArray m n b)
      (hx : Function.support x.coeff ⊆ M) (hy : Function.support y.coeff ⊆ M) :
      Function.support (x + y).coeff ⊆ M := by
    intro e he
    change e ∈ Function.support (x.coeff + y.coeff) at he
    rcases Function.support_add _ _ he with h | h
    · exact hx h
    · exact hy h
  have hsum (ι : Type) (s : Finset ι) (f : ι → FlagArray m n b)
      (hf : ∀ i ∈ s, Function.support (f i).coeff ⊆ M) :
      Function.support (s.sum f).coeff ⊆ M := by
    classical
    have hcoeff (e : Retest.FlagExponent m) :
        (s.sum f).coeff e = s.sum (fun i => (f i).coeff e) := by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert i s hi ih =>
          rw [Finset.sum_insert hi, CoefficientArray.coeff_add, Pi.add_apply,
            Finset.sum_insert hi]
          rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    intro e he
    have hne : s.sum (fun i => (f i).coeff e) ≠ 0 := by
      simpa [hcoeff] using he
    by_contra heM
    have hz : ∀ i ∈ s, (f i).coeff e = 0 := by
      intro i hi
      by_contra hne'
      exact heM (hf i hi hne')
    exact hne (Finset.sum_eq_zero hz)
  have hinverseUnit (q : FlagArray m n b) (hq : Function.support q.coeff ⊆ M)
      (hu : IsUnit q) : Function.support (Ring.inverse q).coeff ⊆ M := by
    let r : FlagArray m n b := Ring.inverse q
    let rin : FlagArray m n b := {
      coeff := fun e => if e ∈ M then r.coeff e else 0
      prefixLeftFinite := by
        apply r.prefixLeftFinite.mono
        intro e he
        change (if e ∈ M then r.coeff e else 0) ≠ 0 at he
        by_cases hm : e ∈ M
        · simpa [hm] using he
        · simp [hm] at he }
    let rout : FlagArray m n b := {
      coeff := fun e => if e ∉ M then r.coeff e else 0
      prefixLeftFinite := by
        apply r.prefixLeftFinite.mono
        intro e he
        change (if e ∉ M then r.coeff e else 0) ≠ 0 at he
        by_cases hm : e ∈ M
        · simp [hm] at he
        · simpa [hm] using he }
    have hr : r = rin + rout := by
      apply CoefficientArray.ext
      funext e
      by_cases hm : e ∈ M <;> simp [rin, rout, hm]
    have hri : Function.support rin.coeff ⊆ M := by
      intro e he
      change (if e ∈ M then r.coeff e else 0) ≠ 0 at he
      by_cases hm : e ∈ M
      · exact hm
      · simp [hm] at he
    have hro : Function.support rout.coeff ⊆ Mᶜ := by
      intro e he
      change (if e ∉ M then r.coeff e else 0) ≠ 0 at he
      by_cases hm : e ∈ M
      · simp [hm] at he
      · exact hm
    have hqri : Function.support (q * rin).coeff ⊆ M := by
      intro e he
      rcases CoefficientArray.support_mul_subset q rin he with ⟨x, hx, y, hy, hxy⟩
      have hmem : x + y ∈ M := M.add_mem (hq hx) (hri hy)
      simpa [hxy] using hmem
    have hqro : Function.support (q * rout).coeff ⊆ Mᶜ := by
      intro e he heM
      rcases CoefficientArray.support_mul_subset q rout he with ⟨x, hx, y, hy, hxy⟩
      have hyM : y ∈ M := by
        have hsub := M.sub_mem heM (hq hx)
        change x + y = e at hxy
        have hyEq : e - x = y := by
          calc
            e - x = (x + y) - x := by rw [← hxy]
            _ = y := add_sub_cancel_left x y
        rw [hyEq] at hsub
        exact hsub
      exact (hro hy) hyM
    have hqr : q * r = 1 := by
      dsimp [r]
      exact Ring.mul_inverse_cancel q hu
    have hsplit : q * r = q * rin + q * rout := by
      rw [hr, mul_add]
    have hzero : q * rout = 0 := by
      apply CoefficientArray.ext
      funext e
      by_cases heM : e ∈ M
      · have hnot : e ∉ Function.support (q * rout).coeff := by
          intro hs
          exact (hqro hs) heM
        change (q * rout).coeff e = 0
        exact not_ne_iff.mp hnot
      · have he0 : e ≠ 0 := by
          intro heq
          apply heM
          rw [heq]
          exact M.zero_mem
        have h1 : (q * r).coeff e = 0 := by rw [hqr]; simp [he0]
        have h2 : (q * rin).coeff e = 0 := by
          by_contra hne
          exact heM (hqri hne)
        have hh := congrArg (fun z : FlagArray m n b => z.coeff e) hsplit
        simp only [CoefficientArray.coeff_add, Pi.add_apply] at hh
        rw [h1, h2] at hh
        simpa using hh.symm
    have hmulzero := congrArg (fun z : FlagArray m n b => Ring.inverse q * z) hzero
    have hleft : Ring.inverse q * (q * rout) = rout := by
      rw [← mul_assoc, Ring.inverse_mul_cancel q hu, one_mul]
    have houtzero : rout = 0 := hleft.symm.trans (by simpa using hmulzero)
    intro e he
    by_contra heM
    have heq := congrArg (fun z : FlagArray m n b => z.coeff e) hr
    simp only [CoefficientArray.coeff_add] at heq
    have hri0 : rin.coeff e = 0 := by
      by_cases hm : e ∈ M
      · exact (heM hm).elim
      · simp [rin, hm]
    have hro0 : rout.coeff e = 0 := by rw [houtzero]; simp
    have hcoeff : r.coeff e = 0 := by simpa [hri0, hro0] using heq
    exact he (by simpa [r] using hcoeff)
  have hinverse (q : FlagArray m n b) (hq : Function.support q.coeff ⊆ M) :
      Function.support (Ring.inverse q).coeff ⊆ M := by
    by_cases hu : IsUnit q
    · exact hinverseUnit q hq hu
    · have hz : Ring.inverse q = 0 := by simp [Ring.inverse, hu]
      rw [hz]
      intro e he
      simp at he
  have hconstant (f : Space n → ℂ) :
      Function.support (flagConstant m (b := b) f).coeff ⊆ M := by
    intro e he
    have he' : e ∈ Function.support
        (CoefficientArray.constantHom m _ (ordinaryGermAt b f)).coeff := by
      simpa [flagConstant] using he
    have he0 : e = 0 := Set.mem_singleton_iff.mp
      (CoefficientArray.support_constantHom_subset _ he')
    subst e
    exact M.zero_mem
  have hmonomial (v : Space m) (hv : ∀ l < g.leadingNode 0, v l = 0) :
      Function.support (flagMonomial m (b := b) v).coeff ⊆ M := by
    intro e he
    have hs : Function.support (flagMonomial m (b := b) v).coeff ⊆
        {exponentOfCoordinates m v} := by
      simpa [flagMonomial, CoefficientArray.monomial] using
        (CoefficientArray.support_single_subset (exponentOfCoordinates m v)
          (1 : ComplexOrdinaryGerm b))
    have heq : e = exponentOfCoordinates m v := Set.mem_singleton_iff.mp (hs he)
    rw [heq]
    exact hvector v hv
  have hscale (i : Fin m) (hi : ∀ l < g.leadingNode 0, F.coefficient i l = 0) :
      Function.support (formalScale D i).coeff ⊆ M := by
    unfold formalScale
    apply hmul
    · apply hmonomial
      intro l hl
      simp [Pi.neg_apply, hi l hl]
    · exact hconstant _
  have h01 : g.leadingNode 0 < g.leadingNode 1 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have hclock_le_node (c : Fin 2) : g.leadingNode 0 ≤ g.leadingNode c := by
    fin_cases c
    · exact le_rfl
    · exact h01.le
  have hclockrow (c : Fin 2) (l : Fin m) (hl : l < g.leadingNode 0) :
      g.clockRow c l = 0 := by
    exact g.leading_before c l (lt_of_lt_of_le hl (hclock_le_node c))
  have hclock (c : Fin 2) :
      Function.support (formalClock D (A.clockExpression c)).coeff ⊆ M := by
    rw [g.primary_eq c]
    change Function.support
      (((∑ j, flagConstant m (fun _ =>
          Complex.ofReal ((A.primary (g.primaryIndex c)).coefficient j)) * formalScale D j) +
        flagConstant m (fun t =>
          Complex.ofReal ((A.primary (g.primaryIndex c)).ordinary.value t))).coeff) ⊆ M
    have hterms : ∀ j : Fin m, Function.support
        (flagConstant m (fun _ =>
          Complex.ofReal ((A.primary (g.primaryIndex c)).coefficient j)) * formalScale D j).coeff ⊆ M := by
      intro j
      by_cases hc : (A.primary (g.primaryIndex c)).coefficient j = 0
      · have hzero : flagConstant m (b := b) (fun _ : Space n =>
            Complex.ofReal ((A.primary (g.primaryIndex c)).coefficient j)) =
            (0 : FlagArray m n b) := by
          have hfun : (fun _ : Space n =>
              Complex.ofReal ((A.primary (g.primaryIndex c)).coefficient j)) = fun _ => 0 := by
            funext x
            simp [hc]
          rw [hfun, smallArray_flagConstant_zero]
        simpa [hzero]
      · have hj : g.leadingNode c ≤ j := by
          by_contra hn
          exact hc (g.leading_before c j (lt_of_not_ge hn))
        apply hmul
        · exact hconstant _
        · apply hscale
          intro l hl
          exact F.triangular j l
            (le_of_lt (lt_of_lt_of_le hl ((hclock_le_node c).trans hj)))
    have hfinite : Function.support
        (∑ j : Fin m, flagConstant m (fun _ =>
          Complex.ofReal ((A.primary (g.primaryIndex c)).coefficient j)) * formalScale D j).coeff ⊆ M := by
      exact hsum (Fin m) Finset.univ _ (by intro j hj; exact hterms j)
    have hord : Function.support
        (flagConstant m (fun t =>
          Complex.ofReal ((A.primary (g.primaryIndex c)).ordinary.value t))).coeff ⊆ M :=
      hconstant _
    exact hadd _ _ hfinite hord
  have hpow (x : FlagArray m n b) (hx : Function.support x.coeff ⊆ M) (p : ℕ) :
      Function.support (x ^ p).coeff ⊆ M := by
    induction p with
    | zero =>
        intro e he
        change (1 : FlagArray m n b).coeff e ≠ 0 at he
        by_cases h : e = 0
        · subst e
          exact M.zero_mem
        · have hzero : (1 : FlagArray m n b).coeff e = 0 := by simp [h]
          exact (he hzero).elim
    | succ p ih =>
        simpa [pow_succ] using hmul (x ^ p) x ih hx
  have hdecay (c : Fin 2) (ρ : ℝ) :
      Function.support (formalDecayRate D (A.clockExpression c) ρ).coeff ⊆ M := by
    rw [g.primary_eq c]
    dsimp [formalDecayRate]
    apply hmul
    · apply hmonomial
      intro l hl
      have hrow : (A.primary (g.primaryIndex c)).coefficient l = 0 := by
        simpa [MixedUnbalancedGeometry.clockRow] using hclockrow c l hl
      simp [Pi.smul_apply, hrow]
    · exact hconstant _
  have hinvClock (c : Fin 2) :
      Function.support (Ring.inverse (formalClock D (A.clockExpression c))).coeff ⊆ M :=
    hinverse _ (hclock c)
  have hdetEq (μ : MixedMonomial) (hμ : μ.slope = 0) :
      formalDetuning A μ.slope = formalClock D (A.clockExpression 1) := by
    rw [hμ]
    simp [formalDetuning, smallArray_flagConstant_zero]
  have hmonomialArray (μ : MixedMonomial) (hμ : μ.slope = 0) :
      Function.support (mixedMonomialArray A μ).coeff ⊆ M := by
    have hdec0 := hdecay 0 (μ.rate 0)
    have hdec1 := hdecay 1 (μ.rate 1)
    have hclock0 := hpow (formalClock D (A.clockExpression 0)) (hclock 0) (μ.clockPower 0)
    have hclock1 := hpow (formalClock D (A.clockExpression 1)) (hclock 1) (μ.clockPower 1)
    have hinv0 := hpow (Ring.inverse (formalClock D (A.clockExpression 0)))
      (hinvClock 0) (μ.inversePower 0)
    have hinv1 := hpow (Ring.inverse (formalClock D (A.clockExpression 1)))
      (hinvClock 1) (μ.inversePower 1)
    have hdet := hpow (formalClock D (A.clockExpression 1)) (hclock 1) μ.detuningPower
    have hinvDet := hpow (Ring.inverse (formalClock D (A.clockExpression 1)))
      (hinvClock 1) μ.inverseDetuningPower
    have hdetEq' : formalDetuning A μ.slope = formalClock D (A.clockExpression 1) :=
      hdetEq μ hμ
    have hdet' : Function.support (formalDetuning A μ.slope ^ μ.detuningPower).coeff ⊆ M := by
      simpa only [hdetEq'] using hdet
    have hinvDet' : Function.support
        (Ring.inverse (formalDetuning A μ.slope) ^ μ.inverseDetuningPower).coeff ⊆ M := by
      simpa only [hdetEq'] using hinvDet
    have h01 := hmul _ _ hdec0 hdec1
    have h23 := hmul _ _ hclock0 hclock1
    have h45 := hmul _ _ hinv0 hinv1
    have h67 := hmul _ _ hdet' hinvDet'
    simpa [mixedMonomialArray] using hmul _ _ (hmul _ _ (hmul _ _ h01 h23) h45) h67
  have hshiftSlope (μ : MixedMonomial) (p : ℕ) :
      (mixedMonomialShift μ p).slope = μ.slope := by
    unfold mixedMonomialShift
    split <;> rfl
  have hjetSlope (word' : List (Fin a)) (Q : MixedTerminalRecipe a)
      (hQ : ∀ sign p, (Q.monomial sign p).slope = 0) :
      ∀ sign p, ((mixedRecipeJet C.layout word' Q).monomial sign p).slope = 0 := by
    induction word' with
    | nil =>
        intro sign p
        simpa [mixedRecipeJet] using hQ sign p
    | cons j rest ih =>
        intro sign p
        change (mixedMonomialShift
          ((mixedRecipeJet C.layout rest Q).monomial sign (p / 11)) (p % 11)).slope = 0
        rw [hshiftSlope]
        exact ih sign (p / 11)
  have hsepSlope : ∀ sign p, ((mixedSeparatedRecipe C 0).monomial sign p).slope = 0 := by
    intro sign p
    classical
    unfold mixedSeparatedRecipe
    dsimp
    split_ifs with h
    · cases h.choose <;> rfl
    · rfl
  let R := mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)
  have hRslope (sign : Bool) (p : ℕ) : (R.monomial sign p).slope = 0 := by
    simpa [R] using hjetSlope word (mixedSeparatedRecipe C 0) hsepSlope sign p
  have hterm (sign : Bool) (p : ℕ) :
      Function.support (mixedTerm R A sign p).coeff ⊆ M := by
    unfold mixedTerm
    exact hmul _ _ (hconstant _) (hmonomialArray _ (hRslope sign p))
  have hflagSum (t : ℕ → FlagArray m n b) :
      Function.support (flagSum t).coeff ⊆ ⋃ p, Function.support (t p).coeff := by
    intro e he
    unfold flagSum at he
    by_cases hplf : Retest.PrefixLeftFinite
        (Function.support (fun ν => ∑ᶠ p, (t p).coeff ν))
    · simp only [arrayOfCoeff, dif_pos hplf] at he
      change (∑ᶠ p, (t p).coeff e) ≠ 0 at he
      by_contra hnot
      have hz : ∀ p, (t p).coeff e = 0 := by
        intro p
        by_contra hp
        exact hnot (Set.mem_iUnion.mpr ⟨p, hp⟩)
      have hzero : (∑ᶠ p, (t p).coeff e) = 0 := by
        rw [finsum_congr hz, finsum_zero]
      exact he hzero
    · simp [arrayOfCoeff, hplf] at he
  have harray (sign : Bool) :
      Function.support
        (mixedTerminalArray (fun _ => R) A sign).coeff ⊆ M := by
    change Function.support (flagSum (mixedTerm R A sign)).coeff ⊆ M
    intro e he
    rcases Set.mem_iUnion.mp (hflagSum (mixedTerm R A sign) he) with ⟨p, hp⟩
    exact hterm sign p hp
  intro sign e he l hl
  have hmem : exponentOfCoordinates m e ∈
      Function.support (mixedTerminalArray (fun _ => R) A sign).coeff := he
  have hzero := harray sign hmem l hl
  simpa only [exponentCoordinates_ofCoordinates] using hzero

end Hilbert16.MixedLayers
