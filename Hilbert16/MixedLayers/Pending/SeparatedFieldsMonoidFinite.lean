import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.SeparatedFlagFactsMixedSepExponentPositive
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.PositiveRealWords
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem separatedExponentImage_prefixLeftFinite
    {m : ℕ} (E : Set (Space m)) (j : Fin m)
    (hzero : ∀ x ∈ E, ∀ i : Fin m, i < j → x i = 0)
    (hbounded : ∀ M : ℝ, ((fun x : Space m => x j) '' E ∩ Set.Iic M).Finite)
    (hfiber : ∀ a : ℝ, {x : Space m | x ∈ E ∧ x j = a}.Finite) :
    Retest.PrefixLeftFinite (exponentOfCoordinates m '' E) := by
  classical
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      by_cases hj0 : j = 0
      · subst j
        constructor
        · intro M
          have heq : Retest.headSupport (exponentOfCoordinates (m + 1) '' E) =
              (fun x : Space (m + 1) => x 0) '' E := by
            ext a
            constructor
            · rintro ⟨e, ⟨x, hx, hxe⟩, hea⟩
              subst e
              exact ⟨x, hx, by simpa [exponentOfCoordinates, ofLex_toLex] using hea⟩
            · rintro ⟨x, hx, hxa⟩
              refine ⟨exponentOfCoordinates (m + 1) x, ⟨x, hx, rfl⟩, ?_⟩
              simpa [exponentOfCoordinates, ofLex_toLex] using hxa
          rw [heq]
          exact hbounded M
        · intro a
          apply Retest.PrefixLeftFinite.of_finite
          apply (((hfiber a).image Fin.tail).image (exponentOfCoordinates m)).subset
          intro x hx
          change toLex (a, x) ∈ exponentOfCoordinates (m + 1) '' E at hx
          rcases hx with ⟨y, hy, hxy⟩
          have hp : (y 0, exponentOfCoordinates m (Fin.tail y)) = (a, x) := by
            simpa [exponentOfCoordinates] using congrArg ofLex hxy
          rcases Prod.mk.inj hp with ⟨hy0, hytail⟩
          exact ⟨Fin.tail y, ⟨y, ⟨hy, hy0⟩, rfl⟩, hytail⟩
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
        let j' : Fin m := ⟨j.val - 1, by omega⟩
        have hj' : j'.succ = j := by
          apply Fin.ext
          simp [j']
          omega
        have hhead : ∀ M : ℝ,
            (Retest.headSupport (exponentOfCoordinates (m + 1) '' E) ∩
              Set.Iic M).Finite := by
          intro M
          apply (Set.finite_singleton (0 : ℝ)).subset
          intro a ha
          rcases ha.1 with ⟨e, he, rfl⟩
          rcases he with ⟨x, hx, rfl⟩
          have h0j : (0 : Fin (m + 1)) < j := hjpos
          simpa [exponentOfCoordinates] using hzero x hx 0 h0j
        have htail : ∀ a : ℝ,
            Retest.PrefixLeftFinite
              (Retest.tailSupport (exponentOfCoordinates (m + 1) '' E) a) := by
          intro a
          by_cases ha : a = 0
          · subst a
            have hzero' : ∀ x ∈ Fin.tail '' E, ∀ i : Fin m, i < j' → x i = 0 := by
              intro x hx i hi
              rcases hx with ⟨y, hy, rfl⟩
              have his : i.succ < j := by
                rw [← hj']
                exact Fin.succ_lt_succ_iff.mpr hi
              simpa [Fin.tail] using hzero y hy i.succ his
            have hbounded' : ∀ M : ℝ,
                ((fun x : Space m => x j') '' (Fin.tail '' E) ∩ Set.Iic M).Finite := by
              intro M
              have himage : (fun x : Space m => x j') '' (Fin.tail '' E) ⊆
                  (fun x : Space (m + 1) => x j) '' E := by
                rintro a ⟨x, ⟨y, hy, rfl⟩, rfl⟩
                refine ⟨y, hy, ?_⟩
                simpa [Fin.tail, ← hj']
              exact (hbounded M).subset fun _ ⟨ha, haM⟩ => ⟨himage ha, haM⟩
            have hfiber' : ∀ a : ℝ,
                {x : Space m | x ∈ Fin.tail '' E ∧ x j' = a}.Finite := by
              intro a
              apply ((hfiber a).image Fin.tail).subset
              rintro x ⟨⟨y, hy, rfl⟩, hya⟩
              refine ⟨y, ⟨hy, ?_⟩, rfl⟩
              simpa [Fin.tail, ← hj'] using hya
            have hrecursive := ih (Fin.tail '' E) j' hzero' hbounded' hfiber'
            apply hrecursive.mono
            intro x hx
            change toLex (0, x) ∈ exponentOfCoordinates (m + 1) '' E at hx
            rcases hx with ⟨y, hy, hxy⟩
            have hp : (y 0, exponentOfCoordinates m (Fin.tail y)) = (0, x) := by
              simpa [exponentOfCoordinates] using congrArg ofLex hxy
            rcases Prod.mk.inj hp with ⟨hy0, hytail⟩
            exact ⟨Fin.tail y, ⟨y, hy, rfl⟩, hytail⟩
          · apply Retest.PrefixLeftFinite.mono
              (Retest.PrefixLeftFinite.of_finite Set.finite_empty)
            intro x hx
            change toLex (a, x) ∈ exponentOfCoordinates (m + 1) '' E at hx
            rcases hx with ⟨y, hy, hxy⟩
            have hp : (y 0, exponentOfCoordinates m (Fin.tail y)) = (a, x) := by
              simpa [exponentOfCoordinates] using congrArg ofLex hxy
            rcases Prod.mk.inj hp with ⟨hy0, _⟩
            exact ha (hy0.symm.trans (hzero y hy 0 hjpos))
        exact ⟨hhead, htail⟩

private theorem separatedClosure_mem_word {R : Set ℝ} {x : ℝ}
    (hx : x ∈ AddSubmonoid.closure R) :
    ∃ w : List ℝ, (∀ a ∈ w, a ∈ R) ∧ w.sum = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact ⟨[x], by simp [hx], by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add x y hx hy ihx ihy =>
      rcases ihx with ⟨u, hu, rfl⟩
      rcases ihy with ⟨v, hv, rfl⟩
      refine ⟨u ++ v, ?_, by simp⟩
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hu a ha
      · exact hv a ha

private theorem separatedClosure_below_finite {R : Set ℝ} (hR : R.Finite)
    (hpos : ∀ a ∈ R, 0 < a) (M : ℝ) :
    {x : ℝ | x ∈ AddSubmonoid.closure R ∧ x ≤ M}.Finite := by
  classical
  have hlocal : ∀ B : ℝ, (R ∩ Set.Iic B).Finite := fun B => hR.subset inter_subset_left
  have hwords := Retest.finite_realWordsBelow hlocal hpos M
  refine (hwords.image List.sum).subset ?_
  intro x hx
  rcases hx with ⟨hcl, hxm⟩
  obtain ⟨w, hw, hsum⟩ := separatedClosure_mem_word hcl
  have hwM : w.sum ≤ M := by simpa [hsum] using hxm
  exact ⟨w, ⟨hw, hwM⟩, hsum⟩

private theorem leadIndex_eq_coe_of_first {m : ℕ} (v : Space m) (i : Fin m)
    (hzero : ∀ j : Fin m, j < i → v j = 0) (hval : v i ≠ 0) :
    leadIndex v = (i : WithTop (Fin m)) := by
  classical
  unfold leadIndex
  let s : Finset (Fin m) := Finset.univ.filter (fun j => v j ≠ 0)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩
  have hs : s.Nonempty := ⟨i, hi⟩
  have hge : i ≤ s.min' hs := by
    by_contra hnot
    have hlt : s.min' hs < i := lt_of_not_ge hnot
    have hmem := Finset.min'_mem s hs
    have hvzero := hzero (s.min' hs) hlt
    exact (Finset.mem_filter.mp hmem).2 hvzero
  have hmin : s.min' hs = i := le_antisymm (Finset.min'_le s i hi) hge
  change s.min = (i : WithTop (Fin m))
  rw [← Finset.coe_min' hs, hmin]

private theorem separated_coord_zero_before_lead {m : ℕ} (v : Space m) {i j : Fin m}
    (hidx : leadIndex v = (j : WithTop (Fin m))) (hij : i < j) : v i = 0 := by
  classical
  by_contra hne
  let s : Finset (Fin m) := Finset.univ.filter (fun l => v l ≠ 0)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hs : s.Nonempty := ⟨i, hi⟩
  have hmin : s.min' hs = j := by
    apply WithTop.coe_injective
    have hidx' : s.min = (j : WithTop (Fin m)) := by
      simpa [leadIndex, s] using hidx
    rw [← Finset.coe_min' hs] at hidx'
    exact hidx'
  have hle : j ≤ i := by
    rw [← hmin]
    exact Finset.min'_le s i hi
  exact (not_le_of_gt hij) hle

private lemma separated_detuning_index (X : MixedSeparatedChart G c₀ word A) :
    leadIndex (mixedDetuningCoeff A c₀) =
      (mixedDetuningNode A c₀ : WithTop (Fin m)) := by
  cases hidx : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
      have hnode : mixedDetuningNode A c₀ = mixedLeadNode A := by
        unfold mixedDetuningNode
        rw [hidx, ← WithTop.none_eq_top]
        rfl
      have hlt := X.detuning_lead
      rw [hnode] at hlt
      exact (lt_irrefl _ hlt).elim
  | coe j =>
      have hnode : mixedDetuningNode A c₀ = j := by
        unfold mixedDetuningNode
        rw [hidx, ← WithTop.some_eq_coe]
        rfl
      rw [hnode]

private lemma separated_detuning_zero_at_lead (X : MixedSeparatedChart G c₀ word A) :
    mixedDetuningCoeff A c₀ (mixedLeadNode A) = 0 :=
  separated_coord_zero_before_lead _ (separated_detuning_index X) X.detuning_lead

private lemma separated_clock0_at_lead (X : MixedSeparatedChart G c₀ word A) :
    clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = mixedLeadCoeff A := by
  have hp := (mixed_first_clock_primary A).choose_spec
  rw [hp]
  rfl

private theorem separated_primary_leading_limit (P : PrimaryCombination D) (i : Fin m)
    (hi : 0 < P.coefficient i) (hbefore : ∀ j, j < i → P.coefficient j = 0) :
    Tendsto (fun q => P.eval (D.reference q) / D.scale (D.reference q) i)
      atTop (𝓝 (P.coefficient i)) := by
  have hscale_pos : ∀ q j, 0 < D.scale (D.reference q) j := by
    intro q j
    rw [← congrFun (D.reference_scale q) j]
    exact D.flag.positive q j
  have hdiv : Tendsto (fun q => D.scale (D.reference q) i) atTop atTop := by
    have heq : (fun q => D.scale (D.reference q) i) = fun q => D.flag.scale q i := by
      funext q
      exact (congrFun (D.reference_scale q) i).symm
    rw [heq]
    exact D.flag.diverges i
  have hratio : ∀ j, i < j →
      Tendsto (fun q => D.scale (D.reference q) j / D.scale (D.reference q) i)
        atTop (𝓝 0) := by
    intro j hij
    have heq :
        (fun q => D.scale (D.reference q) j / D.scale (D.reference q) i) =
          fun q => D.flag.scale q j / D.flag.scale q i := by
      funext q
      rw [← congrFun (D.reference_scale q) j, ← congrFun (D.reference_scale q) i]
    rw [heq]
    exact D.flag.hierarchy i j hij
  have hterm : ∀ j : Fin m,
      Tendsto (fun q => P.coefficient j * D.scale (D.reference q) j /
          D.scale (D.reference q) i)
        atTop (𝓝 (if j = i then P.coefficient i else 0)) := by
    intro j
    rcases lt_trichotomy j i with hji | hji | hij
    · simpa [hbefore j hji, ne_of_lt hji] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · subst j
      have heq :
          (fun q => P.coefficient i * D.scale (D.reference q) i /
              D.scale (D.reference q) i) = fun _ : ℕ => P.coefficient i := by
        funext q
        exact mul_div_cancel_right₀ (P.coefficient i) (ne_of_gt (hscale_pos q i))
      simpa [heq] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => P.coefficient i) atTop
          (𝓝 (P.coefficient i)))
    · simpa [ne_of_gt hij, mul_div_assoc] using
        (hratio j hij).const_mul (P.coefficient j)
  have hsum : Tendsto (fun q => ∑ j,
      P.coefficient j * D.scale (D.reference q) j / D.scale (D.reference q) i)
      atTop (𝓝 (∑ j, if j = i then P.coefficient i else 0)) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hprimary : Tendsto
      (fun q => (∑ j, P.coefficient j * D.scale (D.reference q) j) /
        D.scale (D.reference q) i)
      atTop (𝓝 (P.coefficient i)) := by
    have heq :
        (fun q => (∑ j, P.coefficient j * D.scale (D.reference q) j) /
          D.scale (D.reference q) i) =
        fun q => ∑ j, P.coefficient j * D.scale (D.reference q) j /
          D.scale (D.reference q) i := by
      funext q
      calc
        _ = (∑ j, P.coefficient j * D.scale (D.reference q) j) *
            (D.scale (D.reference q) i)⁻¹ := by rw [div_eq_mul_inv]
        _ = ∑ j, (P.coefficient j * D.scale (D.reference q) j) *
            (D.scale (D.reference q) i)⁻¹ := by rw [Finset.sum_mul]
        _ = _ := by simp only [div_eq_mul_inv]
    rw [heq]
    have hRHS : (∑ j : Fin m, if j = i then P.coefficient i else (0 : ℝ)) =
        P.coefficient i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi_not
        exact (hi_not (Finset.mem_univ i)).elim
    rw [← hRHS]
    exact hsum
  have hordinary_bound : ∀ᶠ q in atTop,
      |P.ordinary.value (fun j => D.reference q (Fin.castAdd k j))| ≤ P.ordinary.bound :=
    Filter.Eventually.of_forall fun q => P.ordinary.bounded _ (D.reference_ordinary q)
  have hordinary : Tendsto
      (fun q => P.ordinary.value (fun j => D.reference q (Fin.castAdd k j)) /
        D.scale (D.reference q) i)
      atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (hordinary_bound.mono fun q hq => (abs_le.mp hq).1)
      (hordinary_bound.mono fun q hq => (abs_le.mp hq).2)
      hdiv
  have heval : (fun q => P.eval (D.reference q) / D.scale (D.reference q) i) =
      fun q =>
        (∑ j, P.coefficient j * D.scale (D.reference q) j) /
            D.scale (D.reference q) i +
          P.ordinary.value (fun j => D.reference q (Fin.castAdd k j)) /
            D.scale (D.reference q) i := by
    funext q
    simp [PrimaryCombination.eval, add_div]
  rw [heval]
  simpa using hprimary.add hordinary

private lemma separated_rates_positive (X : MixedSeparatedChart G c₀ word A) :
    (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j := by
  have hclock0 : clockCoefficients (A.clockExpression 0) (mixedLeadNode A) =
      mixedLeadCoeff A := separated_clock0_at_lead X
  have hclock0pos : 0 < clockCoefficients (A.clockExpression 0) (mixedLeadNode A) := by
    rw [hclock0]
    exact mixedLeadCoeff_pos A
  have hdetzero : mixedDetuningCoeff A c₀ (mixedLeadNode A) = 0 :=
    separated_detuning_zero_at_lead X
  have hclock1 : clockCoefficients (A.clockExpression 1) (mixedLeadNode A) =
      c₀ * clockCoefficients (A.clockExpression 0) (mixedLeadNode A) := by
    have hz : clockCoefficients (A.clockExpression 1) (mixedLeadNode A) -
        c₀ * clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = 0 := by
      simpa [mixedDetuningCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hdetzero
    exact sub_eq_zero.mp hz
  have hclock1pos : 0 < clockCoefficients (A.clockExpression 1) (mixedLeadNode A) := by
    rw [hclock1]
    exact mul_pos X.ratio_pos hclock0pos
  by_cases hd : S.damped = true
  · rcases S.damped_rates hd with ⟨hleft, hright⟩
    constructor
    · intro j
      rcases hleft j with ⟨hslope, hintercept, _⟩
      have hpos : 0 < (S.left.intercept j : ℝ) := by exact_mod_cast hintercept
      simpa [MixedRateList.rate, hslope] using hpos
    · intro j
      rcases hright j with ⟨hslope, hintercept, _⟩
      have hpos : 0 < (S.right.intercept j : ℝ) := by exact_mod_cast hintercept
      simpa [MixedRateList.rate, hslope] using hpos
  · have hfalse : S.damped = false := by cases hs : S.damped <;> simp_all
    obtain ⟨r₀, hr₀⟩ := mixed_first_clock_primary A
    obtain ⟨r₁, hr₁⟩ : ∃ r, A.clockExpression 1 = .primary r := by
      have hprimary := A.large_clock_regime.2.1
      cases hc : A.clockExpression 1 with
      | primary r => exact ⟨r, rfl⟩
      | ordinary v =>
          exfalso
          simpa [hc, ClockExpression.IsPrimary] using hprimary
    let P₀ := A.primary r₀
    let P₁ := A.primary r₁
    have hP₀lead : P₀.coefficient (mixedLeadNode A) = mixedLeadCoeff A := by
      have h := separated_clock0_at_lead X
      simpa [P₀, hr₀, clockCoefficients] using h
    have hP₁lead : P₁.coefficient (mixedLeadNode A) = c₀ * mixedLeadCoeff A := by
      have h := hclock1
      rw [hr₁, hr₀] at h
      simpa [P₁, P₀, clockCoefficients, hP₀lead] using h
    have hP₀before : ∀ l, l < mixedLeadNode A → P₀.coefficient l = 0 := by
      intro l hl
      have h := X.clock_lead 0 l hl
      simpa [P₀, hr₀, clockCoefficients] using h
    have hP₁before : ∀ l, l < mixedLeadNode A → P₁.coefficient l = 0 := by
      intro l hl
      have h := X.clock_lead 1 l hl
      simpa [hr₁, clockCoefficients] using h
    have hP₀lim := separated_primary_leading_limit P₀ (mixedLeadNode A)
      (by rw [hP₀lead]; exact mixedLeadCoeff_pos A) hP₀before
    have hP₁lim := separated_primary_leading_limit P₁ (mixedLeadNode A)
      (by rw [hP₁lead]; exact mul_pos X.ratio_pos (mixedLeadCoeff_pos A)) hP₁before
    have hnormalizedRatio : Tendsto
        (fun q => (P₁.eval (D.reference q) / D.scale (D.reference q) (mixedLeadNode A)) /
          (P₀.eval (D.reference q) / D.scale (D.reference q) (mixedLeadNode A)))
        atTop (𝓝 c₀) := by
      have h := hP₁lim.div hP₀lim
        (ne_of_gt (by rw [hP₀lead]; exact mixedLeadCoeff_pos A))
      change Tendsto
        (fun q => (P₁.eval (D.reference q) / D.scale (D.reference q) (mixedLeadNode A)) /
          (P₀.eval (D.reference q) / D.scale (D.reference q) (mixedLeadNode A)))
        atTop (𝓝 (P₁.coefficient (mixedLeadNode A) / P₀.coefficient (mixedLeadNode A))) at h
      have hvalue : P₁.coefficient (mixedLeadNode A) /
          P₀.coefficient (mixedLeadNode A) = c₀ := by
        rw [hP₁lead, hP₀lead]
        exact mul_div_cancel_right₀ c₀ (ne_of_gt (mixedLeadCoeff_pos A))
      simpa [hvalue] using h
    have hratioEq :
        (fun q => (PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q)) /
          (PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q))) =
        (fun q => (P₁.eval (D.reference q) / D.scale (D.reference q) (mixedLeadNode A)) /
          (P₀.eval (D.reference q) / D.scale (D.reference q) (mixedLeadNode A))) := by
      funext q
      have hx : D.reference q ∈ D.domain := ⟨D.reference_ordinary q, D.reference_free q⟩
      have h0P : (PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)) =
          P₀.eval (D.reference q) := by
        simpa [ClockExpression.eval, P₀, hr₀] using A.clock_identity (D.reference q) hx 0
      have h1P : (PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q)) =
          P₁.eval (D.reference q) := by
        simpa [ClockExpression.eval, P₁, hr₁] using A.clock_identity (D.reference q) hx 1
      rw [h1P, h0P]
      have hZ : 0 < D.scale (D.reference q) (mixedLeadNode A) := by
        rw [← congrFun (D.reference_scale q) (mixedLeadNode A)]
        exact D.flag.positive q (mixedLeadNode A)
      by_cases hP : P₀.eval (D.reference q) = 0
      · simp [hP, ne_of_gt hZ]
      · field_simp [hP, ne_of_gt hZ]
        <;> ring
    have hratioLimit : Tendsto
        (fun q => (PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q)) /
          (PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
        atTop (𝓝 c₀) := by
      rw [hratioEq]
      exact hnormalizedRatio
    have hlargeLimit := A.large_clock_regime.2.2.2.2.1 hfalse
    have hc₀ : c₀ = S.slopeLimit := tendsto_nhds_unique hratioLimit hlargeLimit
    have hpositive := S.positive_limit_rates hfalse (by simpa [hc₀] using X.ratio_pos)
    constructor
    · intro j
      simpa [MixedRateList.rate, hc₀] using hpositive.1 j
    · intro j
      simpa [MixedRateList.rate, hc₀] using hpositive.2 j

private def separatedRateSet (S : MixedSpec) (c₀ : ℝ) : Set ℝ :=
  (Set.range (S.left.rate c₀) ∪ Set.range (S.right.rate c₀)) ∪ {c₀}

private lemma separatedRateSet_finite (S : MixedSpec) (c₀ : ℝ) :
    (separatedRateSet S c₀).Finite := by
  unfold separatedRateSet
  exact ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_singleton _)

private lemma separatedRateSet_positive (X : MixedSeparatedChart G c₀ word A)
    {r : ℝ} (hr : r ∈ separatedRateSet S c₀) : 0 < r := by
  rcases hr with hleft | hright
  · rcases hleft with hleft | hright
    · rcases hleft with ⟨j, rfl⟩
      exact (separated_rates_positive X).1 j
    · rcases hright with ⟨j, rfl⟩
      exact (separated_rates_positive X).2 j
  · rcases Set.mem_singleton_iff.mp hright with rfl
    exact X.ratio_pos

private lemma separated_nat_mul_mem_closure {R : Set ℝ} {r : ℝ} (hr : r ∈ R) (q : ℕ) :
    (q : ℝ) * r ∈ AddSubmonoid.closure R := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.cast_succ, add_mul]
      exact (AddSubmonoid.closure R).add_mem ih (by simpa using AddSubmonoid.subset_closure hr)

private lemma separated_left_action (S : MixedSpec) (c₀ : ℝ) (μ : MixedFastIndex S) :
    (mixedLeftCost S false μ : ℝ) + c₀ * (mixedLeftCost S true μ : ℝ) =
      ∑ j : Fin S.left.count,
        S.left.rate c₀ j * (μ (Fin.castAdd S.right.count j) : ℝ) := by
  simp only [mixedLeftCost, MixedRateList.rate]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private lemma separated_right_action (S : MixedSpec) (c₀ : ℝ) (μ : MixedFastIndex S) :
    (mixedRightCost S false μ : ℝ) + c₀ * (mixedRightCost S true μ : ℝ) =
      ∑ j : Fin S.right.count,
        S.right.rate c₀ j * (μ (Fin.natAdd S.left.count j) : ℝ) := by
  simp only [mixedRightCost, MixedRateList.rate]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private lemma separated_homogeneous_child_sum {T : OrderedMixedTree S}
    (g : Fin (T.eventCount + 1)) (p : Fin T.eventCount)
    (children : List (Option (Fin T.eventCount))) :
    (children.map (fun child => match child with
      | none => if g.val ≤ p.val then (1 : ℚ) else 0
      | some i => if i.val < g.val ∧ g.val ≤ p.val then (1 : ℚ) else 0)).sum =
    (children.countP (fun child => match child with
      | none => g.val ≤ p.val
      | some i => i.val < g.val ∧ g.val ≤ p.val) : ℚ) := by
  classical
  induction children with
  | nil => simp
  | cons child children ih =>
      cases child <;> simp [ih, List.countP_cons] <;> ring

private lemma separated_homogeneousCost_nat {T : OrderedMixedTree S} (g : Fin (T.eventCount + 1)) :
    ∃ q : ℕ, T.homogeneousCost g = (q : ℚ) := by
  classical
  refine ⟨(if g.val = T.eventCount then 1 else 0) +
    ∑ p : Fin T.eventCount, (T.children p).countP (fun child => match child with
      | none => g.val ≤ p.val
      | some i => i.val < g.val ∧ g.val ≤ p.val), ?_⟩
  unfold OrderedMixedTree.homogeneousCost
  rw [show (if g.val = T.eventCount then (1 : ℚ) else 0) =
      ((if g.val = T.eventCount then 1 else 0 : ℕ) : ℚ) by split_ifs <;> norm_num]
  have hlist : ∀ p : Fin T.eventCount,
      ((T.children p).map (fun child => match child with
        | none => if g.val ≤ p.val then (1 : ℚ) else 0
        | some i => if i.val < g.val ∧ g.val ≤ p.val then (1 : ℚ) else 0)).sum =
      ((T.children p).countP (fun child => match child with
        | none => g.val ≤ p.val
        | some i => i.val < g.val ∧ g.val ≤ p.val) : ℚ) := by
    intro p
    exact separated_homogeneous_child_sum (T := T) g p (T.children p)
  have hlistsum :
      (∑ p : Fin T.eventCount,
        ((T.children p).map (fun child => match child with
          | none => if g.val ≤ p.val then (1 : ℚ) else 0
          | some i => if i.val < g.val ∧ g.val ≤ p.val then (1 : ℚ) else 0)).sum) =
      ∑ p : Fin T.eventCount,
        ((T.children p).countP (fun child => match child with
          | none => g.val ≤ p.val
          | some i => i.val < g.val ∧ g.val ≤ p.val) : ℚ) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact hlist p
  calc
    ((if g.val = T.eventCount then 1 else 0 : ℕ) : ℚ) +
        ∑ p : Fin T.eventCount,
          ((T.children p).map (fun child => match child with
            | none => if g.val ≤ p.val then (1 : ℚ) else 0
            | some i => if i.val < g.val ∧ g.val ≤ p.val then (1 : ℚ) else 0)).sum
        = ((if g.val = T.eventCount then 1 else 0 : ℕ) : ℚ) +
          ∑ p : Fin T.eventCount,
            ((T.children p).countP (fun child => match child with
              | none => g.val ≤ p.val
              | some i => i.val < g.val ∧ g.val ≤ p.val) : ℚ) := by
            exact congrArg (fun z : ℚ => ((if g.val = T.eventCount then 1 else 0 : ℕ) : ℚ) + z)
              hlistsum
    _ = ((if g.val = T.eventCount then 1 else 0 : ℕ) +
        ∑ p : Fin T.eventCount, (T.children p).countP (fun child => match child with
          | none => g.val ≤ p.val
          | some i => i.val < g.val ∧ g.val ≤ p.val) : ℕ) := by simp

private lemma separated_mainCost_eq (X : MixedSeparatedChart G c₀ word A)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    mixedMainCost T.cost c₀ g =
      (∑ p : Fin T.eventCount, if g.val ≤ p.val then
        ∑ j : Fin S.left.count,
          S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)
        else ∑ j : Fin S.right.count,
          S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ)) +
      (if S.damped then c₀ * (T.homogeneousCost g : ℚ) else 0) := by
  have hsum :
      (∑ p : Fin T.eventCount,
        ((if g.val ≤ p.val then mixedLeftCost S false (T.index p)
          else mixedRightCost S false (T.index p) : ℚ) : ℝ)) +
        c₀ * (∑ p : Fin T.eventCount,
          ((if g.val ≤ p.val then mixedLeftCost S true (T.index p)
            else mixedRightCost S true (T.index p) : ℚ) : ℝ)) =
      ∑ p : Fin T.eventCount, if g.val ≤ p.val then
        ∑ j : Fin S.left.count,
          S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)
        else ∑ j : Fin S.right.count,
          S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : g.val ≤ p.val
    · simp [h]
      exact separated_left_action S c₀ (T.index p)
    · simp [h]
      exact separated_right_action S c₀ (T.index p)
  simp only [mixedMainCost, OrderedMixedTree.cost, Rat.cast_sum, Rat.cast_add]
  push_cast
  by_cases hd : S.damped
  · simp only [hd]
    rw [mul_add, ← add_assoc, hsum]
    simp
  · simpa [hd] using hsum

private lemma separated_mainCost_mem_closure (X : MixedSeparatedChart G c₀ word A)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    mixedMainCost T.cost c₀ g ∈ AddSubmonoid.closure (separatedRateSet S c₀) := by
  rw [separated_mainCost_eq X T g]
  apply AddSubmonoid.add_mem
  · apply (AddSubmonoid.closure (separatedRateSet S c₀)).sum_mem
    intro p hp
    split_ifs with h
    · apply (AddSubmonoid.closure (separatedRateSet S c₀)).sum_mem
      intro j hj
      have hr : S.left.rate c₀ j ∈ separatedRateSet S c₀ := by
        simp [separatedRateSet]
      simpa [mul_comm] using separated_nat_mul_mem_closure hr
        (T.index p (Fin.castAdd S.right.count j))
    · apply (AddSubmonoid.closure (separatedRateSet S c₀)).sum_mem
      intro j hj
      have hr : S.right.rate c₀ j ∈ separatedRateSet S c₀ := by
        simp [separatedRateSet]
      simpa [mul_comm] using separated_nat_mul_mem_closure hr
        (T.index p (Fin.natAdd S.left.count j))
  · by_cases hd : S.damped
    · simp [hd]
      obtain ⟨q, hq⟩ := separated_homogeneousCost_nat (S := S) g
      rw [hq]
      simpa [mul_comm] using separated_nat_mul_mem_closure
        (by simp [separatedRateSet]) q
    · simp [hd]

private lemma separated_treeCharge_below_finite (X : MixedSeparatedChart G c₀ word A)
    (M : ℝ) :
    {ν : ℝ | ν ∈ mixedTreeChargeSet S c₀ ∧ ν ≤ M}.Finite := by
  classical
  let R := separatedRateSet S c₀
  have hRfin : R.Finite := separatedRateSet_finite S c₀
  have hRpos : ∀ r ∈ R, 0 < r := fun r hr => separatedRateSet_positive X hr
  have hclosure := separatedClosure_below_finite hRfin hRpos M
  apply hclosure.subset
  intro ν hν
  rcases hν with ⟨⟨T, hνT⟩, hνM⟩
  have hcost : ∃ g : Fin (T.eventCount + 1), mixedMainCost T.cost c₀ g = ν := by
    simpa [mixedMainCharges] using hνT
  rcases hcost with ⟨g, rfl⟩
  exact ⟨separated_mainCost_mem_closure X T g, hνM⟩

private lemma separated_mainChargeSet_below_finite (X : MixedSeparatedChart G c₀ word A)
    (M : ℝ) :
    {ν : ℝ | ν ∈ mixedMainChargeSet S c₀ ∧ ν ≤ M}.Finite := by
  classical
  have htree := separated_treeCharge_below_finite X M
  have hspecial : ({(0 : ℝ), c₀} : Set ℝ).Finite :=
    (Set.finite_singleton c₀).insert 0
  refine (htree.union hspecial).subset ?_
  intro ν hν
  rcases hν with ⟨hcharge, hbound⟩
  change ν ∈ mixedTreeChargeSet S c₀ ∨ ν = 0 ∨ ν = c₀ at hcharge
  rcases hcharge with htree | hzero | hc
  · exact Set.mem_union_left _ ⟨htree, hbound⟩
  · exact Set.mem_union_right _ (by simp [hzero])
  · exact Set.mem_union_right _ (by simp [hc])

private def separatedFixedExponents : Set (Space m) :=
  (({F.coefficient (mixedLeadNode A)} ∪ {F.coefficient (mixedDetuningNode A c₀)}) ∪
    (fun l : Fin m => F.coefficient (mixedLeadNode A) - F.coefficient l) '' Set.univ) ∪
    (fun l : Fin m => F.coefficient (mixedDetuningNode A c₀) - F.coefficient l) '' Set.univ

private lemma separatedFixed_lead_mem :
    F.coefficient (mixedLeadNode A) ∈ separatedFixedExponents (F := F) (A := A) (c₀ := c₀) := by
  change F.coefficient (mixedLeadNode A) ∈
    (({F.coefficient (mixedLeadNode A)} ∪ {F.coefficient (mixedDetuningNode A c₀)}) ∪
      (fun l : Fin m => F.coefficient (mixedLeadNode A) - F.coefficient l) '' Set.univ) ∪
      (fun l : Fin m => F.coefficient (mixedDetuningNode A c₀) - F.coefficient l) '' Set.univ
  exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (by simp)))

private lemma separatedFixed_detuning_mem :
    F.coefficient (mixedDetuningNode A c₀) ∈
      separatedFixedExponents (F := F) (A := A) (c₀ := c₀) := by
  change F.coefficient (mixedDetuningNode A c₀) ∈
    (({F.coefficient (mixedLeadNode A)} ∪ {F.coefficient (mixedDetuningNode A c₀)}) ∪
      (fun l : Fin m => F.coefficient (mixedLeadNode A) - F.coefficient l) '' Set.univ) ∪
      (fun l : Fin m => F.coefficient (mixedDetuningNode A c₀) - F.coefficient l) '' Set.univ
  exact Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_right _ (by simp)))

private lemma separatedFixedExponents_finite :
    (separatedFixedExponents (F := F) (A := A) (c₀ := c₀)).Finite := by
  unfold separatedFixedExponents
  have hAB : ({F.coefficient (mixedLeadNode A)} ∪
      {F.coefficient (mixedDetuningNode A c₀)} : Set (Space m)).Finite :=
    (Set.finite_singleton _).union (Set.finite_singleton _)
  have hC : ((fun l : Fin m => F.coefficient (mixedLeadNode A) - F.coefficient l) ''
      (Set.univ : Set (Fin m))).Finite := by
    rw [Set.image_univ]
    exact Set.finite_range _
  have hD : ((fun l : Fin m => F.coefficient (mixedDetuningNode A c₀) - F.coefficient l) ''
      (Set.univ : Set (Fin m))).Finite := by
    rw [Set.image_univ]
    exact Set.finite_range _
  exact (hAB.union hC).union hD

private lemma separated_nonclock_exponent_mem_fixed (X : MixedSeparatedChart G c₀ word A)
    (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2))
    (ht : ¬ t.val < Q) :
    mixedSepExponent A c₀ 1 Q dec t ∈ separatedFixedExponents (F := F) (A := A) (c₀ := c₀) := by
  classical
  simp only [mixedSepExponent, dif_neg ht]
  by_cases hQ : t.val = Q
  · simp only [hQ]
    exact separatedFixed_lead_mem
  · simp only [hQ]
    by_cases h1 : t.val < Q + 1 + m
    · simp only [h1]
      by_cases hi : (mixedLeadNode A).val < t.val - (Q + 1)
      · simp only [hi]
        let l : Fin m := ⟨t.val - (Q + 1), by omega⟩
        have hmem : F.coefficient (mixedLeadNode A) - F.coefficient l ∈
            (fun l : Fin m => F.coefficient (mixedLeadNode A) - F.coefficient l) '' Set.univ :=
          ⟨l, Set.mem_univ _, rfl⟩
        exact Set.mem_union_left _ (Set.mem_union_right _ hmem)
      · simp only [hi]
        exact separatedFixed_lead_mem
    · simp only [h1]
      by_cases hmid : t.val = Q + 1 + m
      · simp only [hmid]
        exact separatedFixed_detuning_mem
      · simp only [hmid]
        by_cases h2 : t.val < Q + 2 + 2 * m
        · simp only [h2]
          by_cases hi : (mixedDetuningNode A c₀).val < t.val - (Q + 2 + m)
          · simp only [hi]
            let l : Fin m := ⟨t.val - (Q + 2 + m), by omega⟩
            have hmem : F.coefficient (mixedDetuningNode A c₀) - F.coefficient l ∈
                (fun l : Fin m => F.coefficient (mixedDetuningNode A c₀) - F.coefficient l) '' Set.univ :=
              ⟨l, Set.mem_univ _, rfl⟩
            exact Set.mem_union_right _ hmem
          · simp only [hi]
            exact separatedFixed_lead_mem
        · simp only [h2]
          exact separatedFixed_lead_mem

private lemma separated_nonclock_exponent_irrelevant (ν : ℝ) (Q : ℕ)
    (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2))
    (ht : ¬ t.val < Q) :
    mixedSepExponent A c₀ ν Q dec t = mixedSepExponent A c₀ 1 Q dec t := by
  simp [mixedSepExponent, ht]

private lemma separatedExponent_lead_coordinate (X : MixedSeparatedChart G c₀ word A)
    (ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2)) :
    mixedSepExponent A c₀ ν Q dec t (mixedLeadNode A) =
      if t.val < Q ∧ ν ≠ 0 then ν * mixedLeadCoeff A else 0 := by
  classical
  have hclock0 := separated_clock0_at_lead X
  have hdet := separated_detuning_zero_at_lead X
  have hFi : F.coefficient (mixedLeadNode A) (mixedLeadNode A) = 0 :=
    F.triangular (mixedLeadNode A) (mixedLeadNode A) le_rfl
  have hFi' : F.coefficient (mixedDetuningNode A c₀) (mixedLeadNode A) = 0 :=
    F.triangular (mixedDetuningNode A c₀) (mixedLeadNode A) (le_of_lt X.detuning_lead)
  by_cases hQ : t.val < Q
  · by_cases hν : ν = 0
    · simp [mixedSepExponent, hQ, hν, hFi]
    · simp [mixedSepExponent, hQ, hν, hclock0, hdet, hFi, hFi',
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [mixedSepExponent, dif_neg hQ]
    by_cases hQeq : t.val = Q
    · simp [mixedSepExponent, hQ, hQeq, hFi]
    · simp only [hQeq, if_false]
      by_cases h1 : t.val < Q + 1 + m
      · simp only [h1]
        by_cases hi : (mixedLeadNode A).val < t.val - (Q + 1)
        · let l : Fin m := ⟨t.val - (Q + 1), by omega⟩
          have hil : mixedLeadNode A < l := Fin.lt_iff_val_lt_val.mpr hi
          have htail : F.coefficient l (mixedLeadNode A) = 0 :=
            F.triangular l (mixedLeadNode A) (le_of_lt hil)
          have htail' : F.coefficient ⟨t.val - (Q + 1), by omega⟩
              (mixedLeadNode A) = 0 := by simpa [l] using htail
          simp [mixedSepExponent, hQ, hQeq, h1, hi, hFi, htail']
        · simp [mixedSepExponent, hQ, hQeq, h1, hi, hFi]
      · simp only [h1, if_false]
        by_cases hmid : t.val = Q + 1 + m
        · have hnotQ : ¬ Q + 1 + m < Q := by omega
          simp [mixedSepExponent, hQ, hQeq, h1, hmid, hnotQ, hFi']
        · simp only [hmid, if_false]
          by_cases h2 : t.val < Q + 2 + 2 * m
          · simp only [h2]
            by_cases hi : (mixedDetuningNode A c₀).val < t.val - (Q + 2 + m)
            · let l : Fin m := ⟨t.val - (Q + 2 + m), by omega⟩
              have hil' : mixedDetuningNode A c₀ < l := Fin.lt_iff_val_lt_val.mpr hi
              have hil : mixedLeadNode A < l := X.detuning_lead.trans hil'
              have htail : F.coefficient l (mixedLeadNode A) = 0 :=
                F.triangular l (mixedLeadNode A) (le_of_lt hil)
              have htail' : F.coefficient ⟨t.val - (Q + 2 + m), by omega⟩
                  (mixedLeadNode A) = 0 := by simpa [l] using htail
              simp [mixedSepExponent, hQ, hQeq, h1, hmid, h2, hi, hFi, hFi', htail']
            · simp [mixedSepExponent, hQ, hQeq, h1, hmid, h2, hi, hFi, hFi']
          · simp [mixedSepExponent, hQ, hQeq, h1, hmid, h2, hFi, hFi']

private lemma separatedExponent_before (X : MixedSeparatedChart G c₀ word A)
    (ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2))
    {l : Fin m} (hl : l < mixedLeadNode A) :
    mixedSepExponent A c₀ ν Q dec t l = 0 := by
  classical
  have hL : clockCoefficients (A.clockExpression 0) l = 0 := X.clock_lead 0 l hl
  have hW : clockCoefficients (A.clockExpression 1) l = 0 := X.clock_lead 1 l hl
  have hH : mixedDetuningCoeff A c₀ l = 0 := by
    simp [mixedDetuningCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hL, hW]
  have hFi : F.coefficient (mixedLeadNode A) l = 0 :=
    F.triangular (mixedLeadNode A) l (le_of_lt hl)
  have hFi' : F.coefficient (mixedDetuningNode A c₀) l = 0 :=
    F.triangular (mixedDetuningNode A c₀) l (le_of_lt (hl.trans X.detuning_lead))
  by_cases hQ : t.val < Q
  · by_cases hν : ν = 0
    · simp [mixedSepExponent, hQ, hν, hFi]
    · simp [mixedSepExponent, hQ, hν, hL, hH, hFi, hFi',
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [mixedSepExponent, dif_neg hQ]
    by_cases hQeq : t.val = Q
    · simp [mixedSepExponent, hQ, hQeq, hFi]
    · simp only [hQeq, if_false]
      by_cases h1 : t.val < Q + 1 + m
      · simp only [h1]
        by_cases hi : (mixedLeadNode A).val < t.val - (Q + 1)
        · let q : Fin m := ⟨t.val - (Q + 1), by omega⟩
          have hiq : mixedLeadNode A < q := Fin.lt_iff_val_lt_val.mpr hi
          have hlq : l ≤ q := le_of_lt (hl.trans hiq)
          have hq : F.coefficient q l = 0 := F.triangular q l hlq
          have hq' : F.coefficient ⟨t.val - (Q + 1), by omega⟩ l = 0 := by
            simpa [q] using hq
          simp [mixedSepExponent, hQ, hQeq, h1, hi, hFi, hq']
        · simp [mixedSepExponent, hQ, hQeq, h1, hi, hFi]
      · simp only [h1, if_false]
        by_cases hmid : t.val = Q + 1 + m
        · simp [mixedSepExponent, hQ, hQeq, h1, hmid, hFi']
        · simp only [hmid, if_false]
          by_cases h2 : t.val < Q + 2 + 2 * m
          · simp only [h2]
            by_cases hi : (mixedDetuningNode A c₀).val < t.val - (Q + 2 + m)
            · let q : Fin m := ⟨t.val - (Q + 2 + m), by omega⟩
              have hiq : mixedDetuningNode A c₀ < q := Fin.lt_iff_val_lt_val.mpr hi
              have hlq : l ≤ q := le_of_lt (hl.trans (X.detuning_lead.trans hiq))
              have hq : F.coefficient q l = 0 := F.triangular q l hlq
              have hq' : F.coefficient ⟨t.val - (Q + 2 + m), by omega⟩ l = 0 := by
                simpa [q] using hq
              simp [mixedSepExponent, hQ, hQeq, h1, hmid, h2, hi, hFi, hFi', hq']
            · simp [mixedSepExponent, hQ, hQeq, h1, hmid, h2, hi, hFi, hFi']
          · simp [mixedSepExponent, hQ, hQeq, h1, hmid, h2, hFi, hFi']

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

/- Proof sketch. As in the comparable mixed exponent monoid argument: generators positive
(`mixedSepExponent_positive`), node-`i` coordinate `ν A_L` for the clock slots and `0` otherwise; finitely many charges below
any bound and finitely many slots per charge. -/
theorem monoid_finite : Retest.PrefixLeftFinite (AddSubmonoid.closure {e | ∃ ν ∈ mixedMainChargeSet S c₀, ∃ hν : 0 ≤ ν,
    ∃ t, e = exponentOfCoordinates m ((X.baseRooms.presentation ν hν).exponent t)} : Set (Retest.FlagExponent m)) := by
  classical
  let E : Set (Space m) := {x | ∃ ν ∈ mixedMainChargeSet S c₀, ∃ hν : 0 ≤ ν, ∃ t,
    x = mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t}
  have hgen :
      {e | ∃ ν ∈ mixedMainChargeSet S c₀, ∃ hν : 0 ≤ ν,
        ∃ t, e = exponentOfCoordinates m ((X.baseRooms.presentation ν hν).exponent t)} =
      exponentOfCoordinates m '' E := by
    ext e
    constructor
    · rintro ⟨ν, hνS, hν, t, rfl⟩
      refine ⟨mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t,
        ⟨ν, hνS, hν, t, rfl⟩, ?_⟩
      rfl
    · rintro ⟨x, ⟨ν, hνS, hν, t, rfl⟩, rfl⟩
      exact ⟨ν, hνS, hν, t, rfl⟩
  have hzero : ∀ x ∈ E, ∀ l : Fin m, l < mixedLeadNode A → x l = 0 := by
    intro x hx l hl
    rcases hx with ⟨ν, hνS, hν, t, rfl⟩
    exact separatedExponent_before X ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t hl
  have hbounded : ∀ M : ℝ,
      ((fun x : Space m => x (mixedLeadNode A)) '' E ∩ Set.Iic M).Finite := by
    intro M
    let B : ℝ := max (M / mixedLeadCoeff A) 0
    let Cset : Set ℝ := {ν | ν ∈ mixedMainChargeSet S c₀ ∧ 0 ≤ ν ∧ ν ≤ B}
    let V : Set ℝ := {0} ∪ (fun ν : ℝ => ν * mixedLeadCoeff A) '' Cset
    have hcharges := separated_mainChargeSet_below_finite X B
    have hCset : Cset.Finite := by
      apply hcharges.subset
      intro ν hν
      exact ⟨hν.1, hν.2.2⟩
    have hV : V.Finite := (Set.finite_singleton (0 : ℝ)).union (hCset.image _)
    apply hV.subset
    rintro v ⟨⟨x, hx, rfl⟩, hv⟩
    rcases hx with ⟨ν, hνS, hν, t, rfl⟩
    have hcoord := separatedExponent_lead_coordinate X ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t
    change mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t
      (mixedLeadNode A) ≤ M at hv
    change mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t
      (mixedLeadNode A) ∈ V
    rw [hcoord] at hv
    rw [hcoord]
    by_cases hclock : t.val < X.baseRooms.size ν ∧ ν ≠ 0
    · have hmul : ν * mixedLeadCoeff A ≤ M := by simpa [hclock] using hv
      have hνB : ν ≤ B := by
        dsimp [B]
        exact ((le_div_iff₀ (mixedLeadCoeff_pos A)).2 hmul).trans (le_max_left _ _)
      have hmem : ν ∈ Cset := ⟨hνS, hν, hνB⟩
      simp only [if_pos hclock]
      change ν * mixedLeadCoeff A ∈
        ({0} ∪ (fun ν : ℝ => ν * mixedLeadCoeff A) '' Cset)
      exact Set.mem_union_right _ (Set.mem_image_of_mem _ hmem)
    · simp only [if_neg hclock]
      simp [V]
  have hfiber : ∀ a₀ : ℝ,
      {x : Space m | x ∈ E ∧ x (mixedLeadNode A) = a₀}.Finite := by
    intro a₀
    by_cases ha₀ : a₀ = 0
    · subst a₀
      apply separatedFixedExponents_finite.subset
      intro x hx
      rcases hx with ⟨hxE, hxi⟩
      rcases hxE with ⟨ν, hνS, hν, t, rfl⟩
      have hcoord := separatedExponent_lead_coordinate X ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t
      rw [hcoord] at hxi
      by_cases ht : t.val < X.baseRooms.size ν
      · by_cases hν0 : ν = 0
        · subst ν
          have heq : mixedSepExponent A c₀ 0 (X.baseRooms.size 0)
              (X.baseRooms.dec 0) t = F.coefficient (mixedLeadNode A) := by
            simp [mixedSepExponent, ht]
          rw [heq]
          exact separatedFixed_lead_mem (F := F) (A := A) (c₀ := c₀)
        · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
          have hmul : ν * mixedLeadCoeff A = 0 := by simpa [ht, hν0] using hxi
          have hmulne : ν * mixedLeadCoeff A ≠ 0 :=
            mul_ne_zero (ne_of_gt hνpos) (ne_of_gt (mixedLeadCoeff_pos A))
          exact False.elim (hmulne hmul)
      · rw [separated_nonclock_exponent_irrelevant ν (X.baseRooms.size ν)
          (X.baseRooms.dec ν) t ht]
        exact separated_nonclock_exponent_mem_fixed X (X.baseRooms.size ν)
          (X.baseRooms.dec ν) t ht
    · let ν₀ : ℝ := a₀ / mixedLeadCoeff A
      let Q₀ := X.baseRooms.size ν₀
      let V₀ : Set (Space m) := Set.range
        (fun t : Fin (Q₀ + 2 * m + 2) =>
          mixedSepExponent A c₀ ν₀ Q₀ (X.baseRooms.dec ν₀) t)
      have hV₀ : V₀.Finite := Set.finite_range _
      apply hV₀.subset
      intro x hx
      rcases hx with ⟨hxE, hxi⟩
      rcases hxE with ⟨ν, hνS, hν, t, rfl⟩
      have hcoord := separatedExponent_lead_coordinate X ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t
      rw [hcoord] at hxi
      have hclock : t.val < X.baseRooms.size ν ∧ ν ≠ 0 := by
        by_contra hnot
        simp [hnot] at hxi
        exact ha₀ hxi.symm
      have hmul : ν * mixedLeadCoeff A = a₀ := by simpa [hclock] using hxi
      have hνeq : ν = ν₀ := by
        dsimp [ν₀]
        calc
          ν = (ν * mixedLeadCoeff A) / mixedLeadCoeff A := by
            field_simp [ne_of_gt (mixedLeadCoeff_pos A)] <;> ring
          _ = a₀ / mixedLeadCoeff A := by rw [hmul]
      subst ν
      refine ⟨t, ?_⟩
      rfl
  rw [hgen]
  apply (separatedExponentImage_prefixLeftFinite E (mixedLeadNode A) hzero hbounded hfiber).addSubmonoid_closure
  intro e he
  rcases he with ⟨x, hx, rfl⟩
  rcases hx with ⟨ν, hνS, hν, t, rfl⟩
  exact mixedSepExponent_positive A c₀ X.baseRooms.detuning_lead hν (X.baseRooms.size ν) (X.baseRooms.dec ν) t

end MixedSeparatedChart

end Hilbert16.MixedLayers
