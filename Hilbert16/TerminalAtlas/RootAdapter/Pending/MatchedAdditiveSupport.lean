import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ExponentAdd
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.AdditivePrefixBranches
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditivePrefactors
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditiveRows
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedSupportContinuation
/-! # The support of the additive tree on a refined chart

A nonzero terminal coefficient comes from one prefactor shift and a sum of
argument exponents. So the retained shifts contain the support of the
terminal array. The refined shifts are the old ones extended by zero. A
choice of an inserted node gives the same shift as the choice of the unit
part.
Source: `03-separation.tex:62–76`, `06-additive.tex:1253–1269,1420–1430,1713–1748`,
`04-calculus.tex:1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.FlagSequences Hilbert16.CleanRoom Hilbert16.CleanRoom.Refinement
open scoped Pointwise

section OneChart

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A nonzero extraction has a matching order. -/
theorem exists_matches_of_paramExtract {E : FlagChartExtension D} (P : FlagPresentation E)
    (count : 0 < P.count) {f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ}
    {q : ComplexSpace (n + k) → ℂ} {j : ℕ} {hj : j ≤ m} {α : Space j} {x : ComplexSpace (n + k)}
    (nonzero : paramExtract P f q j hj α x ≠ 0) : ∃ β, P.Matches j hj α β := by
  obtain ⟨β, member, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  exact ⟨β, (mem_matchingFinset_iff P j hj α count β).mp member⟩

/-- The exponent encoding is additive on finite sums of multiples. -/
private theorem exponent_shift_sum {ι : Type} (s : Finset ι) (β : ι → ℕ) (e : ι → Space m)
    (ν : Space m) :
    exponentOfCoordinates m (ν + ∑ i ∈ s, β i • e i) =
      exponentOfCoordinates m ν + ∑ i ∈ s, β i • exponentOfCoordinates m (e i) := by
  let h : Space m →+ Retest.FlagExponent m :=
    AddMonoidHom.mk' (exponentOfCoordinates m) exponentOfCoordinates_add
  change h _ = h ν + ∑ i ∈ s, β i • h (e i)
  simp only [map_add, map_sum, map_nsmul]

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)

/-- An exponent matched after one prefactor shift is a retained shift. -/
theorem shift_mem_of_matches {ν μ : Space m}
    (prefactor : exponentOfCoordinates m μ ∈ additivePrefactorShifts hmodel X G word)
    {β : Fin (5 + 6 * m) → ℕ}
    (matched : (additiveGeomPresentation hmodel X G).Matches m le_rfl
      (ν - restrictSpacePrefix m le_rfl μ) β) :
    exponentOfCoordinates m ν ∈ additivePrefixShifts hmodel X G word := by
  have total : ν = μ + ∑ t, β t • additiveGeomExponent hmodel X G t := by
    funext l
    have entry : (∑ t, (β t : ℝ) * additiveGeomExponent hmodel X G t l) = ν l - μ l := matched.2 l
    rw [Pi.add_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, nsmul_eq_mul]
    linarith
  rw [total, exponent_shift_sum]
  exact Or.inr (Set.mem_add.mpr ⟨_, prefactor, _, AddSubmonoid.sum_mem _ fun t _ =>
    AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_range_self t)) _, rfl⟩)

/-- The retained shifts contain the support of the terminal array. -/
theorem additiveTerminalArray_support_subset :
    Function.support (additiveATerminalArray X.terminal G word sign).coeff ⊆
      additivePrefixShifts hmodel X G word := by
  intro e active
  obtain ⟨ν, rfl⟩ : ∃ ν : Space m, exponentOfCoordinates m ν = e :=
    ⟨exponentCoordinates m e, exponentOfCoordinates_coordinates m e⟩
  have value : ∃ z : ComplexSpace (n + k), additivePrefixValue hmodel X G word sign m le_rfl ν z ≠ 0 := by
    by_contra! vanishes
    apply active
    rw [additiveTerminalArray_coeff_eq_prefixValue hmodel X G word sign ν]
    have zero : (fun t : Space n => additivePrefixValue hmodel X G word sign m le_rfl ν
        (Fin.append (complexify t) (fun _ => (1 : ℂ)))) = fun _ => 0 := funext fun t => vanishes _
    rw [zero]
    unfold ordinaryGermAt
    rw [dite_eq_left analyticAt_const]
    exact Subtype.ext rfl
  obtain ⟨z, value⟩ := value
  have count : 0 < (additiveGeomPresentation hmodel X G).count :=
    Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 5 _)
  have outer : ¬ m ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) :=
    not_le.mpr (flagFirstIndex_lt_of_pos_local (outerLead_coeff_pos_local hmodel G).1)
  rcases hc : G.clockExpression 0 with r | v
  · have lead : ¬ m ≤ (primaryLead (G.primary r)).val := not_le.mpr (primaryLead (G.primary r)).isLt
    have inner : ¬ m ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r))) :=
      not_le.mpr (flagFirstIndex_lt_of_pos_local
        (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r))).1)
    rw [additivePrefixValue_primary_last hmodel X G word sign m le_rfl ν z hc
      (fun h => lead (h.trans (min_le_left _ _))) (fun h => outer h.2) lead inner] at value
    unfold largeTerms at value
    obtain ⟨π, member, value⟩ := Finset.exists_ne_zero_of_sum_ne_zero value
    obtain ⟨γ, -, value⟩ := Finset.exists_ne_zero_of_sum_ne_zero value
    obtain ⟨δ, -, value⟩ := Finset.exists_ne_zero_of_sum_ne_zero value
    obtain ⟨β, matched⟩ := exists_matches_of_paramExtract _ count (right_ne_zero_of_mul value)
    exact shift_mem_of_matches hmodel X G word
      (Or.inr ⟨r, sign, _, π, γ, δ, hc, member, rfl⟩) matched
  · rw [additivePrefixValue_ordinary_late hmodel X G word sign m le_rfl ν z hc outer] at value
    obtain ⟨π, member, value⟩ := Finset.exists_ne_zero_of_sum_ne_zero value
    obtain ⟨δ, -, value⟩ := Finset.exists_ne_zero_of_sum_ne_zero value
    obtain ⟨β, matched⟩ := exists_matches_of_paramExtract _ count (right_ne_zero_of_mul value)
    exact shift_mem_of_matches hmodel X G word
      (Or.inl (Or.inr ⟨sign, _, π, δ, member, rfl⟩)) matched

end OneChart

variable {a m n k M N L : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {F' : FlagSignature M L} {b : Space n} {b' : Space N}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {hmodel : IsAdditiveModel model} {A : PrimitiveFlagMap model D}
  {A' : PrimitiveFlagMap model D'} {node : Fin m ↪o Fin M}

theorem raise_eq_extendRow (v : Space m) :
    raiseExponent node (exponentOfCoordinates m v) = exponentOfCoordinates M (extendRow node v) := by
  rw [raiseExponent, exponentCoordinates_ofCoordinates]
  rfl

/-- The refined argument exponents generate the raised monoid. -/
theorem additiveGeomShifts_retest (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) :
    raiseExponent node '' additiveGeomShifts hmodel X A = additiveGeomShifts hmodel X A' := by
  have generators : raiseExponent node '' (range fun t =>
      exponentOfCoordinates m (additiveGeomExponent hmodel X A t)) =
      range fun t => exponentOfCoordinates M (additiveGeomExponent hmodel X A' t) := by
    have left : (range fun t => exponentOfCoordinates m (additiveGeomExponent hmodel X A t)) =
        exponentOfCoordinates m '' range (additiveGeomExponent hmodel X A) := range_comp _ _
    have right : (range fun t => exponentOfCoordinates M (additiveGeomExponent hmodel X A' t)) =
        exponentOfCoordinates M '' range (additiveGeomExponent hmodel X A') := range_comp _ _
    rw [left, right, additiveGeomExponent_range rows X, image_image, image_image]
    exact image_congr fun v _ => raise_eq_extendRow v
  have mapped := congrArg (fun S : AddSubmonoid (Retest.FlagExponent M) => (S : Set (Retest.FlagExponent M)))
    (AddMonoidHom.map_mclosure (raiseExponentAdd node)
      (range fun t => exponentOfCoordinates m (additiveGeomExponent hmodel X A t)))
  exact mapped.trans (congrArg (fun s : Set (Retest.FlagExponent M) =>
    (AddSubmonoid.closure s : Set (Retest.FlagExponent M))) generators)

/-- Each refined logarithm choice has the shift of an old one. -/
theorem exists_logChoiceShift {l : Fin m} {l' : Fin M}
    (row : F'.coefficient l' = extendRow node (F.coefficient l))
    (used : ∀ u, F.coefficient l u ≠ 0 → F'.coefficient (node u) = extendRow node (F.coefficient u))
    (o' : Option (Fin M)) :
    ∃ o : Option (Fin m), logChoiceShift F' l' o' = extendRow node (logChoiceShift F l o) := by
  cases o' with
  | none => exact ⟨none, by simp [logChoiceShift]⟩
  | some v =>
    by_cases kept : v ∈ range node
    · obtain ⟨u, rfl⟩ := kept
      exact ⟨some u, logChoiceShift_retain row used (some u)⟩
    · refine ⟨none, ?_⟩
      simp [logChoiceShift, row, extendRow_new node _ v kept]

theorem exists_boundedPrefactorShift (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) (n' : ℕ) (p : ℤ) {e : ℕ} (δ' : Fin e → Option (Fin M)) :
    ∃ δ : Fin e → Option (Fin m), boundedPrefactorShift hmodel X A' n' p δ' =
      extendRow node (boundedPrefactorShift hmodel X A n' p δ) := by
  choose δ same using fun t => exists_logChoiceShift rows.outerRow rows.used_row (δ' t)
  refine ⟨δ, ?_⟩
  unfold boundedPrefactorShift
  simp only [map_add, map_sub, map_smul, map_sum, chargeBaseShift_retest rows, rows.outerRow, same]

theorem exists_largePrefactorShift (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (old : A.clockExpression 0 = .primary r) (new : A'.clockExpression 0 = .primary r') (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ' : Fin π.2.2.1 → Option (Fin M)) (δ' : Fin π.2.2.2 → Option (Fin M)) :
    ∃ (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)),
      largePrefactorShift hmodel X A' r' n' π γ' δ' =
        extendRow node (largePrefactorShift hmodel X A r n' π γ δ) := by
  choose γ sameInner using fun t =>
    exists_logChoiceShift (rows.innerRow old new) rows.used_innerRow (γ' t)
  choose δ sameOuter using fun t => exists_logChoiceShift rows.outerRow rows.used_row (δ' t)
  refine ⟨γ, δ, ?_⟩
  unfold largePrefactorShift
  simp only [map_add, map_sub, map_smul, map_sum, chargeBaseShift_retest rows, rows.outerRow,
    rows.innerRow old new, sameInner, sameOuter]

/-- The refined prefactor shifts are the raised old ones. -/
theorem additivePrefactorShifts_retest (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) (word : List (Fin a)) :
    raiseExponent node '' additivePrefactorShifts hmodel X A word =
      additivePrefactorShifts hmodel X A' word := by
  ext e
  constructor
  · rintro ⟨_, (⟨sign, n', π, δ, member, rfl⟩ | ⟨sign, n', π, δ, member, rfl⟩) |
      ⟨r, sign, n', π, γ, δ, old, member, rfl⟩, rfl⟩
    · refine Or.inl (Or.inl ⟨sign, n', π, retainChoice node δ, member, ?_⟩)
      rw [boundedPrefactorShift_retest rows X, raise_eq_extendRow]
    · refine Or.inl (Or.inr ⟨sign, n', π, retainChoice node δ, member, ?_⟩)
      rw [boundedPrefactorShift_retest rows X, raise_eq_extendRow]
    · obtain ⟨r', new⟩ := rows.kind.mp ⟨r, old⟩
      refine Or.inr ⟨r', sign, n', π, retainChoice node γ, retainChoice node δ, new, member, ?_⟩
      rw [largePrefactorShift_retest rows X old new, raise_eq_extendRow]
  · rintro ((⟨sign, n', π, δ', member, rfl⟩ | ⟨sign, n', π, δ', member, rfl⟩) |
      ⟨r', sign, n', π, γ', δ', new, member, rfl⟩)
    · obtain ⟨δ, same⟩ := exists_boundedPrefactorShift rows X n' π.2.1 δ'
      exact ⟨_, Or.inl (Or.inl ⟨sign, n', π, δ, member, rfl⟩), by rw [raise_eq_extendRow, same]⟩
    · obtain ⟨δ, same⟩ := exists_boundedPrefactorShift rows X n' π.1 δ'
      exact ⟨_, Or.inl (Or.inr ⟨sign, n', π, δ, member, rfl⟩), by rw [raise_eq_extendRow, same]⟩
    · obtain ⟨r, old⟩ := rows.kind.mpr ⟨r', new⟩
      obtain ⟨γ, δ, same⟩ := exists_largePrefactorShift rows X old new n' π γ' δ'
      exact ⟨_, Or.inr ⟨r, sign, n', π, γ, δ, old, member, rfl⟩, by rw [raise_eq_extendRow, same]⟩

/-- The refined retained shifts are the raised old ones. -/
theorem additivePrefixShifts_retest (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) (word : List (Fin a)) :
    raiseExponent node '' additivePrefixShifts hmodel X A word =
      additivePrefixShifts hmodel X A' word := by
  unfold additivePrefixShifts
  have sum : raiseExponent node ''
      (additivePrefactorShifts hmodel X A word + additiveGeomShifts hmodel X A) =
      raiseExponent node '' additivePrefactorShifts hmodel X A word +
        raiseExponent node '' additiveGeomShifts hmodel X A :=
    Set.image_add (raiseExponentAdd node)
  rw [Set.image_union, sum, additiveGeomShifts_retest rows X, additivePrefactorShifts_retest rows X word]

/-- The complete support of the additive tree is extended by zero.
Source: `03-separation.tex:62–76`, `04-calculus.tex:1107–1137`. -/
theorem additive_support_image (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) :
    extendScaleCoefficient node '' {ν : Space m | exponentOfCoordinates m ν ∈
        Function.support (additiveATerminalArray X.terminal A word sign).coeff ∪
          additivePrefixShifts hmodel X A word} =
      {ν : Space M | exponentOfCoordinates M ν ∈
        Function.support (additiveATerminalArray X.terminal A' word sign).coeff ∪
          additivePrefixShifts hmodel X A' word} := by
  rw [union_eq_self_of_subset_left (additiveTerminalArray_support_subset hmodel X A word sign),
    union_eq_self_of_subset_left (additiveTerminalArray_support_subset hmodel X A' word sign),
    ← additivePrefixShifts_retest rows X word]
  ext ν
  constructor
  · rintro ⟨μ, member, rfl⟩
    exact ⟨_, member, raise_eq_extendRow μ⟩
  · rintro ⟨e, member, same⟩
    refine ⟨exponentCoordinates m e, ?_, ?_⟩
    · simpa only [mem_ofPred_eq, exponentOfCoordinates_coordinates] using member
    · have coordinates := congrArg (exponentCoordinates M) same
      simpa only [raiseExponent, exponentCoordinates_ofCoordinates] using coordinates

theorem additive_support_nonempty (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) :
    ∃ ν : Space m, exponentOfCoordinates m ν ∈
      Function.support (additiveATerminalArray X.terminal A word sign).coeff ∪
        additivePrefixShifts hmodel X A word := by
  refine ⟨0, Or.inr (Or.inl ?_)⟩
  rw [exponentOfCoordinates_zero]
  exact AddSubmonoid.zero_mem _

#print axioms additiveTerminalArray_support_subset
#print axioms additivePrefixShifts_retest
#print axioms additive_support_image

end Hilbert16.AdditiveA
