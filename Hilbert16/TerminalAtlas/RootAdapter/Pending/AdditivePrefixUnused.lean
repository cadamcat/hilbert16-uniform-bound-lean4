import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.MatchSum
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.LaterArgumentBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.AdditivePrefixBranches
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditiveBands
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditivePrefactors
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedAdditiveRows
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedCutExtraction
/-! # The additive prefix value at an unused coordinate

No argument of the additive presentation and no prefactor with a nonzero
ordinary value uses an inserted node. Appending a zero entry at such a node
changes neither the bands, the charge, the shifts, the finite orders nor the
matched degrees. So the parent and its zero child have the same prefix value.
Source: `04-calculus.tex:245–268,1107–1137`, `06-additive.tex:1211–1434`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

section Extraction

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} (P : FlagPresentation E) (j : Fin m)

theorem flagShiftFrom_succ {ν : Space m} (zero : ν j = 0) (x : ComplexSpace (n + k)) :
    flagShiftFrom E (j.val + 1) ν x = flagShiftFrom E j.val ν x := by
  unfold flagShiftFrom
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases atNode : i = j
  · subst i
    simp [zero]
  · have value : i.val ≠ j.val := fun eq => atNode (Fin.ext eq)
    have later : j.val + 1 ≤ i.val ↔ j.val ≤ i.val := by omega
    simp only [later]

theorem snoc_zero_sub_restrict {ν : Space m} (zero : ν j = 0) (α : Space j.val) :
    (Fin.snoc α 0 : Space (j.val + 1)) - restrictSpacePrefix (j.val + 1) j.isLt ν =
      Fin.snoc (α - restrictSpacePrefix j.val j.isLt.le ν) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun u => ?_) i
  · rw [Pi.sub_apply, Fin.snoc_last, Fin.snoc_last]
    change (0 : ℝ) - ν j = 0
    rw [zero, sub_zero]
  · rw [Pi.sub_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

variable (unused : ∀ t, P.exponent t j = 0)
include unused

private theorem firstIndex_ne (t : Fin P.count) : flagFirstIndex (P.exponent t) ≠ j.val := by
  intro eq
  have index : (⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ : Fin m) = j :=
    Fin.ext eq
  have positive := exponent_pos_at_flagFirstIndex (P.exponent_positive t)
  rw [index, unused t] at positive
  exact lt_irrefl _ positive

theorem matchesBoundAux_snoc_zero (count : 0 < P.count) (α : Space j.val) :
    matchesBoundAux P (j.val + 1) j.isLt (Fin.snoc α 0) (j.val + 1) =
      matchesBoundAux P j.val j.isLt.le α j.val := by
  have some : (Finset.univ : Finset (Fin P.count)).Nonempty := ⟨⟨0, count⟩, Finset.mem_univ _⟩
  rw [← matchesBoundAux_snoc P j.val j.isLt α 0 j.val le_rfl]
  conv_lhs => unfold matchesBoundAux
  rw [dite_eq_left (Nat.lt_succ_self j.val)]
  dsimp only
  rw [Finset.sup_congr rfl fun t _ => ite_eq_right (firstIndex_ne P j unused t)]
  exact Finset.sup_const some _

/-- A parameterized extraction is unchanged by a zero entry at a coordinate
that no argument uses. -/
theorem paramExtract_snoc_zero (count : 0 < P.count)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (qFn : ComplexSpace (n + k) → ℂ)
    (α : Space j.val) (x : ComplexSpace (n + k)) :
    paramExtract P f qFn (j.val + 1) j.isLt (Fin.snoc α 0) x = paramExtract P f qFn j.val j.isLt.le α x := by
  classical
  have sameEarly (t : Fin P.count) : P.Early (j.val + 1) t ↔ P.Early j.val t := by
    have ne := firstIndex_ne P j unused t
    simp only [FlagPresentation.Early]
    omega
  have samePoint : P.pointAt (j.val + 1) x = P.pointAt j.val x := by
    simp only [FlagPresentation.pointAt, sameEarly]
  have sameShifted (t : Fin P.count) : P.shifted (j.val + 1) t x = P.shifted j.val t x := by
    unfold FlagPresentation.shifted
    rw [flagShiftFrom_succ j (unused t)]
  have sameSet : matchingFinset P (j.val + 1) j.isLt (Fin.snoc α 0) = matchingFinset P j.val j.isLt.le α := by
    ext β
    rw [mem_matchingFinset_iff P _ _ _ count, mem_matchingFinset_iff P _ _ _ count]
    constructor
    · intro h
      refine ⟨fun t notEarly => h.1 t ((sameEarly t).not.mpr notEarly), fun l => ?_⟩
      simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h.2 l.castSucc
    · intro h
      refine ⟨fun t notEarly => h.1 t ((sameEarly t).not.mp notEarly), fun l => ?_⟩
      refine Fin.lastCases ?_ (fun u => ?_) l
      · simp only [Fin.snoc_last, Fin.val_last]
        exact Finset.sum_eq_zero fun t _ => by simp [unused t]
      · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h.2 u
  unfold paramExtract
  rw [sameSet, samePoint]
  simp only [sameShifted]

end Extraction

variable {a m n k M N L : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {F' : FlagSignature M L} {b : Space n} {b' : Space N}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {hmodel : IsAdditiveModel model} {A : PrimitiveFlagMap model D}
  {A' : PrimitiveFlagMap model D'} {R : PrimitiveRetest A A'}

/-- No argument of the refined presentation uses an inserted node. -/
theorem additiveGeomExponent_unused (rows : AdditiveRows hmodel A A' R.oldNode)
    (X : AdditiveChargeData K model) {j : Fin M} (fresh : j ∉ range R.oldNode) (t : Fin (5 + 6 * M)) :
    additiveGeomExponent hmodel X A' t j = 0 := by
  have member : additiveGeomExponent hmodel X A' t ∈
      extendRow R.oldNode '' range (additiveGeomExponent hmodel X A) := by
    rw [← additiveGeomExponent_range rows X]
    exact ⟨t, rfl⟩
  obtain ⟨v, -, same⟩ := member
  rw [← same]
  exact extendRow_new R.oldNode v j fresh

/-- A prefactor whose shift uses an inserted node has zero ordinary value. -/
theorem boundedPrefactor_unused (rows : AdditiveRows hmodel A A' R.oldNode)
    (X : AdditiveChargeData K model) {j : Fin M} (fresh : j ∉ range R.oldNode) (n' : ℕ) (p : ℤ) {e : ℕ}
    (δ : Fin e → Option (Fin M)) (w : ComplexSpace N) :
    boundedPrefactorOrd hmodel X A' n' p δ w = 0 ∨ boundedPrefactorShift hmodel X A' n' p δ j = 0 := by
  by_cases kept : δ ∈ range (retainChoice R.oldNode : (Fin e → Option (Fin m)) → _)
  · obtain ⟨δ₀, rfl⟩ := kept
    right
    rw [boundedPrefactorShift_retest rows]
    exact extendRow_new R.oldNode _ j fresh
  · exact Or.inl (boundedPrefactorOrd_fresh rows X n' p δ (exists_fresh_choice R.oldNode kept) w)

theorem largePrefactor_unused (rows : AdditiveRows hmodel A A' R.oldNode)
    (X : AdditiveChargeData K model) {j : Fin M} (fresh : j ∉ range R.oldNode)
    {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (old : A.clockExpression 0 = .primary r) (new : A'.clockExpression 0 = .primary r') (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin M)) (δ : Fin π.2.2.2 → Option (Fin M))
    (w : ComplexSpace N) :
    largePrefactorOrd hmodel X A' r' n' π γ δ w = 0 ∨ largePrefactorShift hmodel X A' r' n' π γ δ j = 0 := by
  by_cases keptInner : γ ∈ range (retainChoice R.oldNode : (Fin π.2.2.1 → Option (Fin m)) → _)
  · by_cases keptOuter : δ ∈ range (retainChoice R.oldNode : (Fin π.2.2.2 → Option (Fin m)) → _)
    · obtain ⟨γ₀, rfl⟩ := keptInner
      obtain ⟨δ₀, rfl⟩ := keptOuter
      right
      rw [largePrefactorShift_retest rows X old new]
      exact extendRow_new R.oldNode _ j fresh
    · exact Or.inl (largePrefactorOrd_fresh_outer rows X n' π γ δ (exists_fresh_choice R.oldNode keptOuter) w)
  · exact Or.inl (largePrefactorOrd_fresh_inner rows X old new n' π γ δ
      (exists_fresh_choice R.oldNode keptInner) w)

section Value

variable (rows : AdditiveRows hmodel A A' R.oldNode) (X : AdditiveChargeData K model)
  {j : Fin M} (fresh : j ∉ range R.oldNode) (word : List (Fin a)) (sign : Bool)
  (α : Space j.val) (y : ComplexSpace (N + L))

include rows fresh

omit rows fresh in
private theorem count_pos : 0 < (additiveGeomPresentation hmodel X A').count :=
  Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 5 _)

omit rows in
/-- The old label at the cut of the parent serves its zero child. -/
private theorem exists_common_cut : ∃ root : PacketLabel m,
    CutContinuation R.oldNode j.val α root ∧
      CutContinuation R.oldNode (j.val + 1) (Fin.snoc α 0 : Space (j.val + 1)) root := by
  obtain ⟨root, continued⟩ := exists_cutContinuation R.oldNode j α
  have short (i : Fin m) : (R.oldNode i).val < j.val + 1 ↔ (R.oldNode i).val < j.val := by
    have ne : (R.oldNode i).val ≠ j.val := fun eq => fresh ⟨i, Fin.ext eq⟩
    omega
  refine ⟨root, continued, fun i => (continued.1 i).trans (short i).symm, ?_⟩
  intro i below
  have before := (short _).mp below
  refine (continued.2 i before).trans ?_
  have entry : (Fin.snoc α 0 : Space (j.val + 1)) (Fin.castSucc ⟨_, before⟩) = α ⟨_, before⟩ := Fin.snoc_castSucc ..
  exact entry.symm

private theorem extract_same (f : (Fin (5 + 6 * M) → ℂ) × (ℂ × ComplexSpace N) → ℂ)
    (qFn : ComplexSpace (N + L) → ℂ) {ν : Space M} (zero : ν j = 0) :
    paramExtract (additiveGeomPresentation hmodel X A') f qFn (j.val + 1) j.isLt
        ((Fin.snoc α 0 : Space (j.val + 1)) - restrictSpacePrefix (j.val + 1) j.isLt ν) y =
      paramExtract (additiveGeomPresentation hmodel X A') f qFn j.val j.isLt.le
        (α - restrictSpacePrefix j.val j.isLt.le ν) y := by
  rw [snoc_zero_sub_restrict j zero]
  exact paramExtract_snoc_zero (additiveGeomPresentation hmodel X A') j
    (additiveGeomExponent_unused rows X fresh) (count_pos X) f qFn _ y

private theorem order_same {ν : Space M} (zero : ν j = 0) :
    matchesBoundAux (additiveGeomPresentation hmodel X A') (j.val + 1) j.isLt
        ((Fin.snoc α 0 : Space (j.val + 1)) - restrictSpacePrefix (j.val + 1) j.isLt ν) (j.val + 1) =
      matchesBoundAux (additiveGeomPresentation hmodel X A') j.val j.isLt.le
        (α - restrictSpacePrefix j.val j.isLt.le ν) j.val := by
  rw [snoc_zero_sub_restrict j zero]
  exact matchesBoundAux_snoc_zero (additiveGeomPresentation hmodel X A') j
    (additiveGeomExponent_unused rows X fresh) (count_pos X) _

private theorem charge_same :
    additiveCharge hmodel A' (Fin.snoc α 0 : Space (j.val + 1)) = additiveCharge hmodel A' α := by
  obtain ⟨root, parent, child⟩ := exists_common_cut fresh α
  exact (additiveCharge_retest rows child).trans (additiveCharge_retest rows parent).symm

private theorem largeTerms_same {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (old : A.clockExpression 0 = .primary r) (new : A'.clockExpression 0 = .primary r')
    (extraction extraction' : ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → Space M → ℂ)
    (same : ∀ π e f ν, ν j = 0 → extraction' π e f ν = extraction π e f ν) :
    largeTerms hmodel X A' word sign (j.val + 1) (Fin.snoc α 0 : Space (j.val + 1)) y (r := r') extraction' =
      largeTerms hmodel X A' word sign j.val α y (r := r') extraction := by
  unfold largeTerms
  rw [charge_same rows fresh α]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  rcases largePrefactor_unused rows X fresh old new (additiveCharge hmodel A' α) π γ δ
    (complexOrdinaryPart y) with none | zero
  · rw [none, mul_zero, mul_zero, zero_mul, zero_mul]
  · rw [flagShiftFrom_succ j zero, same _ _ _ _ zero]

/-- The parent and the zero child of an inserted node have the same additive
prefix value. Source: `04-calculus.tex:245–268,1107–1137`. -/
theorem additivePrefixValue_snoc_zero :
    additivePrefixValue hmodel X A' word sign (j.val + 1) j.isLt (Fin.snoc α 0) y =
      additivePrefixValue hmodel X A' word sign j.val j.isLt.le α y := by
  obtain ⟨root, parent, child⟩ := exists_common_cut fresh α
  have charge := charge_same rows fresh α
  have outer := (outerBand_retest rows child.1).trans (outerBand_retest rows parent.1).symm
  have extraction (f) (qFn) {ν : Space M} (zero : ν j = 0) := extract_same rows X fresh α y f qFn zero
  have order {ν : Space M} (zero : ν j = 0) := order_same rows X fresh α zero
  rcases rows.inner_cases with ⟨v, v', old, new⟩ | ⟨r, r', old, new⟩
  · by_cases band : j.val ≤ flagFirstIndex (F'.coefficient (additiveOuterLeadNode hmodel A'))
    · rw [additivePrefixValue_ordinary_early hmodel X A' word sign _ _ _ y new (outer.mpr band),
        additivePrefixValue_ordinary_early hmodel X A' word sign _ _ _ y new band, charge]
      refine finsum_congr fun p => congrArg _ ?_
      refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun δ _ => ?_
      rcases boundedPrefactor_unused rows X fresh (additiveCharge hmodel A' α) π.2.1 δ
        (complexOrdinaryPart y) with none | zero
      · rw [none, mul_zero, mul_zero, zero_mul, zero_mul]
      · rw [flagShiftFrom_succ j zero, extraction _ _ zero]
    · rw [additivePrefixValue_ordinary_late hmodel X A' word sign _ _ _ y new (outer.not.mpr band),
        additivePrefixValue_ordinary_late hmodel X A' word sign _ _ _ y new band, charge]
      refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun δ _ => ?_
      rcases boundedPrefactor_unused rows X fresh (additiveCharge hmodel A' α) π.1 δ
        (complexOrdinaryPart y) with none | zero
      · rw [none, mul_zero, mul_zero, zero_mul, zero_mul]
      · rw [flagShiftFrom_succ j zero, extraction _ _ zero, order zero]
  · obtain ⟨leadC, innerC, leastC⟩ := innerBands_retest rows child.1 old new
    obtain ⟨leadP, innerP, leastP⟩ := innerBands_retest rows parent.1 old new
    have lead := leadC.trans leadP.symm
    have inner := innerC.trans innerP.symm
    have least := leastC.trans leastP.symm
    have double : ((primaryLead (A'.primary r')).val < j.val + 1 ∧
        j.val + 1 ≤ flagFirstIndex (F'.coefficient (additiveOuterLeadNode hmodel A'))) ↔
        ((primaryLead (A'.primary r')).val < j.val ∧
          j.val ≤ flagFirstIndex (F'.coefficient (additiveOuterLeadNode hmodel A'))) :=
      and_congr (by simpa only [not_le] using lead.not) outer
    have sized (ν : Space M) (zero : ν j = 0) :
        largeOrder hmodel X A' (j.val + 1) j.isLt (Fin.snoc α 0 : Space (j.val + 1)) ν =
          largeOrder hmodel X A' j.val j.isLt.le α ν := congrArg (· + 1) (order zero)
    by_cases first : j.val ≤ min (primaryLead (A'.primary r')).val
        (flagFirstIndex (F'.coefficient (additiveOuterLeadNode hmodel A') -
          F'.coefficient (primaryLead (A'.primary r'))))
    · rw [additivePrefixValue_primary_first hmodel X A' word sign _ _ _ y new (least.mpr first),
        additivePrefixValue_primary_first hmodel X A' word sign _ _ _ y new first, charge]
      refine finsum_congr fun p => congrArg _ ?_
      exact largeTerms_same rows X fresh word sign α y old new _ _ fun π e f ν zero => extraction _ _ zero
    by_cases second : (primaryLead (A'.primary r')).val < j.val ∧
        j.val ≤ flagFirstIndex (F'.coefficient (additiveOuterLeadNode hmodel A'))
    · rw [additivePrefixValue_primary_double hmodel X A' word sign _ _ _ y new (least.not.mpr first)
          (double.mpr second),
        additivePrefixValue_primary_double hmodel X A' word sign _ _ _ y new first second, charge]
      refine finsum_congr fun p => congrArg _ (finsum_congr fun p' => congrArg _ ?_)
      exact largeTerms_same rows X fresh word sign α y old new _ _ fun π e f ν zero => extraction _ _ zero
    by_cases third : j.val ≤ (primaryLead (A'.primary r')).val
    · rw [additivePrefixValue_primary_infinite hmodel X A' word sign _ _ _ y new (least.not.mpr first)
          (double.not.mpr second) (lead.mpr third),
        additivePrefixValue_primary_infinite hmodel X A' word sign _ _ _ y new first second third, charge]
      refine largeTerms_same rows X fresh word sign α y old new _ _ fun π e f ν zero => ?_
      rw [sized ν zero]
      exact extraction _ _ zero
    by_cases fourth : j.val ≤ flagFirstIndex (F'.coefficient (primaryLead (A'.primary r')))
    · rw [additivePrefixValue_primary_inner hmodel X A' word sign _ _ _ y new (least.not.mpr first)
          (double.not.mpr second) (lead.not.mpr third) (inner.mpr fourth),
        additivePrefixValue_primary_inner hmodel X A' word sign _ _ _ y new first second third fourth, charge]
      refine finsum_congr fun p => congrArg _ ?_
      refine largeTerms_same rows X fresh word sign α y old new _ _ fun π e f ν zero => ?_
      rw [sized ν zero]
      exact extraction _ _ zero
    · rw [additivePrefixValue_primary_last hmodel X A' word sign _ _ _ y new (least.not.mpr first)
          (double.not.mpr second) (lead.not.mpr third) (inner.not.mpr fourth),
        additivePrefixValue_primary_last hmodel X A' word sign _ _ _ y new first second third fourth, charge]
      refine largeTerms_same rows X fresh word sign α y old new _ _ fun π e f ν zero => ?_
      rw [sized ν zero]
      exact extraction _ _ zero

end Value

#print axioms paramExtract_snoc_zero
#print axioms additivePrefixValue_snoc_zero

end Hilbert16.AdditiveA
