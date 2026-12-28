import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.BackgroundLabelRoomRealization
import Hilbert16.ExponentialMonomial.Pending.BackgroundRoomRealization
import Hilbert16.ExponentialMonomial.Pending.CoreChildrenActualTruncation
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermSourceDepth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProduct
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientTruncateValue
import Hilbert16.ExponentialMonomial.Pending.TaylorCoreFactorProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Deep factor truncation and raised-cutoff agreement for displayed Taylor terms
-/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected children of the zero background and the finitely many
Taylor factors of the displayed parent, at its chosen deep budget.
Source: 04-calculus.tex:141–158,291–306,315–346. -/
def deepChildren
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) : BandChildren m t.band.val where
  kids l α :=
    if hα : α ≠ 0 then
      if hreq : (l, α) ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues) then
        (displayedDeepFactorAt C γ scaleCoeff scaleRep h_src A E B t ht l α hα hreq).truncation.terms
      else ∅
    else (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation.terms

/-- Every child exponent in `deepChildren` is bounded below by `atlasChildLower`. -/
theorem deepChildren_bound
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (l : Fin m) (α : Space t.band.val) :
    ∀ c ∈ (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids l α,
      atlasChildLower C t.sign t.band.val t.band.isLt l α ≤ c := by
  intro c hc; dsimp [deepChildren] at hc
  by_cases hα : α ≠ 0
  · rw [dite_eq_left hα] at hc
    by_cases hreq : (l, α) ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues)
    · rw [dite_eq_left hreq] at hc
      exact atlasChildLower_le C t.sign t.band.val t.band.isLt l α
        (((displayedDeepFactorAt C γ scaleCoeff scaleRep h_src A E B t ht l α hα hreq).truncation.exact_terms c).mp hc).1
    · rw [dite_eq_right hreq] at hc; simp at hc
  · rw [dite_eq_right hα] at hc; rcases not_not.mp hα with rfl
    exact atlasChildLower_le C t.sign t.band.val t.band.isLt l 0
      (((displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src
        A E B t ht l).truncation.exact_terms c).mp hc).1

/-- Filtering `deepChildren` below any cutoff `L ≤ max 0 t.budget + displayedTransitionDepth C γ t`
recovers `coreChildren` for every factor of a displayed parent term. -/
theorem coreChildren_eq_deepChildren_filter
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (f : Fin m × Space t.band.val) (hf : f ∈ τ.factors)
    (L : ℝ) (hL : L ≤ max 0 t.budget + displayedTransitionDepth C γ t) :
    (coreChildren C t.sign t.band.val t.band.isLt L).kids f.1 f.2 =
      ((deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids f.1 f.2).filter (fun a => a < L) := by
  dsimp [deepChildren]
  by_cases hα : f.2 ≠ 0
  · have hreq := mem_termFactors hτ hf
    rw [dite_eq_left hα, dite_eq_left hreq]
    exact coreChildren_eq_actualTruncation_filter C f.1 t.sign t.band f.2
      (max 0 t.budget + displayedTransitionDepth C γ t) L
      (displayedDeepFactorAt C γ scaleCoeff scaleRep h_src A E B t ht f.1 f.2 hα hreq).truncation hL
  · rw [dite_eq_right hα, not_not.mp hα]
    exact coreChildren_eq_actualTruncation_filter C f.1 t.sign t.band 0
      (max 0 t.budget + displayedTransitionDepth C γ t) L
      (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht f.1).truncation hL

private theorem factorSeries_coeffAt_mem_formula_local {d : ℕ} (K : BandChildren m d) (l : Fin m)
    (α : Space d) (c : ℝ) :
    TaylorSeries.coeffAt c (BandExpansion.factorSeries K l α) =
      if c ∈ K.kids l α then [TaylorTerm.factor l (Fin.snoc α c)] else [] := by
  have hnodup : ∀ (xs : List ℝ), xs.Nodup →
      xs.filter (fun a => decide (a = c)) = if c ∈ xs then [c] else [] := by
    intro xs hxs; induction xs with
    | nil => simp
    | cons a xs ih =>
      have hnd := List.nodup_cons.mp hxs
      by_cases hac : a = c
      · subst a
        have htail : xs.filter (fun a => decide (a = c)) = [] :=
          List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
            hnd.1 ((decide_eq_true_eq.mp (List.mem_filter.mp hx).2) ▸ (List.mem_filter.mp hx).1)
        simp [htail]
      · simp [hac, Ne.symm hac, ih hnd.2]
  have hmap (xs : List ℝ) :
      ((xs.map fun a => (a, TaylorTerm.factor l (Fin.snoc α a))).filter
        (fun p => decide (p.1 = c))).map Prod.snd =
      (xs.filter fun a => decide (a = c)).map (fun a => TaylorTerm.factor l (Fin.snoc α a)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases hac : a = c <;> simp [hac, ih]
  unfold TaylorSeries.coeffAt BandExpansion.factorSeries
  rw [hmap, hnodup _ (K.kids l α).nodup_toList]; by_cases hc : c ∈ K.kids l α <;> simp [hc]

/-- Below `M - τ.rate t.band`, the factor product built from `coreChildren` at `T` has the exact
same coefficients as the factor product built from `deepChildren`. -/
theorem factorProduct_core_eq_deep_below
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (v : TermValuation m (t.band.val + 1))
    (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (M : ℝ) (hM : M ≤ max 0 t.budget + 1) :
    let T := M + coreKidShift C t.sign t.band.val t.band.isLt τ
    TaylorSeries.CoefficientsEqBelow v (M - τ.rate t.band)
      (BandExpansion.factorProduct (coreChildren C t.sign t.band.val t.band.isLt T) τ)
      (BandExpansion.factorProduct
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ) := by
  intro T
  let L : Fin m × Space t.band.val → ℝ :=
    fun f => atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2
  have hsum : (τ.factors.map L).sum + τ.rate t.band =
      termLower C t.sign t.band.val t.band.isLt τ := rfl
  have hcut : M - τ.rate t.band - (τ.factors.map L).sum =
      M - termLower C t.sign t.band.val t.band.isLt τ := by
    rw [← hsum]; ring
  have hcut_le : M - termLower C t.sign t.band.val t.band.isLt τ ≤ T := by
    dsimp [T, coreKidShift]
    have hmin : min 0 (termLower C t.sign t.band.val t.band.isLt τ) ≤
        termLower C t.sign t.band.val t.band.isLt τ := min_le_right _ _
    linarith
  have hT_le : T ≤ max 0 t.budget + displayedTransitionDepth C γ t := by
    have hdepth := displayedTerm_sourceDepth C γ t τ hτ
    dsimp [T]
    linarith
  have hL : ∀ f ∈ τ.factors, L f ≤ 0 := by
    intro f _
    unfold L atlasChildLower
    rw [Finset.fold_min_le]
    exact Or.inl le_rfl
  have hx : ∀ f ∈ τ.factors,
      TaylorSeries.LowerBound (L f)
        (BandExpansion.factorSeries (coreChildren C t.sign t.band.val t.band.isLt T) f.1 f.2) :=
    fun f _ => BandExpansion.factorSeries_lowerBound _ f.1 f.2 (L f)
      (coreChildren_bound C t.sign t.band.val t.band.isLt T f.1 f.2)
  have hy : ∀ f ∈ τ.factors,
      TaylorSeries.LowerBound (L f)
        (BandExpansion.factorSeries
          (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) f.1 f.2) :=
    fun f _ => BandExpansion.factorSeries_lowerBound _ f.1 f.2 (L f)
      (deepChildren_bound C γ scaleCoeff scaleRep h_src A E B t ht f.1 f.2)
  have hxy : ∀ f ∈ τ.factors,
      TaylorSeries.CoefficientsEqBelow v
        (M - τ.rate t.band - (τ.factors.map L).sum)
        (BandExpansion.factorSeries (coreChildren C t.sign t.band.val t.band.isLt T) f.1 f.2)
        (BandExpansion.factorSeries
          (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) f.1 f.2) := by
    intro f hf c hc
    have hcT : c < T := lt_of_lt_of_le (by rw [← hcut]; exact hc) hcut_le
    have hfilt := coreChildren_eq_deepChildren_filter C γ scaleCoeff scaleRep h_src
      A E B t ht τ hτ f hf T hT_le
    unfold TaylorSeries.coefficientValue
    rw [factorSeries_coeffAt_mem_formula_local, factorSeries_coeffAt_mem_formula_local, hfilt]
    simp [Finset.mem_filter, hcT]
  simpa [BandExpansion.factorProduct] using
    TaylorSeries.foldr_mul_coefficients_eq v τ.factors L
      (fun f => BandExpansion.factorSeries (coreChildren C t.sign t.band.val t.band.isLt T) f.1 f.2)
      (fun f => BandExpansion.factorSeries
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) f.1 f.2)
      (M - τ.rate t.band) hL hx hy hxy

/-- Truncating a shifted singleton base-term product pulls out the weight and base-term value
and shifts the truncation threshold by `-e`. -/
theorem truncate_shift_baseTerm_value {d : ℕ}
    (v : TermValuation m d) (Z : ℂ) (M e : ℝ)
    (b0 : TaylorTerm m d) (Y : TaylorSeries m d) :
    TaylorSeries.value v Z
      (TaylorSeries.truncate M (TaylorSeries.shift e (TaylorSeries.mul [(0, b0)] Y))) =
    TaylorSeries.weight Z e * b0.value v *
      TaylorSeries.value v Z (TaylorSeries.truncate (M - e) Y) := by
  have h_eq : TaylorSeries.truncate M (TaylorSeries.shift e (TaylorSeries.mul [(0, b0)] Y)) =
      TaylorSeries.shift e (TaylorSeries.mul [(0, b0)] (TaylorSeries.truncate (M - e) Y)) := by
    dsimp [TaylorSeries.truncate, TaylorSeries.shift, TaylorSeries.mul]
    rw [List.flatMap_singleton, List.flatMap_singleton]; simp only [zero_add]
    induction Y with
    | nil => rfl
    | cons p Y ih =>
      simp only [List.map_cons, List.filter_cons]
      have hcond : decide (p.1 + e < M) = decide (p.1 < M - e) := by
        simp only [decide_eq_decide]; constructor <;> intro h <;> linarith
      rw [hcond]; split_ifs
      · simp only [List.map_cons, List.cons.injEq, true_and]; exact ih
      · exact ih
  rw [h_eq, TaylorSeries.value_shift_local, TaylorSeries.value_mul]
  have hb0 : TaylorSeries.value v Z [(0, b0)] = b0.value v := by
    simp [TaylorSeries.value, TaylorSeries.weight]
  rw [hb0]; ring

/-- Inside the raised-cutoff expansion of `τ`, replacing `factorProduct K_core τ` by
`factorProduct K_deep τ` leaves the evaluated series value unchanged, and factors out
`weight Z (τ.rate t.band) * (baseTerm τ).value v`. -/
theorem expandTerm_core_eq_deep_factors
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (v : TermValuation m (t.band.val + 1)) (Z : ℂ) (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (M : ℝ) (hM : M ≤ max 0 t.budget + 1) :
    let T := M + coreKidShift C t.sign t.band.val t.band.isLt τ
    let K_core := coreChildren C t.sign t.band.val t.band.isLt T
    let K_deep := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    TaylorSeries.value v Z
      (TaylorSeries.truncate M
        (TaylorSeries.shift (τ.rate t.band)
          (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
            (TaylorSeries.mul (BandExpansion.factorProduct K_core τ)
              (BandExpansion.positiveExpansion F K_core T τ))))) =
    TaylorSeries.weight Z (τ.rate t.band) * (BandExpansion.baseTerm τ).value v *
      TaylorSeries.value v Z
        (TaylorSeries.mulTrunc (M - τ.rate t.band)
          (BandExpansion.factorProduct K_deep τ)
          (BandExpansion.positiveExpansion F K_core T τ)) := by
  intro T K_core K_deep; rw [truncate_shift_baseTerm_value]; congr 1
  let L : Fin m × Space t.band.val → ℝ :=
    fun f => atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2
  have hL_core : TaylorSeries.LowerBound ((τ.factors.map L).sum)
      (BandExpansion.factorProduct K_core τ) :=
    BandExpansion.factors_lowerBound K_core (fun l α => L (l, α))
      (coreChildren_bound C t.sign t.band.val t.band.isLt T) τ.factors
  have hL_deep : TaylorSeries.LowerBound ((τ.factors.map L).sum)
      (BandExpansion.factorProduct K_deep τ) :=
    BandExpansion.factors_lowerBound K_deep (fun l α => L (l, α))
      (deepChildren_bound C γ scaleCoeff scaleRep h_src A E B t ht) τ.factors
  have hpos : TaylorSeries.LowerBound 0 (BandExpansion.positiveExpansion F K_core T τ) := by
    unfold BandExpansion.positiveExpansion
    have hrate : TaylorSeries.LowerBound 0
        (TaylorSeries.expTrunc T ((List.finRange m).flatMap fun l =>
          if t.band.val < l.val then
            TaylorSeries.smul (-(τ.rate l : ℂ)) (BandExpansion.rateDifference F K_core T l)
          else [])) := by
      apply TaylorSeries.lowerBound_expTrunc; apply TaylorSeries.lowerBound_flatMap
      intro l _; by_cases h : t.band.val < l.val
      · simpa [h] using TaylorSeries.lowerBound_smul _ (BandExpansion.rateDifference_lowerBound F K_core T l)
      · simp [h, TaylorSeries.lowerBound_nil]
    simpa only [zero_add] using
      (TaylorSeries.lowerBound_mulTrunc (BandExpansion.backgrounds_lowerBound K_core T τ (List.finRange m)) hrate)
  have h_coeff := factorProduct_core_eq_deep_below C γ scaleCoeff scaleRep h_src A E B t ht v τ hτ M hM
  have h_mul : TaylorSeries.CoefficientsEqBelow v (M - τ.rate t.band)
      (TaylorSeries.mul (BandExpansion.factorProduct K_core τ)
        (BandExpansion.positiveExpansion F K_core T τ))
      (TaylorSeries.mul (BandExpansion.factorProduct K_deep τ)
        (BandExpansion.positiveExpansion F K_core T τ)) :=
    TaylorSeries.CoefficientsEqBelow.mul v (M - τ.rate t.band) ((τ.factors.map L).sum) 0
      (BandExpansion.factorProduct K_core τ) (BandExpansion.factorProduct K_deep τ)
      (BandExpansion.positiveExpansion F K_core T τ) (BandExpansion.positiveExpansion F K_core T τ)
      hL_core hL_deep hpos hpos (by simpa only [sub_zero] using h_coeff) (fun _ _ => rfl)
  exact TaylorSeries.CoefficientsEqBelow.truncate_value v Z (M - τ.rate t.band) _ _ h_mul

end Hilbert16.ExponentialMonomial
