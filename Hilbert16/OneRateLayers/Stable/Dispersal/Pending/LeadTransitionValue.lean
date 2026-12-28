import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.LayerRawAbsent
import Hilbert16.OneRateLayers.Pending.LeadTransitionValue
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ExtractedSupportBefore
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadChildIdentity
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The transition value of a stable jet at the leading band

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem exponentCoordinates_add_local (m : ℕ) (x y : Retest.FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have h1 : ofLex (x + y) = ofLex x + ofLex y := ofLex_add _ _
    have hfst : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := by rw [h1]; rfl
    have hsnd : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := by rw [h1]; rfl
    simp only [exponentCoordinates, hfst, hsnd, ih]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Pi.add_apply]

private theorem exponentCoordinates_zero_local (m : ℕ) :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    (exponentCoordinates_ofCoordinates m (0 : Space m))

private theorem exponentCoordinates_nsmul_local (r : ℕ) (x : Retest.FlagExponent m) :
    exponentCoordinates m (r • x) = r • exponentCoordinates m x := by
  induction r with
  | zero =>
      rw [zero_nsmul, exponentCoordinates_zero_local]
      funext i; simp
  | succ r ih => rw [succ_nsmul, exponentCoordinates_add_local, ih, succ_nsmul]

private theorem exponentOfCoordinates_nsmul_local (r : ℕ) (x : Space m) :
    exponentOfCoordinates m (r • x) = r • exponentOfCoordinates m x := by
  apply (exponentCoordinateEquiv m).symm.injective
  change exponentCoordinates m (exponentOfCoordinates m (r • x)) =
    exponentCoordinates m (r • exponentOfCoordinates m x)
  rw [exponentCoordinates_ofCoordinates, exponentCoordinates_nsmul_local,
    exponentCoordinates_ofCoordinates]

/-- Node-`lead` coordinate of every generator of the stable exponent monoid is `0` or `A₀`. -/
private theorem stableExponent_at_lead {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (t : Fin (m + 3)) :
    stableExponent A t (stableLeadNode A) = 0 ∨
      stableExponent A t (stableLeadNode A) = stableLeadCoeff A := by
  classical
  have hFii : F.coefficient (stableLeadNode A) (stableLeadNode A) = 0 :=
    F.triangular _ _ le_rfl
  have hcoef : (stablePrimary A).coefficient (stableLeadNode A) = stableLeadCoeff A := rfl
  have hbefore : ∀ l : Fin m, l < stableLeadNode A → (stablePrimary A).coefficient l = 0 :=
    fun l hl => (stablePrimary A).positive_leading.choose_spec.2 l hl
  unfold stableExponent
  split_ifs with h0 h1 h2 h3 hused
  · exact Or.inr hcoef
  · simp only [Pi.sub_apply, hFii, sub_zero]; exact Or.inr hcoef
  · exact Or.inl hFii
  · have hle : stableLeadNode A ≤ stableRatioNode t h3 := by
      by_contra hlt
      exact hused.2 (hbefore _ (lt_of_not_ge hlt))
    have hrow : F.coefficient (stableRatioNode t h3) (stableLeadNode A) = 0 :=
      F.triangular _ _ hle
    simp only [Pi.sub_apply, hFii, hrow, sub_self]
    exact Or.inl trivial
  · exact Or.inr hcoef
  · exact Or.inr hcoef

/-- Weighted sums of generator exponents at the leading node are `A₀` times a natural. -/
private theorem leadCoord_sum_multiple {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (β : Fin (m + 3) → ℕ) :
    ∃ N : ℕ, ∑ t : Fin (m + 3), (β t : ℝ) * stableExponent A t (stableLeadNode A) =
      stableLeadCoeff A * N := by
  classical
  have hA₀ := stableLeadCoeff_pos A
  have hterm : ∀ t : Fin (m + 3),
      (β t : ℝ) * stableExponent A t (stableLeadNode A) =
        stableLeadCoeff A * (if stableExponent A t (stableLeadNode A) = stableLeadCoeff A
          then (β t : ℝ) else 0) := by
    intro t
    rcases stableExponent_at_lead A t with h | h
    · rw [h, if_neg (hA₀.ne' ∘ Eq.symm), mul_zero, mul_zero]
    · rw [h, if_pos rfl, mul_comm]
  refine ⟨∑ t : Fin (m + 3), if stableExponent A t (stableLeadNode A) = stableLeadCoeff A
    then β t else 0, ?_⟩
  calc ∑ t : Fin (m + 3), (β t : ℝ) * stableExponent A t (stableLeadNode A)
      = ∑ t : Fin (m + 3), stableLeadCoeff A *
          (if stableExponent A t (stableLeadNode A) = stableLeadCoeff A then (β t : ℝ) else 0) :=
        Finset.sum_congr rfl fun t _ => hterm t
    _ = stableLeadCoeff A * ∑ t : Fin (m + 3),
          (if stableExponent A t (stableLeadNode A) = stableLeadCoeff A then (β t : ℝ) else 0) :=
        (Finset.mul_sum ..).symm
    _ = stableLeadCoeff A * ((∑ t : Fin (m + 3), if stableExponent A t (stableLeadNode A) =
          stableLeadCoeff A then β t else 0 : ℕ) : ℝ) := by push_cast; ring

/-- Node-`lead` coordinate of every element of the stable exponent monoid is `A₀ κ`. -/
private theorem stableExponentMonoid_at_lead {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) {x : Retest.FlagExponent m}
    (hx : x ∈ stableExponentMonoid A) :
    ∃ κ : ℕ, exponentCoordinates m x (stableLeadNode A) = stableLeadCoeff A * κ := by
  classical
  have hgen : ∀ a ∈ Set.range (fun t : Fin (m + 3) => exponentOfCoordinates m (stableExponent A t)),
      ∃ κ : ℕ, exponentCoordinates m a (stableLeadNode A) = stableLeadCoeff A * κ := by
    rintro _ ⟨t, rfl⟩
    rw [exponentCoordinates_ofCoordinates]
    rcases stableExponent_at_lead A t with h | h
    · exact ⟨0, by rw [h, Nat.cast_zero, mul_zero]⟩
    · exact ⟨1, by rw [h, Nat.cast_one, mul_one]⟩
  change x ∈ (AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
    exponentOfCoordinates m (stableExponent A t)) : Set (Retest.FlagExponent m)) at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem a ha => exact hgen a ha
  | zero => exact ⟨0, by rw [exponentCoordinates_zero_local]; simp⟩
  | add a b _ _ iha ihb =>
      obtain ⟨ka, hka⟩ := iha
      obtain ⟨kb, hkb⟩ := ihb
      refine ⟨ka + kb, ?_⟩
      rw [exponentCoordinates_add_local]
      simp only [Pi.add_apply, hka, hkb, Nat.cast_add]
      ring


/-- Every generator of the stable exponent monoid vanishes before the leading node. -/
private theorem stableExponent_zero_before {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (t : Fin (m + 3)) (l : Fin m)
    (hl : l < stableLeadNode A) : stableExponent A t l = 0 := by
  classical
  have hc : (stablePrimary A).coefficient l = 0 :=
    (stablePrimary A).positive_leading.choose_spec.2 l hl
  have hF : F.coefficient (stableLeadNode A) l = 0 :=
    F.triangular (stableLeadNode A) l (le_of_lt hl)
  unfold stableExponent
  split_ifs with h0 h1 h2 h3 hused
  · exact hc
  · simp only [Pi.sub_apply, hc, hF, sub_zero]
  · exact hF
  · have hnode : stableLeadNode A ≤ stableRatioNode t h3 := by
      by_contra hlt
      exact hused.2 ((stablePrimary A).positive_leading.choose_spec.2 _
        (lt_of_not_ge hlt))
    have hnodeF : F.coefficient (stableRatioNode t h3) l = 0 :=
      F.triangular _ l (le_trans (le_of_lt hl) hnode)
    simp only [Pi.sub_apply, hF, hnodeF, sub_zero]
  · exact hc
  · exact hc

/-- Every element of the stable exponent monoid vanishes before the leading node. -/
private theorem stableExponentMonoid_zero_before {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) {x : Retest.FlagExponent m}
    (hx : x ∈ stableExponentMonoid A) (l : Fin m) (hl : l < stableLeadNode A) :
    exponentCoordinates m x l = 0 := by
  classical
  have hgen : ∀ a ∈ Set.range (fun t : Fin (m + 3) => exponentOfCoordinates m (stableExponent A t)),
      exponentCoordinates m a l = 0 := by
    rintro _ ⟨t, rfl⟩
    rw [exponentCoordinates_ofCoordinates]
    exact stableExponent_zero_before A t l hl
  change x ∈ (AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
    exponentOfCoordinates m (stableExponent A t)) : Set (Retest.FlagExponent m)) at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem a ha => exact hgen a ha
  | zero => rw [exponentCoordinates_zero_local]; simp
  | add a b _ _ iha ihb =>
      rw [exponentCoordinates_add_local]
      simp only [Pi.add_apply, iha, ihb, add_zero]


/-- Every exponent of the tree support vanishes before the leading node. -/
private theorem stable_support_zero_before {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (sign : Bool) (ν : Space m)
    (hν : exponentOfCoordinates m ν ∈
      (Function.support ((stableExtractedArray X C A word) sign).coeff ∪
        stableExponentMonoid A))
    (l : Fin m) (hl : l < stableLeadNode A) : ν l = 0 := by
  rw [Set.mem_union] at hν
  rcases hν with h | h
  · exact stableExtractedArray_support_before X C A word sign ν h l hl
  · have := stableExponentMonoid_zero_before A h l hl
    simpa using this

/-- A present label at a band not after the leading node has zero prefix. -/
private theorem stable_prefixValues_zero_at_lead {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign
      ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band.val ≤ (stableLeadNode A).val) : t.prefixValues = 0 := by
  classical
  by_cases h0 : t.band.val = 0
  · funext i
    exact Fin.elim0 (h0 ▸ i)
  · let j : Fin m := ⟨t.band.val - 1, by have := t.band.isLt; omega⟩
    have hjval : j.val + 1 = t.band.val := by simp only [j]; omega
    have hjlead : j.val < (stableLeadNode A).val := by
      show t.band.val - 1 < (stableLeadNode A).val
      omega
    have hmem : t.prefixValues ⟨j.val, by omega⟩ ∈
        (stableTree X C A word).children t.sign j
          (fun i : Fin j.val => t.prefixValues ⟨i.val, by omega⟩) := by
      by_contra hc
      exact hpres ⟨j, by simpa [Fin.val_castSucc] using hjval, hc⟩
    have hmem' : t.prefixValues ⟨j.val, by omega⟩ ∈
        PacketDesign.supportNext
          (Function.support ((stableExtractedArray X C A word) t.sign).coeff ∪
            stableExponentMonoid A) j
          (fun i : Fin j.val => t.prefixValues ⟨i.val, by omega⟩) := by
      simpa only [stableTree, supportPacketTree] using hmem
    obtain ⟨ν, hν, hpref, hlast⟩ := hmem'
    funext i
    by_cases hil : i.val = j.val
    · have hi : (⟨j.val, by omega⟩ : Fin t.band.val) = i := Fin.ext hil.symm
      rw [← hi, ← hlast]
      exact stable_support_zero_before X A word t.sign ν hν j hjlead
    · have hilt : i.val < j.val := by
        have := i.isLt
        omega
      let i' : Fin j.val := ⟨i.val, hilt⟩
      have htake := congrFun hpref i'
      have hi'_eq : (⟨i.val, by omega⟩ : Fin t.band.val) = i := Fin.ext rfl
      have hval : t.prefixValues i = ν ⟨i.val, lt_trans hilt j.isLt⟩ := by
        calc t.prefixValues i =
              (fun k : Fin j.val => t.prefixValues ⟨k.val, by omega⟩) i' :=
                (congrArg t.prefixValues hi'_eq).symm
          _ = PacketLabel.takePrefix ν j i' := htake.symm
          _ = ν ⟨i.val, lt_trans hilt j.isLt⟩ := rfl
      rw [hval]
      have hltTrans : i.val < (stableLeadNode A).val := lt_trans hilt hjlead
      exact stable_support_zero_before X A word t.sign ν hν
        ⟨i.val, lt_trans hilt j.isLt⟩ hltTrans
      


/-- At band `j > lead` no multi-index matches a prefix whose leading-node entry is not
`A₀ κ`; hence the extraction of such a prefix vanishes. -/
private theorem extract_eq_zero_of_not_multiple {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (j : ℕ) (hj : j ≤ m)
    (hlead : (stableLeadNode A).val < j) (α : Space j) (cκ d : ℕ)
    (hnot : ∀ κ : ℕ, α ⟨(stableLeadNode A).val, hlead⟩ ≠ stableLeadCoeff A * κ)
    (x : ComplexSpace (n + k)) :
    (stablePresentation X C word Y cκ d).extract j hj α x = 0 := by
  classical
  set P := stablePresentation X C word Y cκ d with hP
  have hfalse : ∀ β : Fin P.count → ℕ, ¬ P.Matches j hj α β := by
    intro β hM
    obtain ⟨-, hsum⟩ := hM
    obtain ⟨N, hN⟩ := leadCoord_sum_multiple A β
    refine hnot N ?_
    have hexp : P.exponent = stableExponent A := rfl
    have hsum' := hsum ⟨(stableLeadNode A).val, hlead⟩
    simp only [hexp] at hsum'
    rw [← hsum']
    exact hN
  unfold FlagPresentation.extract
  have hzero : (fun β : Fin P.count → ℕ => if P.Matches j hj α β then
      smallTaylorCoeff P.value (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t else 0) = 0 := by
    funext β
    exact if_neg (hfalse β)
  rw [hzero]
  exact finsum_zero

/-- The weighted prefix function at a prefix off the charge grid vanishes after the leading band. -/
private theorem stablePrefixValue_eq_zero {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D} (Y : StableChartData A E)
    (j : ℕ) (hj : j ≤ m) (hlead : (stableLeadNode A).val < j) (α : Space j)
    (hnot : ∀ κ : ℕ, α ⟨(stableLeadNode A).val, hlead⟩ ≠ stableLeadCoeff A * κ)
    (x : ComplexSpace (n + k)) :
    stablePrefixValue X C word Y j hj α x = 0 := by
  classical
  unfold stablePrefixValue
  rw [tsum_congr (fun d => ?_)]
  · exact tsum_zero
  · rw [extract_eq_zero_of_not_multiple X word Y j hj hlead α (stableCharge A α) d hnot x,
      mul_zero]

private theorem lead_child_mem {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (sign : Bool) (κ : ℕ) :
    stableLeadCoeff A * κ ∈ (stableTree X C A word).children sign (stableLeadNode A)
      (0 : Space (stableLeadNode A).val) := by
  classical
  let t₀ : Fin (m + 3) := ⟨0, by omega⟩
  have hzero : stableExponent A t₀ (stableLeadNode A) = stableLeadCoeff A := rfl
  have hmem : exponentOfCoordinates m (κ • stableExponent A t₀) ∈
      (Function.support ((stableExtractedArray X C A word) sign).coeff ∪
        stableExponentMonoid A) := by
    refine Or.inr ?_
    have hgen : exponentOfCoordinates m (stableExponent A t₀) ∈
        (AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
          exponentOfCoordinates m (stableExponent A t)) : Set (Retest.FlagExponent m)) :=
      AddSubmonoid.subset_closure (Set.mem_range.mpr ⟨t₀, rfl⟩)
    have hsm := (AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
      exponentOfCoordinates m (stableExponent A t))).nsmul_mem hgen κ
    rw [← exponentOfCoordinates_nsmul_local] at hsm
    exact hsm
  refine ⟨κ • stableExponent A t₀, hmem, ?_, ?_⟩
  · funext l
    simp only [PacketLabel.takePrefix]
    show (κ • stableExponent A t₀) ⟨l.val, lt_trans l.isLt (stableLeadNode A).isLt⟩ = 0
    simp only [Pi.smul_apply]
    rw [stableExponent_zero_before A t₀
      ⟨l.val, lt_trans l.isLt (stableLeadNode A).isLt⟩ l.isLt, smul_zero]
  · show (κ • stableExponent A t₀) (stableLeadNode A) = stableLeadCoeff A * κ
    simp only [Pi.smul_apply, hzero]
    ring


/-- Every `A₀ κ` is a child of the zero prefix at the leading band, phrased at any band
equal to the leading node (avoids dependent rewrites). -/
private theorem lead_child_mem_at {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (sign : Bool) {i : Fin m} (hi : i = stableLeadNode A) (κ : ℕ) :
    stableLeadCoeff A * κ ∈ (stableTree X C A word).children sign i (0 : Space i.val) := by
  classical
  let t₀ : Fin (m + 3) := ⟨0, by omega⟩
  have hzero : stableExponent A t₀ (stableLeadNode A) = stableLeadCoeff A := rfl
  have hmem : exponentOfCoordinates m (κ • stableExponent A t₀) ∈
      (Function.support ((stableExtractedArray X C A word) sign).coeff ∪
        stableExponentMonoid A) := by
    refine Or.inr ?_
    have hgen : exponentOfCoordinates m (stableExponent A t₀) ∈
        (AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
          exponentOfCoordinates m (stableExponent A t)) : Set (Retest.FlagExponent m)) :=
      AddSubmonoid.subset_closure (Set.mem_range.mpr ⟨t₀, rfl⟩)
    have hsm := (AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
      exponentOfCoordinates m (stableExponent A t))).nsmul_mem hgen κ
    rw [← exponentOfCoordinates_nsmul_local] at hsm
    exact hsm
  refine ⟨κ • stableExponent A t₀, hmem, ?_, ?_⟩
  · funext l
    simp only [PacketLabel.takePrefix]
    show (κ • stableExponent A t₀) ⟨l.val, lt_trans l.isLt i.isLt⟩ = 0
    simp only [Pi.smul_apply]
    have hl : l.val < (stableLeadNode A).val := by
      have hiv : i.val = (stableLeadNode A).val := by rw [hi]
      omega
    rw [stableExponent_zero_before A t₀
      ⟨l.val, lt_trans hl (stableLeadNode A).isLt⟩ hl, smul_zero]
  · show (κ • stableExponent A t₀) i = stableLeadCoeff A * κ
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show stableExponent A t₀ i = stableLeadCoeff A from by rw [hi]; exact hzero]
    ring

private theorem lead_succ_lt {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) :
    (stableLeadNode A).val + 1 < m := by
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs _ (stableLeadCoeff_pos A).ne'
  obtain ⟨j, hij, -, -⟩ := F.leading _ hdep
  have := j.isLt
  omega

/-- The raw function at a present label of the leading band is the central value. -/
private theorem stableRawFun_lead_value {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign
      ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = stableLeadNode A) (x : ComplexSpace (n + k)) :
    stableRawFun X C A word t.sign ⟨t.band.castSucc, t.prefixValues⟩ x =
      stableComplexJet Φ C word ((stableChartData A).point x) := by
  classical
  let α : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  have hle : α.1.val ≤ (stableLeadNode A).val := by
    show t.band.val ≤ _
    rw [hj]
  have hlast : α.1 ≠ Fin.last m := by
    intro h
    have hval : t.band.val = m := by
      have := congrArg Fin.val h
      simpa [α, Fin.val_castSucc, Fin.val_last] using this
    have := t.band.isLt
    omega
  have hpres' : ¬ labelAbsent (stableTree X C A word) t.sign α := hpres
  unfold stableRawFun
  by_cases h0 : α.1 = 0
  · rw [if_pos h0]
  · rw [if_neg h0, if_neg hpres', dif_neg hlast, if_pos hle]

/-- The raw function at a present label after the leading band is its prefix value. -/
private theorem stableRawFun_prefixValue {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hcln : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0)
    (habs : ¬ labelAbsent (stableTree X C A word) sign ⟨j.castSucc, α⟩)
    (hl : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1 = Fin.last m)
    (hbig : ¬ j.val ≤ (stableLeadNode A).val)
    (x : ComplexSpace (n + k)) :
    stableRawFun X C A word sign ⟨j.castSucc, α⟩ x =
      stablePrefixValue X C word (stableChartData A) j.val (le_of_lt j.isLt) α x := by
  classical
  unfold stableRawFun
  rw [if_neg hcln, if_neg habs, dif_neg hl]
  show (if j.val ≤ (stableLeadNode A).val then
      (fun x => stableComplexJet Φ C word ((stableChartData A).point x))
      else stablePrefixValue X C word (stableChartData A) j.val (le_of_lt j.isLt) α) x = _
  rw [if_neg hbig]


/-- A child of a present label is not an absent label. -/
private theorem not_labelAbsent_child {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {sign : Bool} {j : Fin m} {α : Space j.val} {c : ℝ}
    (hc : c ∈ (stableTree X C A word).children sign j α) :
    ¬ labelAbsent (stableTree X C A word) sign (PacketLabel.child j α c) := by
  classical
  intro habs
  obtain ⟨j', h, hnot⟩ := habs
  have hval : j'.val = j.val := by
    have hv := h
    rw [PacketLabel.child] at hv
    simp only [Fin.val_mk] at hv
    omega
  have hjeq : j' = j := Fin.ext hval
  cases hjeq
  apply hnot
  have hprefix : (fun i : Fin j.val =>
      ((Fin.snoc α c : Space (j.val + 1)) (Fin.castSucc i))) = α := by
    funext i; simp
  have hentry : (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) = c := by simp
  change (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) ∈
    (stableTree X C A word).children sign j (fun i : Fin j.val =>
      (Fin.snoc α c : Space (j.val + 1)) (Fin.castSucc i))
  rw [hentry, hprefix]
  exact hc

/-- A real child of the zero prefix at the leading band that is on the charge grid
is `A₀ κ`. -/
private theorem lead_child_mem_real {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (sign : Bool) {c : ℝ} (κ : ℕ) (hc : c = stableLeadCoeff A * κ) :
    c ∈ (stableTree X C A word).children sign (stableLeadNode A)
      (0 : Space (stableLeadNode A).val) := by
  rw [hc]
  exact lead_child_mem X A word sign κ


/-- Off-grid exponentials at a child of the leading band leave the transition sum unchanged. -/
private theorem lead_child_value_zero {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = stableLeadNode A)
    {c : ℝ} (hgrid : ∀ κ : ℕ, c ≠ stableLeadCoeff A * κ) (x : ComplexSpace (n + k)) :
    stableRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x = 0 := by
  classical
  have hprez : t.prefixValues = 0 := stable_prefixValues_zero_at_lead X A word t hpres (by rw [hj])
  have hnext : t.band.val + 1 < m := by
    have := lead_succ_lt A
    omega
  let jn : Fin m := ⟨t.band.val + 1, hnext⟩
  have hjn : jn.val = t.band.val + 1 := rfl
  have hlead_lt : (stableLeadNode A).val < jn.val := by
    show (stableLeadNode A).val < t.band.val + 1
    have := t.band.isLt; omega
  have hbig : ¬ jn.val ≤ (stableLeadNode A).val := by
    show ¬ t.band.val + 1 ≤ (stableLeadNode A).val
    omega
  have hchild_eq : (PacketLabel.child t.band t.prefixValues c : PacketLabel m) =
      ⟨jn.castSucc, Fin.snoc t.prefixValues c⟩ := rfl
  have hcln : ¬ (⟨jn.castSucc, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 = 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_zero, hjn] at hv
    omega
  have hlast : ¬ (⟨jn.castSucc, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 = Fin.last m := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last, hjn] at this
    omega
  -- the prefix at the child, at the lead node, equals `c`
  have hnot : ∀ κ : ℕ, (Fin.snoc t.prefixValues c : Space jn.val)
      ⟨(stableLeadNode A).val, hlead_lt⟩ ≠ stableLeadCoeff A * κ := by
    intro κ h
    have hentry : (Fin.snoc t.prefixValues c : Space jn.val)
        ⟨(stableLeadNode A).val, hlead_lt⟩ = c := by
      have hidx : (⟨(stableLeadNode A).val, hlead_lt⟩ : Fin jn.val) = Fin.last t.band.val := by
        apply Fin.ext
        simp only [Fin.val_last]
        show (stableLeadNode A).val = t.band.val
        rw [hj]
      rw [hidx]; simp
    exact hgrid κ (by rw [← hentry]; exact h)
  rw [hchild_eq]
  unfold stableRawFun
  by_cases habs : labelAbsent (stableTree X C A word) t.sign
      (⟨jn.castSucc, Fin.snoc t.prefixValues c⟩ : PacketLabel m)
  · rw [if_neg hcln, if_pos habs]
  · rw [if_neg hcln, if_neg habs, dif_neg hlast]
    show (if jn.val ≤ (stableLeadNode A).val then
        (fun x => stableComplexJet Φ C word ((stableChartData A).point x))
        else stablePrefixValue X C word (stableChartData A) jn.val (le_of_lt jn.isLt)
          (Fin.snoc t.prefixValues c)) x = 0
    rw [if_neg hbig]
    exact stablePrefixValue_eq_zero X word (stableChartData A) jn.val (le_of_lt jn.isLt)
      hlead_lt (Fin.snoc t.prefixValues c) hnot x


/-- The prefix with `A₀ κ` at node `i` and zero elsewhere. -/
private def leadPrefixAt {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D)
    (i : Fin m) (κ : ℕ) : Space (i.val + 1) :=
  fun l => if l.val = i.val then stableLeadCoeff A * κ else 0

private theorem leadPrefixAt_eq {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D)
    (κ : ℕ) : leadPrefixAt A (stableLeadNode A) κ = stableLeadPrefix A κ := rfl

private theorem snoc_zero_eq_leadPrefixAt {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (i : Fin m) (κ : ℕ) :
    (Fin.snoc (0 : Space i.val) (stableLeadCoeff A * κ) : Space (i.val + 1)) =
      leadPrefixAt A i κ := by
  funext l
  unfold leadPrefixAt
  by_cases hl : l.val = i.val
  · rw [if_pos hl]
    have hidx : (⟨l.val, l.isLt⟩ : Fin (i.val + 1)) = Fin.last i.val := by
      apply Fin.ext
      simp only [Fin.val_last]
      exact hl
    have hl' : l = Fin.last i.val := Fin.ext hl
    rw [hl', Fin.snoc_last]
  · rw [if_neg hl]
    have hlt : l.val < i.val := by
      have := l.isLt; omega
    have hidx : l = (Fin.castLT l hlt).castSucc := by
      apply Fin.ext
      rfl
    rw [hidx, Fin.snoc_castSucc]
    rfl

/-- At a present grid child of a band `i` whose prefix has zero entries and whose next band is
after the leading node, the raw value is the prefix function at `leadPrefixAt A i κ`. -/
private theorem stableRawFun_child_lead {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (sign : Bool) {i : Fin m} (p : Space i.val) (hp : p = 0)
    (hnext : i.val + 1 < m) (hbig : ¬ i.val + 1 ≤ (stableLeadNode A).val) (κ : ℕ)
    (hchild : stableLeadCoeff A * κ ∈ (stableTree X C A word).children sign i p)
    (x : ComplexSpace (n + k)) :
    stableRawFun X C A word sign (PacketLabel.child i p (stableLeadCoeff A * κ)) x =
      stablePrefixValue X C word (stableChartData A) (i.val + 1) (by have := i.isLt; omega)
        (leadPrefixAt A i κ) x := by
  classical
  have hcln : ¬ (PacketLabel.child i p (stableLeadCoeff A * κ)).1 = 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [PacketLabel.child, Fin.val_mk, Fin.val_zero] at hv
    omega
  have hlast : ¬ (PacketLabel.child i p (stableLeadCoeff A * κ)).1 = Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp only [PacketLabel.child, Fin.val_mk, Fin.val_last] at hv
    omega
  have hsnoc : (PacketLabel.child i p (stableLeadCoeff A * κ)).2 =
      (Fin.snoc p (stableLeadCoeff A * κ) : Space (i.val + 1)) := rfl
  have habs : ¬ labelAbsent (stableTree X C A word) sign
      (PacketLabel.child i p (stableLeadCoeff A * κ)) := not_labelAbsent_child X A word hchild
  unfold stableRawFun
  rw [if_neg hcln, if_neg habs, dif_neg hlast]
  show (if (PacketLabel.child i p (stableLeadCoeff A * κ)).1.val ≤ (stableLeadNode A).val then
      (fun x => stableComplexJet Φ C word ((stableChartData A).point x))
      else stablePrefixValue X C word (stableChartData A)
        (PacketLabel.child i p (stableLeadCoeff A * κ)).1.val _
        (PacketLabel.child i p (stableLeadCoeff A * κ)).2) x = _
  rw [if_neg (by show ¬ (i.val + 1) ≤ (stableLeadNode A).val; exact hbig)]
  congr 1
  rw [hsnoc, hp, snoc_zero_eq_leadPrefixAt]


/-- At a present label of the leading band, the prefix is zero. -/
private theorem lead_prefix_zero {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = stableLeadNode A) : t.prefixValues = 0 :=
  stable_prefixValues_zero_at_lead X A word t hpres (by simpa using hj.le)

/-- Every grid child `A₀ κ` of the zero prefix at the leading node is a child of the
present label at the leading band (proved directly, without transporting the label). -/
private theorem lead_children_grid {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = stableLeadNode A) (κ : ℕ) :
    stableLeadCoeff A * κ ∈ (stableTree X C A word).children t.sign t.band t.prefixValues := by
  classical
  have hprez : t.prefixValues = 0 := lead_prefix_zero X A word t hpres hj
  let t₀ : Fin (m + 3) := ⟨0, by omega⟩
  have hzero : stableExponent A t₀ (stableLeadNode A) = stableLeadCoeff A := rfl
  have hmem : exponentOfCoordinates m (κ • stableExponent A t₀) ∈
      (Function.support ((stableExtractedArray X C A word) t.sign).coeff ∪
        stableExponentMonoid A) := by
    refine Or.inr ?_
    have hgen : exponentOfCoordinates m (stableExponent A t₀) ∈
        (AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
          exponentOfCoordinates m (stableExponent A t)) : Set (Retest.FlagExponent m)) :=
      AddSubmonoid.subset_closure (Set.mem_range.mpr ⟨t₀, rfl⟩)
    have hsm := (AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
      exponentOfCoordinates m (stableExponent A t))).nsmul_mem hgen κ
    rw [← exponentOfCoordinates_nsmul_local] at hsm
    exact hsm
  have hbandval : t.band.val = (stableLeadNode A).val := by rw [hj]
  refine ⟨κ • stableExponent A t₀, hmem, ?_, ?_⟩
  · funext l
    have hval := congrFun hprez l
    simp only [PacketLabel.takePrefix]
    rw [hval]
    show (κ • stableExponent A t₀) ⟨l.val, lt_trans l.isLt t.band.isLt⟩ = 0
    simp only [Pi.smul_apply]
    have hlv : l.val < (stableLeadNode A).val := by
      have := l.isLt; omega
    rw [stableExponent_zero_before A t₀
      ⟨l.val, lt_trans hlv (stableLeadNode A).isLt⟩ hlv, smul_zero]
  · show (κ • stableExponent A t₀) t.band = stableLeadCoeff A * κ
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show stableExponent A t₀ t.band = stableLeadCoeff A from by
      rw [hj]; exact hzero]
    ring


/-- At a present label of the leading band, a truncation term is on the charge grid iff it is
`A₀ κ` for some `κ < Kc`. -/
private theorem lead_terms_grid {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = stableLeadNode A) (Kc : ℕ)
    (hKc : ∀ κ : ℕ, κ < Kc ↔ stableLeadCoeff A * (κ : ℝ) < max 0 t.budget + 1) :
    ∀ c : ℝ, (c ∈ ((stableRequestPlan X C hC A word R').truncation t ht).terms ∧
        ∃ κ : ℕ, c = stableLeadCoeff A * (κ : ℝ)) ↔
      ∃ κ : ℕ, κ < Kc ∧ c = stableLeadCoeff A * (κ : ℝ) := by
  classical
  intro c
  have htrunc : (stableRequestPlan X C hC A word R').truncation t ht =
      sourcePrefixTruncation (stableTree X C A word) t.sign t.band t.prefixValues t.budget := rfl
  have hex : ∀ a : ℝ, a ∈ ((stableRequestPlan X C hC A word R').truncation t ht).terms ↔
      a ∈ (stableTree X C A word).children t.sign t.band t.prefixValues ∧
        a < max 0 t.budget + 1 := by
    intro a
    rw [htrunc, PrefixTruncation.exact_terms]
    rfl
  constructor
  · rintro ⟨hc, κ, rfl⟩
    refine ⟨κ, ?_, rfl⟩
    have hlt := (hex (stableLeadCoeff A * (κ : ℝ))).mp hc |>.2
    rw [hKc κ]
    exact hlt
  · rintro ⟨κ, hκ, rfl⟩
    refine ⟨?_, κ, rfl⟩
    rw [hex]
    refine ⟨lead_children_grid X A word t hpres hj κ, ?_⟩
    rw [hKc κ] at hκ
    exact hκ

/-- The truncated transition sum at a present label of the leading band equals the
`Finset.range Kc` charge sum. -/
private theorem lead_transition_sum {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = stableLeadNode A) (Kc : ℕ) (hA₀ : 0 < stableLeadCoeff A)
    (hKc : ∀ κ : ℕ, κ < Kc ↔ stableLeadCoeff A * (κ : ℝ) < max 0 t.budget + 1)
    (terms : Finset ℝ)
    (hteq : ∀ c : ℝ, (c ∈ terms ∧ ∃ κ : ℕ, c = stableLeadCoeff A * (κ : ℝ)) ↔
      ∃ κ : ℕ, κ < Kc ∧ c = stableLeadCoeff A * (κ : ℝ))
    (x : ComplexSpace (n + k)) :
    ∑ c ∈ terms,
        Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) x t.band) *
          stableRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x =
      ∑ κ ∈ Finset.range Kc,
        Complex.exp (-((stableLeadCoeff A * κ : ℝ) : ℂ) * flagScales (stableChartExtension A) x
          t.band) *
          stablePrefixValue X C word (stableChartData A) (t.band.val + 1)
            (by have := t.band.isLt; omega) (leadPrefixAt A t.band κ) x := by
  classical
  set g : ℝ → ℂ := fun c =>
    Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) x t.band) *
      stableRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x with hg
  have hfilter : terms.filter (fun c => ∃ κ : ℕ, c = stableLeadCoeff A * (κ : ℝ)) =
      (Finset.range Kc).image (fun κ : ℕ => stableLeadCoeff A * (κ : ℝ)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hc, κ, rfl⟩
      obtain ⟨κ', hκ', heq⟩ := (hteq _).mp ⟨hc, κ, rfl⟩
      exact ⟨κ', hκ', heq.symm⟩
    · rintro ⟨κ, hκ, rfl⟩
      exact (hteq _).mpr ⟨κ, hκ, rfl⟩
  have hsplit : ∑ c ∈ terms, g c =
      ∑ c ∈ terms.filter (fun c => ∃ κ : ℕ, c = stableLeadCoeff A * (κ : ℝ)), g c := by
    have h := Finset.sum_filter_add_sum_filter_not (s := terms)
      (p := fun c => ∃ κ : ℕ, c = stableLeadCoeff A * (κ : ℝ)) (f := g)
    have hz : ∑ c ∈ terms.filter (fun c => ¬ ∃ κ : ℕ, c = stableLeadCoeff A * (κ : ℝ)), g c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [Finset.mem_filter] at hc
      show Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) x t.band) *
        stableRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x = 0
      rw [lead_child_value_zero X A word t hpres hj
        (fun κ hcon => hc.2 ⟨κ, hcon⟩) x, mul_zero]
    rw [hz, add_zero] at h
    exact h.symm
  rw [hsplit, hfilter, Finset.sum_image]
  · refine Finset.sum_congr rfl fun κ _ => ?_
    have hκchild : stableLeadCoeff A * (κ : ℝ) ∈
        (stableTree X C A word).children t.sign t.band t.prefixValues :=
      lead_children_grid X A word t hpres hj κ
    have hnext' : t.band.val + 1 < m := by
      have := lead_succ_lt A
      omega
    have hbig' : ¬ t.band.val + 1 ≤ (stableLeadNode A).val := by
      have := hj
      omega
    show g (stableLeadCoeff A * (κ : ℝ)) = _
    have hraw := stableRawFun_child_lead X A word t.sign t.prefixValues
      (lead_prefix_zero X A word t hpres hj) hnext' hbig' κ hκchild x
    show Complex.exp (-((stableLeadCoeff A * (κ : ℝ) : ℝ) : ℂ) *
        flagScales (stableChartExtension A) x t.band) *
      stableRawFun X C A word t.sign
        (PacketLabel.child t.band t.prefixValues (stableLeadCoeff A * (κ : ℝ))) x = _
    rw [hraw]
  · intro a _ b _ hab
    have : (a : ℝ) = (b : ℝ) := mul_left_cancel₀ hA₀.ne' hab
    exact_mod_cast this


/-- `Kc - 1` is strictly below the cutoff over `A₀`. -/
private theorem leadKc_lower_bound (B : ℝ) {A₀ : ℝ} (hA₀ : 0 < A₀) :
    A₀ * ((Nat.ceil ((max 0 B + 1) / A₀) : ℝ) - 1) < max 0 B + 1 := by
  have hq : (0 : ℝ) < (max 0 B + 1) / A₀ := by positivity
  have hpos : 0 < Nat.ceil ((max 0 B + 1) / A₀) := Nat.ceil_pos.mpr hq
  have hceil1 : (1 : ℕ) ≤ Nat.ceil ((max 0 B + 1) / A₀) := hpos
  have hlt : (Nat.ceil ((max 0 B + 1) / A₀) : ℝ) - 1 < (max 0 B + 1) / A₀ := by
    have := Nat.ceil_lt_add_one hq.le
    linarith
  calc A₀ * ((Nat.ceil ((max 0 B + 1) / A₀) : ℝ) - 1) < A₀ * ((max 0 B + 1) / A₀) :=
        mul_lt_mul_of_pos_left hlt hA₀
    _ = max 0 B + 1 := mul_div_cancel₀ _ hA₀.ne'

/-- The cutoff is at most `A₀ Kc`. -/
private theorem leadKc_upper_bound (B : ℝ) {A₀ : ℝ} (hA₀ : 0 < A₀) :
    max 0 B + 1 ≤ A₀ * (Nat.ceil ((max 0 B + 1) / A₀) : ℝ) := by
  have hle : (max 0 B + 1) / A₀ ≤ (Nat.ceil ((max 0 B + 1) / A₀) : ℝ) := Nat.le_ceil _
  calc max 0 B + 1 = A₀ * ((max 0 B + 1) / A₀) := (mul_div_cancel₀ _ hA₀.ne').symm
    _ ≤ A₀ * (Nat.ceil ((max 0 B + 1) / A₀) : ℝ) := mul_le_mul_of_nonneg_left hle hA₀.le

/-- The sum over the charge grid, written at an arbitrary band `i` that is the leading node. -/
private theorem lead_bound_generalise {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (i : Fin m) (hj : i = stableLeadNode A) (Kc : ℕ) (x : ComplexSpace (n + k)) :
    (∑ κ ∈ Finset.range Kc,
        Complex.exp (-((stableLeadCoeff A * κ : ℝ) : ℂ) * flagScales (stableChartExtension A) x i) *
          stablePrefixValue X C word (stableChartData A) (i.val + 1)
            (by have := i.isLt; omega) (leadPrefixAt A i κ) x) =
    (∑ κ ∈ Finset.range Kc,
        Complex.exp (-((stableLeadCoeff A * κ : ℝ) : ℂ) * flagScales (stableChartExtension A) x (stableLeadNode A)) *
          stablePrefixValue X C word (stableChartData A) ((stableLeadNode A).val + 1)
            (by have := (stableLeadNode A).isLt; omega) (stableLeadPrefix A κ) x) := by
  subst hj
  simp only [leadPrefixAt_eq]

/-- Main result: at a present label of the leading band the transition value is the central
value minus the charge children `A₀ κ`, `κ < Kc`. -/
private theorem stableTransitionFun_lead_aux {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = stableLeadNode A) :
    ∃ (Kc : ℕ) (hlt : (stableLeadNode A).val + 1 ≤ m),
      (stableLeadCoeff A * (Kc - 1 : ℝ) < max 0 t.budget + 1) ∧
      max 0 t.budget + 1 ≤ stableLeadCoeff A * Kc ∧
      ∀ x, stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms x =
        stableComplexJet Φ C word ((stableChartData A).point x) -
          ∑ κ ∈ Finset.range Kc,
            Complex.exp (-((stableLeadCoeff A * κ : ℝ) : ℂ) * flagScales (stableChartExtension A) x (stableLeadNode A)) *
              stablePrefixValue X C word (stableChartData A) ((stableLeadNode A).val + 1) hlt
                (stableLeadPrefix A κ) x := by
  classical
  have hA₀ : 0 < stableLeadCoeff A := stableLeadCoeff_pos A
  refine ⟨Nat.ceil ((max 0 t.budget + 1) / stableLeadCoeff A), ?_, ?_, ?_, ?_⟩
  · have := lead_succ_lt A
    omega
  · exact leadKc_lower_bound t.budget hA₀
  · exact leadKc_upper_bound t.budget hA₀
  · intro x
    have hKc : ∀ κ : ℕ, κ < Nat.ceil ((max 0 t.budget + 1) / stableLeadCoeff A) ↔
        stableLeadCoeff A * (κ : ℝ) < max 0 t.budget + 1 := by
      intro κ
      rw [Nat.lt_ceil]
      constructor
      · intro h
        calc stableLeadCoeff A * (κ : ℝ) <
              stableLeadCoeff A * ((max 0 t.budget + 1) / stableLeadCoeff A) :=
              mul_lt_mul_of_pos_left h hA₀
          _ = max 0 t.budget + 1 := mul_div_cancel₀ _ hA₀.ne'
      · intro h
        rw [lt_div_iff₀ hA₀]
        linarith
    have hteq := lead_terms_grid X hC A word R' t ht hpres hj
      (Nat.ceil ((max 0 t.budget + 1) / stableLeadCoeff A)) hKc
    have hsum := lead_transition_sum X A word t hpres hj
      (Nat.ceil ((max 0 t.budget + 1) / stableLeadCoeff A)) hA₀ hKc
      ((stableRequestPlan X C hC A word R').truncation t ht).terms hteq x
    have hparent : stableRawFun X C A word t.sign
        ⟨t.band.castSucc, t.prefixValues⟩ x =
        stableComplexJet Φ C word ((stableChartData A).point x) :=
      stableRawFun_lead_value X A word t hpres hj x
    unfold stableTransitionFun
    rw [hparent, hsum, lead_bound_generalise X A word t.band hj _ x]

/- Proof sketch. Let `i := stableLeadNode A`, `t.band = i`. Present label at band `i` (`hpres`): every exponent of
`support ∪ stableExponentMonoid A` vanishes before `i` (`stableExtractedArray_support_before`; monoid generators
`stableExponent A t` vanish before `i`), so `t.prefixValues = 0`; its node-`i` coordinate is `A₀ (β₀ + β₁ + ∑_unused β_u)` for
monoid elements (the generators' node-`i` coordinates are `A₀` for `ζ`, `Z_i ζ`, unused slots and `0` for `h₀` and used
ratios) and likewise for the support, so `children sign i 0 = {A₀ κ | κ : ℕ}` (every `κ` is reached by `κ • exponent 0`).
The plan truncation (`sourcePrefixTruncation`, cutoff `max 0 budget + 1`) has terms `{A₀ κ | A₀ κ < cut}`; reindex the
Finset sum by `κ ∈ Finset.range Kc` with `Kc := ⌈cut / A₀⌉₊` (`A₀ > 0`; `κ ↦ A₀ κ` injective). The raw value at the label is
the central value (`stableRawFun`, band `≤ lead`); at the child `PacketLabel.child i 0 (A₀ κ)` (band `i + 1`, present,
not terminal since `i + 1 ≤ σ(i) < m`, `> lead`) it is `stablePrefixValue … (i+1) _ (stableLeadPrefix A κ)` (the child
prefix is `Fin.snoc 0 (A₀ κ) = stableLeadPrefix A κ`, funext). -/
/-- At a present label of the leading band the transition value of the stable jet is the central value minus the charge
children `A₀ κ`, `κ < Kc`, each with its extracted exponential and its weighted prefix function. -/
theorem stableTransitionFun_lead (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = stableLeadNode A) :
    ∃ (Kc : ℕ) (hlt : (stableLeadNode A).val + 1 ≤ m),
      (stableLeadCoeff A * (Kc - 1 : ℝ) < max 0 t.budget + 1) ∧ max 0 t.budget + 1 ≤ stableLeadCoeff A * Kc ∧
      ∀ x, stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms x =
        stableComplexJet Φ C word ((stableChartData A).point x) -
          ∑ κ ∈ Finset.range Kc,
            Complex.exp (-((stableLeadCoeff A * κ : ℝ) : ℂ) * flagScales (stableChartExtension A) x (stableLeadNode A)) *
              stablePrefixValue X C word (stableChartData A) ((stableLeadNode A).val + 1) hlt
                (stableLeadPrefix A κ) x := by
  exact stableTransitionFun_lead_aux X hC A word R' t ht hpres hj

end Hilbert16.OneRateLayers
