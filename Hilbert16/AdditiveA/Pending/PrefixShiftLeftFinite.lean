import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# The prefactor shifts are prefix left finite
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem PrefixLeftFinite.finiteChargeSlices {i : Fin m} {w : ℝ} (hw : 0 < w)
    (A : ℕ → Set (Retest.FlagExponent m)) (hA : ∀ N, (A N).Finite)
    (hcoord : ∀ N ν, ν ∈ A N →
      (∀ j, j < i → exponentCoordinates m ν j = 0) ∧
        exponentCoordinates m ν i = (N : ℝ) * w) :
    Retest.PrefixLeftFinite (⋃ N, A N) := by
  revert i w hw A hA hcoord
  induction m with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    intro i w hw A hA hcoord
    cases i using Fin.cases with
    | zero =>
      constructor
      · intro M
        have hbound : {N : ℕ | (N : ℝ) * w ≤ M}.Finite := by
          obtain ⟨K, hK⟩ := exists_nat_gt (M / w)
          refine (Set.finite_Iio K).subset ?_
          intro N hN
          have hN' : (N : ℝ) ≤ M / w := (le_div_iff₀ hw).2 hN
          exact_mod_cast hN'.trans_lt hK
        have hhead : Retest.headSupport (⋃ N, A N) ⊆
            Set.range (fun N : ℕ => (N : ℝ) * w) := by
          rintro a ⟨ν, hν, hval⟩
          rcases Set.mem_iUnion.mp hν with ⟨N, hν⟩
          have hi := (hcoord N ν hν).2
          have heq : (N : ℝ) * w = a := by
            simpa [exponentCoordinates] using hi.symm.trans hval
          exact ⟨N, heq⟩
        refine (hbound.image (fun N : ℕ => (N : ℝ) * w)).subset ?_
        intro a ha
        rcases hhead ha.1 with ⟨N, hEq⟩
        exact ⟨N, by simpa [hEq] using ha.2, hEq⟩
      · intro a
        by_cases hex : ∃ N : ℕ, a = (N : ℝ) * w
        · obtain ⟨N, hN⟩ := hex
          have hsub : Retest.tailSupport (⋃ N, A N) a ⊆ Retest.tailSupport (A N) a := by
            intro ν hν
            change toLex (a, ν) ∈ ⋃ N', A N' at hν
            rcases Set.mem_iUnion.mp hν with ⟨N', hν⟩
            have hhead := (hcoord N' (toLex (a, ν)) hν).2
            have heq : (N' : ℝ) * w = (N : ℝ) * w := by
              simpa [exponentCoordinates, hN] using hhead.symm
            have hcast : (N' : ℝ) = (N : ℝ) := by nlinarith
            have hN' : N' = N := by exact_mod_cast hcast
            subst N'
            exact hν
          exact ((Retest.PrefixLeftFinite.of_finite (hA N)).2 a).mono hsub
        · have hempty : Retest.tailSupport (⋃ N, A N) a = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro ν hν
            change toLex (a, ν) ∈ ⋃ N, A N at hν
            rcases Set.mem_iUnion.mp hν with ⟨N, hν⟩
            have hhead := (hcoord N (toLex (a, ν)) hν).2
            have heq : a = (N : ℝ) * w := by
              simpa [exponentCoordinates] using hhead
            exact hex ⟨N, heq⟩
          rw [hempty]
          exact Retest.PrefixLeftFinite.of_finite Set.finite_empty
    | succ i =>
      have hhead : Retest.headSupport (⋃ N, A N) ⊆ {0} := by
        rintro a ⟨ν, hν, hval⟩
        rcases Set.mem_iUnion.mp hν with ⟨N, hν⟩
        have hz := (hcoord N ν hν).1 0 (by simp)
        have heq : (ofLex ν).1 = 0 := by
          simpa [exponentCoordinates] using hz
        change a = 0
        rw [← hval]
        exact heq
      constructor
      · intro M
        refine (Set.finite_singleton (0 : ℝ)).subset ?_
        intro a ha
        exact hhead ha.1
      · intro a
        by_cases ha : a = 0
        · subst a
          have htail : Retest.tailSupport (⋃ N, A N) 0 = ⋃ N, Retest.tailSupport (A N) 0 := by
            ext ν
            constructor
            · intro hν
              change toLex (0, ν) ∈ ⋃ N, A N at hν
              rcases Set.mem_iUnion.mp hν with ⟨N, hN⟩
              apply Set.mem_iUnion.mpr
              refine ⟨N, ?_⟩
              change toLex (0, ν) ∈ A N
              exact hN
            · intro hν
              rcases Set.mem_iUnion.mp hν with ⟨N, hN⟩
              change toLex (0, ν) ∈ A N at hN
              change toLex (0, ν) ∈ ⋃ N, A N
              exact Set.mem_iUnion.mpr ⟨N, hN⟩
          rw [htail]
          apply ih (i := i) (w := w) hw (fun N => Retest.tailSupport (A N) 0)
          · intro N
            exact Set.Finite.preimage
              (f := fun x : Retest.FlagExponent m => toLex (0, x))
              (fun _ _ _ _ h => congrArg (fun z : Retest.FlagExponent (m + 1) => (ofLex z).2) h)
              (hA N)
          · intro N ν hν
            change toLex (0, ν) ∈ A N at hν
            have hν' := hcoord N (toLex (0, ν)) hν
            constructor
            · intro j hj
              have h := hν'.1 (Fin.succ j) (Fin.succ_lt_succ_iff.mpr hj)
              simpa [exponentCoordinates] using h
            · simpa [exponentCoordinates] using hν'.2
        · have hempty : Retest.tailSupport (⋃ N, A N) a = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro ν hν
            change toLex (a, ν) ∈ ⋃ N, A N at hν
            rcases Set.mem_iUnion.mp hν with ⟨N, hν⟩
            have hz := (hcoord N (toLex (a, ν)) hν).1 0 (by simp)
            have heq : a = 0 := by simpa [exponentCoordinates] using hz
            exact ha heq
          rw [hempty]
          exact Retest.PrefixLeftFinite.of_finite Set.finite_empty

private theorem logChoiceShift_eq_zero_of_coord_le (j : Fin m) (u : Fin m)
    (hju : j ≤ u) (v : Option (Fin m)) : logChoiceShift F u v j = 0 := by
  cases v with
  | none => simp [logChoiceShift]
  | some v =>
    by_cases hnonzero : F.coefficient u v ≠ 0
    ·
      have huv : u < v := lt_of_not_ge (fun hv => hnonzero (F.triangular u v hv))
      have hjv : j ≤ v := le_trans hju (le_of_lt huv)
      simp [logChoiceShift, hnonzero, F.triangular v j hjv]
    · simp [logChoiceShift, hnonzero]

private theorem chargeBaseShift_prefix {hmodel : IsAdditiveModel model}
    (G : PrimitiveFlagMap model D) :
    0 < chargeBaseShift hmodel G (additiveOuterLeadNode hmodel G) ∧
      ∀ j : Fin m, j < additiveOuterLeadNode hmodel G → chargeBaseShift hmodel G j = 0 := by
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  have hA0 : 0 < P1.coefficient i := additiveOuterLeadCoeff_pos hmodel G
  have hP1_low : ∀ u, u < i → P1.coefficient u = 0 :=
    (Classical.choose_spec P1.positive_leading).2
  unfold chargeBaseShift
  cases hc : G.clockExpression 0 with
  | ordinary _ => exact ⟨hA0, hP1_low⟩
  | primary r0 =>
    have hil : i < primaryLead (G.primary r0) :=
      (inner_retirement_order_local hmodel G hc).1
    have hP0_low : ∀ u, u < primaryLead (G.primary r0) → (G.primary r0).coefficient u = 0 :=
      (Classical.choose_spec (G.primary r0).positive_leading).2
    have hP0_i : (G.primary r0).coefficient i = 0 := hP0_low i hil
    refine ⟨?_, fun u hui => ?_⟩
    · change 0 < P1.coefficient i - (G.primary r0).coefficient i
      rw [hP0_i, sub_zero]
      exact hA0
    · change P1.coefficient u - (G.primary r0).coefficient u = 0
      rw [hP1_low u hui, hP0_low u (lt_trans hui hil), sub_zero]

private theorem finite_range_local {α β : Type*} [Finite α] (f : α → β) :
    (Set.range f).Finite := by
  classical
  simpa only [Set.image_univ] using (Set.toFinite (Set.univ : Set α)).image f

private theorem boundedPrefactorShift_prefix {hmodel : IsAdditiveModel model}
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (n' : ℕ)
    (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m))
    (j : Fin m) (hji : j ≤ additiveOuterLeadNode hmodel G) :
    boundedPrefactorShift hmodel X G n' bpow δ j =
      (n' : ℝ) * chargeBaseShift hmodel G j := by
  let i := additiveOuterLeadNode hmodel G
  have hcoeff : F.coefficient i j = 0 := F.triangular i j hji
  simp [boundedPrefactorShift, i, hcoeff,
    logChoiceShift_eq_zero_of_coord_le j i hji]

private theorem largePrefactorShift_prefix {hmodel : IsAdditiveModel model}
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m))
    (h0 : G.clockExpression 0 = .primary r0) (j : Fin m)
    (hji : j ≤ additiveOuterLeadNode hmodel G) :
    largePrefactorShift hmodel X G r0 n' π γ δ j =
      (n' : ℝ) * chargeBaseShift hmodel G j := by
  let i := additiveOuterLeadNode hmodel G
  let l := primaryLead (G.primary r0)
  have hil : i < l := (inner_retirement_order_local hmodel G h0).1
  have hjl : j ≤ l := le_of_lt (lt_of_le_of_lt hji hil)
  have hcoeffi : F.coefficient i j = 0 := F.triangular i j hji
  have hcoeffl : F.coefficient l j = 0 := F.triangular l j hjl
  simp [largePrefactorShift, i, l, hcoeffi, hcoeffl,
    logChoiceShift_eq_zero_of_coord_le j i hji,
    logChoiceShift_eq_zero_of_coord_le j l hjl]

/- Proof sketch. Source: `06-additive.tex:1420–1430` ("at a fixed charge there are finitely many prefactor translations").
In every shift the charge part `n' • chargeBaseShift hmodel G` has first nonzero coordinate the leading node `i` of the outer
clock, with positive value (`P1.coefficient`, minus `P0.coefficient` for a primary inner clock, whose lead is later);
the other terms (`(π.1/d) • F.coefficient l`, `(π.2.1/d) • F.coefficient i`, `logChoiceShift`) vanish at the nodes `≤ i`.
So below any bound at the prefix up to `i` only finitely many charges `n'` occur, and at each charge finitely many
`(r0, sign, π, γ, δ)` (finite `prefactors`, `boundedPrefactors`, function types). Induct on coordinates as in
`arraySummable_charge_family` (AdditiveA/Pending/ChargeFamilySummable.lean); `PrefixLeftFinite.biUnion`, `.of_finite`. -/
/-- The prefactor translations are prefix left finite. -/
theorem additivePrefactorShifts_prefixLeftFinite (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    Retest.PrefixLeftFinite (additivePrefactorShifts hmodel X G word) := by
  classical
  let i := additiveOuterLeadNode hmodel G
  let w := chargeBaseShift hmodel G i
  let A₁ (N : ℕ) : Set (Retest.FlagExponent m) :=
    ⋃ sign ∈ (Set.univ : Set Bool),
      ⋃ π ∈ (↑(X.prefactors word sign N) : Set (ℤ × ℤ × ℕ × ℕ)),
        Set.range fun δ : Fin π.2.2.2 → Option (Fin m) =>
          exponentOfCoordinates m
            (boundedPrefactorShift hmodel X G N π.2.1 δ)
  let A₂ (N : ℕ) : Set (Retest.FlagExponent m) :=
    ⋃ sign ∈ (Set.univ : Set Bool),
      ⋃ π ∈ (↑(X.boundedPrefactors word sign N) : Set (ℤ × ℕ)),
        Set.range fun δ : Fin π.2 → Option (Fin m) =>
          exponentOfCoordinates m
            (boundedPrefactorShift hmodel X G N π.1 δ)
  let R : Set (Fin G.primaryCount) := {r0 | G.clockExpression 0 = .primary r0}
  let A₃ (N : ℕ) : Set (Retest.FlagExponent m) :=
    ⋃ r0 ∈ R, ⋃ sign ∈ (Set.univ : Set Bool),
        ⋃ π ∈ (↑(X.prefactors word sign N) : Set (ℤ × ℤ × ℕ × ℕ)),
          Set.range fun q :
              (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m)) =>
            exponentOfCoordinates m
              (largePrefactorShift hmodel X G r0 N π q.1 q.2)
  let A (N : ℕ) : Set (Retest.FlagExponent m) := A₁ N ∪ A₂ N ∪ A₃ N
  have hA₁ : ∀ N, (A₁ N).Finite := by
    intro N
    change (⋃ sign ∈ (Set.univ : Set Bool),
        ⋃ π ∈ (↑(X.prefactors word sign N) : Set (ℤ × ℤ × ℕ × ℕ)),
          Set.range fun δ : Fin π.2.2.2 → Option (Fin m) =>
            exponentOfCoordinates m (boundedPrefactorShift hmodel X G N π.2.1 δ)).Finite
    exact Set.finite_univ.biUnion fun sign _ =>
      (X.prefactors word sign N).finite_toSet.biUnion fun π _ => finite_range_local _
  have hA₂ : ∀ N, (A₂ N).Finite := by
    intro N
    change (⋃ sign ∈ (Set.univ : Set Bool),
        ⋃ π ∈ (↑(X.boundedPrefactors word sign N) : Set (ℤ × ℕ)),
          Set.range fun δ : Fin π.2 → Option (Fin m) =>
            exponentOfCoordinates m (boundedPrefactorShift hmodel X G N π.1 δ)).Finite
    exact Set.finite_univ.biUnion fun sign _ =>
      (X.boundedPrefactors word sign N).finite_toSet.biUnion fun π _ => finite_range_local _
  have hA₃ : ∀ N, (A₃ N).Finite := by
    intro N
    change (⋃ r0 ∈ R, ⋃ sign ∈ (Set.univ : Set Bool),
        ⋃ π ∈ (↑(X.prefactors word sign N) : Set (ℤ × ℤ × ℕ × ℕ)),
          Set.range fun q :
              (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m)) =>
            exponentOfCoordinates m (largePrefactorShift hmodel X G r0 N π q.1 q.2)).Finite
    have hR : R.Finite := Set.toFinite R
    exact hR.biUnion fun r0 _ => Set.finite_univ.biUnion fun sign _ =>
      (X.prefactors word sign N).finite_toSet.biUnion fun π _ => finite_range_local _
  have hA : ∀ N, (A N).Finite := by
    intro N
    exact ((hA₁ N).union (hA₂ N)).union (hA₃ N)
  have hcoord : ∀ N ν, ν ∈ A N →
      (∀ j, j < i → exponentCoordinates m ν j = 0) ∧
        exponentCoordinates m ν i = (N : ℝ) * w := by
    intro N ν hν
    change ((ν ∈ A₁ N ∨ ν ∈ A₂ N) ∨ ν ∈ A₃ N) at hν
    rcases hν with hν | hν
    · change (ν ∈ A₁ N ∨ ν ∈ A₂ N) at hν
      rcases hν with hν | hν
      · simp only [A₁, Set.mem_iUnion] at hν
        rcases hν with ⟨sign, hν⟩
        rcases hν with ⟨_, hν⟩
        rcases hν with ⟨π, hν⟩
        rcases hν with ⟨hπ, hν⟩
        rcases hν with ⟨δ, rfl⟩
        constructor
        · intro j hji
          rw [exponentCoordinates_ofCoordinates]
          rw [boundedPrefactorShift_prefix X G N π.2.1 δ j (le_of_lt hji)]
          simp [(chargeBaseShift_prefix G).2 j hji]
        · rw [exponentCoordinates_ofCoordinates]
          rw [boundedPrefactorShift_prefix X G N π.2.1 δ i le_rfl]
      · simp only [A₂, Set.mem_iUnion] at hν
        rcases hν with ⟨sign, hν⟩
        rcases hν with ⟨_, hν⟩
        rcases hν with ⟨π, hν⟩
        rcases hν with ⟨hπ, hν⟩
        rcases hν with ⟨δ, rfl⟩
        constructor
        · intro j hji
          rw [exponentCoordinates_ofCoordinates]
          rw [boundedPrefactorShift_prefix X G N π.1 δ j (le_of_lt hji)]
          simp [(chargeBaseShift_prefix G).2 j hji]
        · rw [exponentCoordinates_ofCoordinates]
          rw [boundedPrefactorShift_prefix X G N π.1 δ i le_rfl]
    · simp only [A₃, Set.mem_iUnion] at hν
      rcases hν with ⟨r0, hν⟩
      rcases hν with ⟨hr0, hν⟩
      rcases hν with ⟨sign, hν⟩
      rcases hν with ⟨_, hν⟩
      rcases hν with ⟨π, hν⟩
      rcases hν with ⟨hπ, hν⟩
      rcases hν with ⟨q, rfl⟩
      change G.clockExpression 0 = .primary r0 at hr0
      constructor
      · intro j hji
        rw [exponentCoordinates_ofCoordinates]
        rw [largePrefactorShift_prefix X G r0 N π q.1 q.2 hr0 j (le_of_lt hji)]
        simp [(chargeBaseShift_prefix G).2 j hji]
      · rw [exponentCoordinates_ofCoordinates]
        rw [largePrefactorShift_prefix X G r0 N π q.1 q.2 hr0 i le_rfl]
  have hfinite := PrefixLeftFinite.finiteChargeSlices (i := i) (w := w)
    (chargeBaseShift_prefix G).1 A hA hcoord
  have hset : (⋃ N, A N) = additivePrefactorShifts hmodel X G word := by
    ext ν
    unfold additivePrefactorShifts
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hν
      simp only [Set.mem_iUnion] at hν
      rcases hν with ⟨N, hν⟩
      change ((ν ∈ A₁ N ∨ ν ∈ A₂ N) ∨ ν ∈ A₃ N) at hν
      rcases hν with hν | hν
      · change (ν ∈ A₁ N ∨ ν ∈ A₂ N) at hν
        rcases hν with hν | hν
        · simp only [A₁, Set.mem_iUnion, Set.mem_range] at hν
          rcases hν with ⟨sign, hν⟩
          rcases hν with ⟨_, hν⟩
          rcases hν with ⟨π, hν⟩
          rcases hν with ⟨hπ, hν⟩
          rcases hν with ⟨δ, hEq⟩
          change (((∃ sign n' π δ, π ∈ X.prefactors word sign n' ∧
              ν = exponentOfCoordinates m (boundedPrefactorShift hmodel X G n' π.2.1 δ)) ∨
            (∃ sign n' π δ, π ∈ X.boundedPrefactors word sign n' ∧
              ν = exponentOfCoordinates m (boundedPrefactorShift hmodel X G n' π.1 δ))) ∨
            (∃ r0 sign n' π γ δ, G.clockExpression 0 = .primary r0 ∧
              π ∈ X.prefactors word sign n' ∧
              ν = exponentOfCoordinates m (largePrefactorShift hmodel X G r0 n' π γ δ)))
          exact Or.inl (Or.inl ⟨sign, N, π, δ, hπ, hEq.symm⟩)
        · simp only [A₂, Set.mem_iUnion, Set.mem_range] at hν
          rcases hν with ⟨sign, hν⟩
          rcases hν with ⟨_, hν⟩
          rcases hν with ⟨π, hν⟩
          rcases hν with ⟨hπ, hν⟩
          rcases hν with ⟨δ, hEq⟩
          change (((∃ sign n' π δ, π ∈ X.prefactors word sign n' ∧
              ν = exponentOfCoordinates m (boundedPrefactorShift hmodel X G n' π.2.1 δ)) ∨
            (∃ sign n' π δ, π ∈ X.boundedPrefactors word sign n' ∧
              ν = exponentOfCoordinates m (boundedPrefactorShift hmodel X G n' π.1 δ))) ∨
            (∃ r0 sign n' π γ δ, G.clockExpression 0 = .primary r0 ∧
              π ∈ X.prefactors word sign n' ∧
              ν = exponentOfCoordinates m (largePrefactorShift hmodel X G r0 n' π γ δ)))
          exact Or.inl (Or.inr ⟨sign, N, π, δ, hπ, hEq.symm⟩)
      · simp only [A₃, R, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_range] at hν
        rcases hν with ⟨r0, hν⟩
        rcases hν with ⟨h0, hν⟩
        rcases hν with ⟨sign, hν⟩
        rcases hν with ⟨_, hν⟩
        rcases hν with ⟨π, hν⟩
        rcases hν with ⟨hπ, hν⟩
        rcases hν with ⟨q, hEq⟩
        change (((∃ sign n' π δ, π ∈ X.prefactors word sign n' ∧
            ν = exponentOfCoordinates m (boundedPrefactorShift hmodel X G n' π.2.1 δ)) ∨
          (∃ sign n' π δ, π ∈ X.boundedPrefactors word sign n' ∧
            ν = exponentOfCoordinates m (boundedPrefactorShift hmodel X G n' π.1 δ))) ∨
          (∃ r0 sign n' π γ δ, G.clockExpression 0 = .primary r0 ∧
            π ∈ X.prefactors word sign n' ∧
            ν = exponentOfCoordinates m (largePrefactorShift hmodel X G r0 n' π γ δ)))
        exact Or.inr ⟨r0, sign, N, π, q.1, q.2, h0, hπ, hEq.symm⟩
    · intro hν
      simp only [Set.mem_iUnion]
      rcases hν with h12 | h3
      · rcases h12 with h1 | h2
        · rcases h1 with ⟨sign, N, π, δ, hπ, hEq⟩
          refine ⟨N, ?_⟩
          change ((ν ∈ A₁ N ∨ ν ∈ A₂ N) ∨ ν ∈ A₃ N)
          apply Or.inl
          apply Or.inl
          simp only [A₁, Set.mem_iUnion, Set.mem_range]
          refine ⟨sign, Set.mem_univ sign, π, hπ, δ, ?_⟩
          exact hEq.symm
        · rcases h2 with ⟨sign, N, π, δ, hπ, hEq⟩
          refine ⟨N, ?_⟩
          change ((ν ∈ A₁ N ∨ ν ∈ A₂ N) ∨ ν ∈ A₃ N)
          apply Or.inl
          apply Or.inr
          simp only [A₂, Set.mem_iUnion, Set.mem_range]
          refine ⟨sign, Set.mem_univ sign, π, hπ, δ, ?_⟩
          exact hEq.symm
      · rcases h3 with ⟨r0, sign, N, π, γ, δ, h0, hπ, hEq⟩
        refine ⟨N, ?_⟩
        change ((ν ∈ A₁ N ∨ ν ∈ A₂ N) ∨ ν ∈ A₃ N)
        apply Or.inr
        simp only [A₃, R, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_range]
        refine ⟨r0, h0, sign, Set.mem_univ sign, π, hπ, (γ, δ), ?_⟩
        exact hEq.symm
  rw [← hset]
  exact hfinite

end Hilbert16.AdditiveA
