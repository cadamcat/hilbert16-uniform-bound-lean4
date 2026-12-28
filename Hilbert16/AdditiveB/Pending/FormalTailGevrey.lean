import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels
/-! # Gevrey bounds of whole fixed-side tails of the formal residual coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-! ## Section 1: Slow argument projections, formal rooms, and recursion unfolding -/

/-- The ordinary parameter slots of the slow arguments. -/
private def formalParams (S : AdditiveBSpec) (x : AdditiveBSlowArguments S) :
    ComplexSpace S.ordinaryDimension :=
  fun i => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))

/-- Decoupled open box in the slow arguments with separate profile, state, and parameter radii. -/
private def formalRoom (S : AdditiveBSpec) (rProf rState rParam : ℝ) :
    Set (AdditiveBSlowArguments S) :=
  {x | ‖formalProfiles S x‖ < rProf ∧
    ‖formalState S x - (S.stateCenter : ℂ)‖ < rState ∧
    ‖formalParams S x - complexify S.parameterCenter‖ < rParam}

private lemma continuous_formalProfiles (S : AdditiveBSpec) :
    Continuous (formalProfiles S) :=
  continuous_pi fun _ => continuous_apply _

private lemma continuous_formalState (S : AdditiveBSpec) :
    Continuous (formalState S) :=
  continuous_apply _

private lemma continuous_formalParams (S : AdditiveBSpec) :
    Continuous (formalParams S) :=
  continuous_pi fun _ => continuous_apply _

private lemma isOpen_formalRoom (S : AdditiveBSpec) (rProf rState rParam : ℝ) :
    IsOpen (formalRoom S rProf rState rParam) := by
  refine (isOpen_lt (continuous_formalProfiles S).norm continuous_const).inter ?_
  refine (isOpen_lt ((continuous_formalState S).sub continuous_const).norm continuous_const).inter ?_
  exact isOpen_lt ((continuous_formalParams S).sub continuous_const).norm continuous_const

private lemma formalRoom_mono {S : AdditiveBSpec} {rProf rProf' rState rState' rParam rParam' : ℝ}
    (hP : rProf ≤ rProf') (hS : rState ≤ rState') (hA : rParam ≤ rParam') :
    formalRoom S rProf rState rParam ⊆ formalRoom S rProf' rState' rParam' := by
  intro x ⟨hxP, hxS, hxA⟩
  exact ⟨lt_of_lt_of_le hxP hP, lt_of_lt_of_le hxS hS, lt_of_lt_of_le hxA hA⟩

private lemma additiveBFormalBox_subset_formalRoom (S : AdditiveBSpec) (r₁ r₂ : ℝ) :
    additiveBFormalBox S r₁ r₂ ⊆ formalRoom S r₁ r₂ r₂ := by
  intro x ⟨hprof, hord⟩
  refine ⟨hprof, ?_, ?_⟩
  · have hle : ‖formalState S x - (S.stateCenter : ℂ)‖ ≤
        ‖(fun k => x (Fin.natAdd (S.slow.count + 1) k)) - additiveBSlowCenter S‖ := by
      have hcenter : additiveBSlowCenter S (Fin.castAdd S.ordinaryDimension (0 : Fin 1)) =
          (S.stateCenter : ℂ) := by
        simp [additiveBSlowCenter]
      rw [← hcenter]
      exact norm_le_pi_norm
        ((fun k => x (Fin.natAdd (S.slow.count + 1) k)) - additiveBSlowCenter S)
        (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
    exact lt_of_le_of_lt hle hord
  · have hle : ‖formalParams S x - complexify S.parameterCenter‖ ≤
        ‖(fun k => x (Fin.natAdd (S.slow.count + 1) k)) - additiveBSlowCenter S‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      have hcenter : additiveBSlowCenter S (Fin.natAdd 1 i) =
          complexify S.parameterCenter i := by
        simp [additiveBSlowCenter]
      change ‖x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)) -
        complexify S.parameterCenter i‖ ≤ _
      rw [← hcenter]
      exact norm_le_pi_norm
        ((fun k => x (Fin.natAdd (S.slow.count + 1) k)) - additiveBSlowCenter S)
        (Fin.natAdd 1 i)
    exact lt_of_le_of_lt hle hord

@[simp] private lemma formalProfiles_additiveBSlowState (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) (u : ℂ) :
    formalProfiles S (additiveBSlowState S x u) = formalProfiles S x := by
  funext i
  simp [formalProfiles, additiveBSlowState]

@[simp] private lemma formalState_additiveBSlowState (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) (u : ℂ) :
    formalState S (additiveBSlowState S x u) = u := by
  simp [formalState, additiveBSlowState]

@[simp] private lemma formalParams_additiveBSlowState (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) (u : ℂ) :
    formalParams S (additiveBSlowState S x u) = formalParams S x := by
  funext i
  simp [formalParams, additiveBSlowState]

@[simp] private lemma additiveBSlowState_self (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) :
    additiveBSlowState S x (formalState S x) = x := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [additiveBSlowState]
  · refine Fin.addCases (fun j₀ => ?_) (fun j₁ => ?_) j
    · have hj₀ : j₀ = 0 := Subsingleton.elim _ _
      subst hj₀
      simp [additiveBSlowState, formalState]
    · simp [additiveBSlowState]

@[simp] private lemma additiveBSlowState_idem (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) (u u' : ℂ) :
    additiveBSlowState S (additiveBSlowState S x u) u' = additiveBSlowState S x u' := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [additiveBSlowState]
  · refine Fin.addCases (fun j₀ => ?_) (fun j₁ => ?_) j
    · simp [additiveBSlowState]
    · simp [additiveBSlowState]

@[simp] private lemma formalProfiles_formalProfileScale (S : AdditiveBSpec)
    (s : ℂ) (x : AdditiveBSlowArguments S) (i : Fin (S.slow.count + 1)) :
    formalProfiles S (formalProfileScale S s x) i =
      Complex.exp ((additiveSlowWeight S.slow i : ℂ) * s) * formalProfiles S x i := by
  simp [formalProfiles, formalProfileScale]

@[simp] private lemma formalState_formalProfileScale (S : AdditiveBSpec)
    (s : ℂ) (x : AdditiveBSlowArguments S) :
    formalState S (formalProfileScale S s x) = formalState S x := by
  simp [formalState, formalProfileScale]

@[simp] private lemma formalParams_formalProfileScale (S : AdditiveBSpec)
    (s : ℂ) (x : AdditiveBSlowArguments S) :
    formalParams S (formalProfileScale S s x) = formalParams S x := by
  funext i
  simp [formalParams, formalProfileScale]

@[simp] private lemma formalProfileScale_zero (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) :
    formalProfileScale S 0 x = x := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [formalProfileScale, formalProfiles]
  · simp [formalProfileScale]

private lemma residualFormalCoeffs_support_private (S : AdditiveBSpec) :
    (∀ μ j x, additiveImbalance S μ = 0 → residualFormalCoeffs S true μ j x = 0) ∧
    (∀ μ j x, additiveLeftCharge S μ = 0 ∨ additiveImbalance S μ ≠ 0 →
      residualFormalCoeffs S false μ j x = 0) := by
  constructor
  · intro μ j x h
    simp [residualFormalCoeffs, residualFormalOuter, residualFormalInner,
      residualFormalStep, residualFormalNext, h]
  · intro μ j x h
    rcases h with hleft | himb
    · simp [residualFormalCoeffs, residualFormalOuter, residualFormalInner,
        residualFormalStep, residualFormalNext, hleft]
    · simp [residualFormalCoeffs, residualFormalOuter, residualFormalInner,
        residualFormalStep, residualFormalNext, himb]

@[simp] private lemma additiveLeftCharge_zero (S : AdditiveBSpec) :
    additiveLeftCharge S 0 = 0 := by
  simp [additiveLeftCharge]

@[simp] private lemma additiveRightCharge_zero (S : AdditiveBSpec) :
    additiveRightCharge S 0 = 0 := by
  simp [additiveRightCharge]

@[simp] private lemma additiveImbalance_zero (S : AdditiveBSpec) :
    additiveImbalance S 0 = 0 := by
  simp [additiveImbalance]

@[simp] private lemma additiveFastDegree_zero {n : ℕ} :
    additiveFastDegree (0 : Fin n → ℕ) = 0 := by
  simp [additiveFastDegree]

private lemma additiveFastDegree_eq_zero_iff {n : ℕ} (μ : Fin n → ℕ) :
    additiveFastDegree μ = 0 ↔ μ = 0 := by
  constructor
  · intro h
    funext i
    have hi : μ i ≤ additiveFastDegree μ :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Pi.zero_apply]
    omega
  · rintro rfl
    simp [additiveFastDegree]

private lemma residualFormalCoeffs_zero (S : AdditiveBSpec) (kind : Bool) (j : ℕ)
    (x : AdditiveBSlowArguments S) :
    residualFormalCoeffs S kind 0 j x = 0 := by
  cases kind
  · exact (residualFormalCoeffs_support_private S).2 0 j x (Or.inl (additiveLeftCharge_zero S))
  · exact (residualFormalCoeffs_support_private S).1 0 j x (additiveImbalance_zero S)

private lemma residualFormalInner_of_ne (S : AdditiveBSpec) (j : ℕ)
    (c : AdditiveBFormalArray S) (N : ℕ) (kind : Bool) (μ : AdditiveFastIndex S)
    (i : ℕ) (x : AdditiveBSlowArguments S) (hi : i ≠ j) :
    residualFormalInner S j c N kind μ i x = c kind μ i x := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp [residualFormalInner, residualFormalStep, hi, ih]

private lemma residualFormalInner_of_deg_ge (S : AdditiveBSpec) (j : ℕ)
    (c : AdditiveBFormalArray S) (N : ℕ) (kind : Bool) (μ : AdditiveFastIndex S)
    (x : AdditiveBSlowArguments S) (hN : N ≤ additiveFastDegree μ) :
    residualFormalInner S j c N kind μ j x = c kind μ j x := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hne : additiveFastDegree μ ≠ N := by omega
    simp [residualFormalInner, residualFormalStep, hne, ih (by omega)]

private lemma residualFormalInner_of_deg_lt (S : AdditiveBSpec) (j : ℕ)
    (c : AdditiveBFormalArray S) (N : ℕ) (kind : Bool) (μ : AdditiveFastIndex S)
    (x : AdditiveBSlowArguments S) (hN : additiveFastDegree μ < N) :
    residualFormalInner S j c N kind μ j x =
      residualFormalNext S (residualFormalInner S j c (additiveFastDegree μ)) kind μ j x := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : additiveFastDegree μ = N
    · subst h
      simp [residualFormalInner, residualFormalStep]
    · have hlt : additiveFastDegree μ < N := by omega
      simp [residualFormalInner, residualFormalStep, h, ih hlt]

private lemma residualFormalOuter_of_ge (S : AdditiveBSpec) (J : ℕ)
    (kind : Bool) (μ : AdditiveFastIndex S) (i : ℕ) (x : AdditiveBSlowArguments S)
    (hi : J ≤ i) :
    residualFormalOuter S J kind μ i x = 0 := by
  induction J with
  | zero => rfl
  | succ J ih =>
    have hne : i ≠ J := by omega
    dsimp only [residualFormalOuter]
    rw [residualFormalInner_of_ne _ _ _ _ _ _ _ _ hne]
    exact ih (by omega)

private lemma residualFormalOuter_of_lt (S : AdditiveBSpec) (J : ℕ)
    (kind : Bool) (μ : AdditiveFastIndex S) (i : ℕ) (x : AdditiveBSlowArguments S)
    (hi : i < J) :
    residualFormalOuter S J kind μ i x = residualFormalCoeffs S kind μ i x := by
  induction J with
  | zero => omega
  | succ J ih =>
    by_cases h : i = J
    · subst h
      rfl
    · have hlt : i < J := by omega
      dsimp only [residualFormalOuter]
      rw [residualFormalInner_of_ne _ _ _ _ _ _ _ _ h]
      exact ih hlt

private lemma residualFormalCoeffs_eq_next_inner (S : AdditiveBSpec)
    (kind : Bool) (μ : AdditiveFastIndex S) (j : ℕ) (x : AdditiveBSlowArguments S) :
    residualFormalCoeffs S kind μ j x =
      residualFormalNext S
        (residualFormalInner S j (residualFormalOuter S j) (additiveFastDegree μ))
        kind μ j x := by
  simp [residualFormalCoeffs, residualFormalOuter, residualFormalInner, residualFormalStep]

private lemma residualFormalInner_outer_eq (S : AdditiveBSpec) (j N : ℕ)
    (kind : Bool) (μ : AdditiveFastIndex S) (i : ℕ) (x : AdditiveBSlowArguments S) :
    residualFormalInner S j (residualFormalOuter S j) N kind μ i x =
      if i < j ∨ (i = j ∧ additiveFastDegree μ < N) then
        residualFormalCoeffs S kind μ i x
      else 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hdeg : additiveFastDegree μ < N
    · simp only [lt_irrefl, true_and, false_or, hdeg, ↓reduceIte]
      rw [residualFormalInner_of_deg_lt _ _ _ _ _ _ _ hdeg,
        residualFormalCoeffs_eq_next_inner]
    · simp only [lt_irrefl, true_and, false_or, hdeg, ↓reduceIte]
      rw [residualFormalInner_of_deg_ge _ _ _ _ _ _ _ (by omega),
        residualFormalOuter_of_ge _ _ _ _ _ _ le_rfl]
  · rw [residualFormalInner_of_ne _ _ _ _ _ _ _ _ hij]
    by_cases hlt : i < j
    · simp only [hij, false_and, or_false, hlt, ↓reduceIte]
      exact residualFormalOuter_of_lt _ _ _ _ _ _ hlt
    · simp only [hij, false_and, or_false, hlt, ↓reduceIte]
      exact residualFormalOuter_of_ge _ _ _ _ _ _ (by omega)

/-! ### Polynomial coefficient & congruence helpers (`ringFastPolynomial`, `ringCompositionCoefficient`) -/

private lemma ringFastPolynomial_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (N : ℕ) (c : (Fin n → ℕ) → R) (m : Fin n →₀ ℕ) :
    (ringFastPolynomial N c).coeff m =
      if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S_fin : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S_fin, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · simp only [hN, ↓reduceIte]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc m i ≤ ∑ j : Fin n, m j :=
            Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S_fin := by
      simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ _ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · simp only [hN, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by simpa [S_fin] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

private lemma ringFastPolynomial_coeff_of_degree_le {R : Type*} [CommSemiring R] {n : ℕ}
    (N : ℕ) (c : (Fin n → ℕ) → R) (e : Fin n → ℕ)
    (he : additiveFastDegree e ≤ N) :
    (ringFastPolynomial N c).coeff (Finsupp.equivFunOnFinite.symm e) = c e := by
  rw [ringFastPolynomial_coeff]
  have h : (∑ i, (Finsupp.equivFunOnFinite.symm e) i) ≤ N := by
    simpa [additiveFastDegree] using he
  simp only [h, ↓reduceIte]
  rfl

private lemma eval₂Hom_fastLast_monomial_ring {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (ν : Fin (n + 1) →₀ ℕ) (c : R) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  let g : Fin (n + 1) → MvPolynomial (Fin n) R :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin n) : g (Fin.castSucc i) = MvPolynomial.X i := by
    dsimp [g]
    split_ifs with h
    · rfl
    · exact (h i.isLt).elim
  have hlast : g (Fin.last n) = P := by
    dsimp [g]
    split_ifs with h
    · exact (lt_irrefl n h).elim
    · rfl
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i k => g i ^ k) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f c * P ^ ν (Fin.last n) := by rw [← hmon]

private lemma coeff_mul_congr_of_le {R : Type*} [CommSemiring R] {n : ℕ}
    {P₁ P₂ Q₁ Q₂ : MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ}
    (hP : ∀ p ≤ m, P₁.coeff p = P₂.coeff p)
    (hQ : ∀ p ≤ m, Q₁.coeff p = Q₂.coeff p) :
    (P₁ * Q₁).coeff m = (P₂ * Q₂).coeff m := by
  classical
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_eq : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hx1 : x.1 ≤ m := hx_eq ▸ le_self_add
  have hx2 : x.2 ≤ m := hx_eq ▸ le_add_self
  rw [hP x.1 hx1, hQ x.2 hx2]

private lemma coeff_pow_congr_of_le {R : Type*} [CommSemiring R] {n : ℕ}
    {T₁ T₂ : MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ}
    (hT : ∀ p ≤ m, T₁.coeff p = T₂.coeff p) :
    ∀ (k : ℕ) {p : Fin n →₀ ℕ}, p ≤ m → (T₁ ^ k).coeff p = (T₂ ^ k).coeff p := by
  intro k
  induction k with
  | zero => intro p _; simp
  | succ k ih =>
    intro p hp
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr_of_le (fun q hq => ih (hq.trans hp)) (fun q hq => hT q (hq.trans hp))

private lemma coeff_pow_succ_zero_of_coeff_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {T : MvPolynomial (Fin n) R} (hT0 : T.coeff 0 = 0) (k' : ℕ) :
    (T ^ (k' + 1)).coeff 0 = 0 := by
  induction k' with
  | zero => simpa using hT0
  | succ k' ih =>
    rw [pow_succ T (k' + 1), MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx_eq : x.1 + x.2 = 0 := Finset.mem_antidiagonal.mp hx
    have hx1 : x.1 = 0 := by
      ext i
      have h1 := congrFun (congrArg DFunLike.coe hx_eq) i
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      omega
    rw [hx1, ih, zero_mul]

private lemma coeff_pow_congr_of_lt_of_coeff_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {T₁ T₂ : MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ}
    (hT0 : T₁.coeff 0 = 0) (hT0' : T₂.coeff 0 = 0)
    (hT : ∀ p < m, T₁.coeff p = T₂.coeff p) :
    ∀ {k : ℕ}, 2 ≤ k → ∀ {p : Fin n →₀ ℕ}, p ≤ m → (T₁ ^ k).coeff p = (T₂ ^ k).coeff p := by
  intro k hk p hp
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hpow1 : ∀ {q : Fin n →₀ ℕ}, q < m → (T₁ ^ (k' + 1)).coeff q = (T₂ ^ (k' + 1)).coeff q := by
    intro q hq
    exact coeff_pow_congr_of_le (fun r hr => hT r (lt_of_le_of_lt hr hq)) (k' + 1) le_rfl
  have h01 : (T₁ ^ (k' + 1)).coeff 0 = 0 := coeff_pow_succ_zero_of_coeff_zero hT0 k'
  have h02 : (T₂ ^ (k' + 1)).coeff 0 = 0 := coeff_pow_succ_zero_of_coeff_zero hT0' k'
  rw [show k' + 2 = (k' + 1) + 1 by omega, pow_succ T₁ (k' + 1), pow_succ T₂ (k' + 1)]
  classical
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_eq : x.1 + x.2 = p := Finset.mem_antidiagonal.mp hx
  by_cases hx1 : x.1 = 0
  · rw [hx1, h01, h02, zero_mul, zero_mul]
  · by_cases hx2 : x.2 = 0
    · rw [hx2, hT0, hT0', mul_zero, mul_zero]
    · have hlt1 : x.1 < m := by
        refine lt_of_lt_of_le (lt_of_le_of_ne (hx_eq ▸ le_self_add) ?_) hp
        intro heq
        apply hx2
        ext i
        have h1 := congrFun (congrArg DFunLike.coe hx_eq) i
        have h2 := congrFun (congrArg DFunLike.coe heq) i
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 h2 ⊢
        omega
      have hlt2 : x.2 < m := by
        refine lt_of_lt_of_le (lt_of_le_of_ne (hx_eq ▸ le_add_self) ?_) hp
        intro heq
        apply hx1
        ext i
        have h1 := congrFun (congrArg DFunLike.coe hx_eq) i
        have h2 := congrFun (congrArg DFunLike.coe heq) i
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 h2 ⊢
        omega
      rw [hpow1 hlt1, hT x.2 hlt2]

private lemma ringCompositionCoefficient_congr_lt {R : Type*} [CommRing R] {n : ℕ}
    (F : (Fin (n + 1) → ℕ) → R) (t t' : (Fin n → ℕ) → R) (μ : Fin n → ℕ)
    (hpure : ∀ α, (∀ i : Fin n, α (Fin.castAdd 1 i) = 0) → F α = 0)
    (h0 : t 0 = 0) (h0' : t' 0 = 0)
    (hlow : ∀ ν, ν < μ → t ν = t' ν) :
    ringCompositionCoefficient F t μ = ringCompositionCoefficient F t' μ := by
  classical
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  let T := ringFastPolynomial N t
  let T' := ringFastPolynomial N t'
  have hT0 : T.coeff 0 = 0 := by
    rw [ringFastPolynomial_coeff]
    have h0le : (∑ _i : Fin n, (0 : Fin n →₀ ℕ) _i) ≤ N := by simp
    simp only [h0le, ↓reduceIte]
    exact h0
  have hT0' : T'.coeff 0 = 0 := by
    rw [ringFastPolynomial_coeff]
    have h0le : (∑ _i : Fin n, (0 : Fin n →₀ ℕ) _i) ≤ N := by simp
    simp only [h0le, ↓reduceIte]
    exact h0'
  have hT_lt : ∀ p < m, T.coeff p = T'.coeff p := by
    intro p hp
    rw [ringFastPolynomial_coeff, ringFastPolynomial_coeff]
    split_ifs with hN
    · apply hlow
      refine lt_of_le_of_ne (fun i => (Finsupp.le_def.mp hp.le) i) ?_
      intro heq
      apply hp.ne
      ext i
      exact congrFun heq i
    · rfl
  let S_fin : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  let g₁ : Fin (n + 1) → MvPolynomial (Fin n) R :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T
  let g₂ : Fin (n + 1) → MvPolynomial (Fin n) R :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T'
  change ((MvPolynomial.eval₂Hom MvPolynomial.C g₁)
      (∑ v ∈ S_fin, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (F (fun i => (v i).val)))).coeff m =
    ((MvPolynomial.eval₂Hom MvPolynomial.C g₂)
      (∑ v ∈ S_fin, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (F (fun i => (v i).val)))).coeff m
  rw [map_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  let α : Fin (n + 1) → ℕ := fun i => (v i).val
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => α (Fin.castSucc i))
  let k : ℕ := α (Fin.last n)
  rw [eval₂Hom_fastLast_monomial_ring T (Finsupp.equivFunOnFinite.symm α) (F α),
    eval₂Hom_fastLast_monomial_ring T' (Finsupp.equivFunOnFinite.symm α) (F α)]
  change (MvPolynomial.monomial f (F α) * T ^ k).coeff m =
    (MvPolynomial.monomial f (F α) * T' ^ k).coeff m
  rw [MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  split_ifs with hfm
  · rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
    · have hk : k = 0 := by omega
      rw [hk, pow_zero, pow_zero]
    · rw [hk1, pow_one, pow_one]
      by_cases hf0 : f = 0
      · have hαpure : ∀ i : Fin n, α (Fin.castAdd 1 i) = 0 := by
          intro i
          have hi := congrFun (congrArg DFunLike.coe hf0) i
          change α (Fin.castSucc i) = 0
          simpa [f, Finsupp.equivFunOnFinite] using hi
        rw [hpure α hαpure, zero_mul, zero_mul]
      · have hlt : m - f < m := by
          refine lt_of_le_of_ne tsub_le_self ?_
          intro heq
          apply hf0
          ext i
          have h1 : f i ≤ m i := hfm i
          have h2 : (m - f) i = m i := congrFun (congrArg DFunLike.coe heq) i
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at h2 ⊢
          omega
        rw [hT_lt (m - f) hlt]
    · rw [coeff_pow_congr_of_lt_of_coeff_zero hT0 hT0' hT_lt hk2 tsub_le_self]
  · rfl

private lemma ringConvolutionCoefficient_congr_lt {R : Type*} [CommRing R] {n : ℕ}
    (a a' b b' : (Fin n → ℕ) → R) (μ : Fin n → ℕ)
    (ha0 : a 0 = 0) (ha0' : a' 0 = 0) (hb0 : b 0 = 0) (hb0' : b' 0 = 0)
    (hlowa : ∀ ν, ν < μ → a ν = a' ν)
    (hlowb : ∀ ν, ν < μ → b ν = b' ν) :
    ringConvolutionCoefficient a b μ = ringConvolutionCoefficient a' b' μ := by
  classical
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  dsimp [ringConvolutionCoefficient]
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_eq : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hsum : ∑ i, (x.1 i + x.2 i) = N := by
    calc ∑ i, (x.1 i + x.2 i) = ∑ i, m i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 := congrFun (congrArg DFunLike.coe hx_eq) i
          simpa only [Finsupp.coe_add, Pi.add_apply] using h1
      _ = N := by simp [m, N, additiveFastDegree]
  have hdeg1 : ∑ i, x.1 i ≤ additiveFastDegree μ := by
    have hle : ∑ i, x.1 i ≤ ∑ i, (x.1 i + x.2 i) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_right _ _
    omega
  have hdeg2 : ∑ i, x.2 i ≤ additiveFastDegree μ := by
    have hle : ∑ i, x.2 i ≤ ∑ i, (x.1 i + x.2 i) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left _ _
    omega
  rw [ringFastPolynomial_coeff, ringFastPolynomial_coeff,
    ringFastPolynomial_coeff, ringFastPolynomial_coeff]
  simp only [hdeg1, hdeg2, ↓reduceIte]
  have hx_coord : ∀ i, x.1 i + x.2 i = μ i := by
    intro i
    have h1 := congrFun (congrArg Finsupp.equivFunOnFinite hx_eq) i
    simpa [m] using h1
  by_cases hx1 : (fun i => x.1 i) = (0 : Fin n → ℕ)
  · rw [hx1, ha0, ha0', zero_mul, zero_mul]
  · by_cases hx2 : (fun i => x.2 i) = (0 : Fin n → ℕ)
    · rw [hx2, hb0, hb0', mul_zero, mul_zero]
    · have hlt1 : (fun i => x.1 i) < μ := by
        refine lt_of_le_of_ne (fun i => ?_) ?_
        · dsimp only
          have h1 := hx_coord i
          omega
        · intro heq
          apply hx2
          funext i
          have h1 := hx_coord i
          have h2 : x.1 i = μ i := congrFun heq i
          simp only [Pi.zero_apply]
          omega
      have hlt2 : (fun i => x.2 i) < μ := by
        refine lt_of_le_of_ne (fun i => ?_) ?_
        · dsimp only
          have h1 := hx_coord i
          omega
        · intro heq
          apply hx1
          funext i
          have h1 := hx_coord i
          have h2 : x.2 i = μ i := congrFun heq i
          simp only [Pi.zero_apply]
          omega
      rw [hlowa _ hlt1, hlowb _ hlt2]

/-! ## Section 2: Field Taylor pure-increment vanishing, analyticity, and Cauchy bound -/

/-- The Cauchy constant of the field's Taylor coefficients on half its fast and state boxes. -/
private def residualCauchyConstant (S : AdditiveBSpec) : ℝ :=
  2 * Real.exp 1 * ((S.left.count + S.right.count + 1 : ℕ) : ℝ)

open Classical in
/-- The Taylor majorant of the field at zero fast variables: zero on pure state increments,
and the Cauchy bound on half the fast and state boxes otherwise. -/
private def residualFieldMajorant (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) : ℝ :=
  if ∀ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i) = 0 then 0 else
    S.field.bound * (residualCauchyConstant S / S.profileRadius) ^ (∑ i, α (Fin.castAdd 1 i)) *
      (residualCauchyConstant S / S.stateRadius) ^ α (Fin.last (S.left.count + S.right.count))

private lemma residualCauchyConstant_pos (S : AdditiveBSpec) :
    0 < residualCauchyConstant S := by
  dsimp [residualCauchyConstant]
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hnat : (0 : ℝ) < ((S.left.count + S.right.count + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  positivity

private lemma residualFieldMajorant_nonneg (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    0 ≤ residualFieldMajorant S α := by
  dsimp [residualFieldMajorant]
  split_ifs
  · exact le_rfl
  · have hb : 0 ≤ S.field.bound := S.field.bound_positive.le
    have hc : 0 ≤ residualCauchyConstant S := (residualCauchyConstant_pos S).le
    have hp : 0 ≤ S.profileRadius := S.profileRadius_positive.le
    have hs : 0 ≤ S.stateRadius := S.stateRadius_positive.le
    positivity

private lemma fderiv_last_zero_of_fast_slice {n : ℕ}
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (f : (Fin (n + 1) → ℂ) → ℂ) {Y : Fin (n + 1) → ℂ}
    (hY : Y ∈ U) (hfast : ∀ i : Fin n, Y (Fin.castAdd 1 i) = 0)
    (hf : ∀ Z, Z ∈ U → (∀ i : Fin n, Z (Fin.castAdd 1 i) = 0) → f Z = 0) :
    fderiv ℂ f Y (Pi.single (Fin.last n) 1) = 0 := by
  by_cases hd : DifferentiableAt ℂ f Y
  · let v : Fin (n + 1) → ℂ := Pi.single (Fin.last n) 1
    let line : ℂ → Fin (n + 1) → ℂ := fun s => Y + s • v
    let L : ℂ →L[ℂ] (Fin (n + 1) → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
    have hlineContinuous : Continuous line := by
      have hlineEq : line = fun s => Y + L s := by
        funext s
        simp [line, L, v, ContinuousLinearMap.toSpanSingleton_apply]
      rw [hlineEq]
      exact continuous_const.add L.continuous
    let V : Set ℂ := {s | line s ∈ U}
    have hV : IsOpen V := hU.preimage hlineContinuous
    have hV0 : (0 : ℂ) ∈ V := by
      change line 0 ∈ U
      simpa [line] using hY
    have hlineFast : ∀ s i, line s (Fin.castAdd 1 i) = 0 := by
      intro s i
      have hne : Fin.castAdd 1 i ≠ Fin.last n := Fin.castSucc_ne_last i
      simp [line, v, hfast i, hne]
    have hEq : EqOn (fun s => f (line s)) (fun _ : ℂ => (0 : ℂ)) V := by
      intro s hs
      exact hf (line s) hs (hlineFast s)
    have hderivZero : deriv (fun s => f (line s)) 0 = 0 := by
      rw [← derivWithin_of_isOpen hV hV0]
      rw [derivWithin_congr hEq (hEq hV0)]
      simp
    have hlineHas : HasFDerivAt line L 0 := by
      simpa [line, L, ContinuousLinearMap.toSpanSingleton_apply] using
        (L.hasFDerivAt).const_add Y
    have hd' : HasFDerivAt f (fderiv ℂ f Y) (line 0) := by
      simpa [line] using hd.hasFDerivAt
    have hcomp : HasFDerivAt (fun s => f (line s))
        ((fderiv ℂ f Y).comp L) 0 := by
      simpa [Function.comp_def] using
        (HasFDerivAt.comp (g := f) (f := line) (x := (0 : ℂ)) hd' hlineHas)
    have hformula : deriv (fun s => f (line s)) 0 =
        fderiv ℂ f Y (Pi.single (Fin.last n) 1) := by
      rw [deriv, hcomp.fderiv]
      simp [L, v]
    rw [hformula] at hderivZero
    exact hderivZero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

private lemma complexProfileJet_last_zero_of_fast_slice {n : ℕ}
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (w : List (Fin (n + 1))) (hw : ∀ i ∈ w, i = Fin.last n)
    (f : (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ Y, Y ∈ U → (∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) → f Y = 0)
    {Y : Fin (n + 1) → ℂ} (hY : Y ∈ U)
    (hfast : ∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) :
    complexProfileJet w f Y = 0 := by
  induction w generalizing Y hY hfast with
  | nil =>
      simpa [complexProfileJet] using hf Y hY hfast
  | cons i rest ih =>
      have hi : i = Fin.last n := hw i (by simp)
      subst i
      simp only [complexProfileJet]
      apply fderiv_last_zero_of_fast_slice U hU (complexProfileJet rest f) hY hfast
      intro Z hZ hZfast
      exact ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) hZ hZfast

private lemma residualFormalTaylor_pure_of_room (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (hx : x ∈ formalRoom S S.profileRadius S.stateRadius S.parameterRadius)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ)
    (hα : ∀ i, α (Fin.castAdd 1 i) = 0) :
    residualFormalTaylor S x α = 0 := by
  rcases hx with ⟨hprof, hstate, hparam⟩
  let n := S.left.count + S.right.count
  let X : ComplexSpace S.slow.count := fun i => formalProfiles S x (Fin.castAdd 1 i)
  have hXnorm : ‖X‖ < S.profileRadius := by
    refine lt_of_le_of_lt ?_ hprof
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    exact norm_le_pi_norm (formalProfiles S x) (Fin.castAdd 1 i)
  let U : Set (Fin (n + 1) → ℂ) :=
    {Y | ‖formalState S x + Y (Fin.last n) - (S.stateCenter : ℂ)‖ < S.stateRadius}
  have hU : IsOpen U :=
    isOpen_Iio.preimage
      (((continuous_const.add (continuous_apply (Fin.last n))).sub continuous_const).norm)
  have h0 : (0 : Fin (n + 1) → ℂ) ∈ U := by
    simpa [U, Pi.zero_apply, add_zero] using hstate
  let g : (Fin (n + 1) → ℂ) → ℂ := fun Y =>
    residualFormalFieldValue S x (fun i => Y (Fin.castAdd 1 i))
      (formalState S x + Y (Fin.last n))
  have hg : ∀ Y, Y ∈ U → (∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) → g Y = 0 := by
    intro Y hY hfast
    have hLeft : (fun i : Fin S.left.count =>
        Y (Fin.castAdd 1 (Fin.castAdd S.right.count i))) = 0 :=
      funext fun i => hfast (Fin.castAdd S.right.count i)
    have hRight : (fun i : Fin S.right.count =>
        Y (Fin.castAdd 1 (Fin.natAdd S.left.count i))) = 0 :=
      funext fun i => hfast (Fin.natAdd S.left.count i)
    unfold g residualFormalFieldValue
    rw [hLeft, hRight]
    exact S.zero_fast X (formalState S x + Y (Fin.last n)) (formalParams S x)
      hXnorm hY hparam
  have hα' : ∀ i : Fin (n + 1), i ≠ Fin.last n → α i = 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hi
    rw [← hj]
    exact hα j
  let word : List (Fin (n + 1)) :=
    (List.finRange (n + 1)).flatMap (fun i => List.replicate (α i) i)
  have hword : ∀ i, i ∈ word → i = Fin.last n := by
    intro i hi
    rcases List.mem_flatMap.mp hi with ⟨j, _, hij⟩
    have hij' : i = j := List.eq_of_mem_replicate hij
    have hpos : α j ≠ 0 := (List.mem_replicate.mp hij).1
    have hj' : j = Fin.last n := by
      by_contra hne
      exact hpos (hα' j hne)
    exact hij'.trans hj'
  have hjet : complexProfileJet word g 0 = 0 :=
    complexProfileJet_last_zero_of_fast_slice U hU word hword g hg h0 (by intro i; simp)
  have happ (Y : Fin (n + 1) → ℂ) : Fin.append Y (0 : Fin 0 → ℂ) = Y := by
    rw [show (0 : Fin 0 → ℂ) = Fin.elim0 from Subsingleton.elim _ _, Fin.append_elim0]
    simp
  have hfun : (fun Y : Fin (n + 1) → ℂ =>
      residualFormalFieldValue S x
        (fun i => (Fin.append Y (0 : Fin 0 → ℂ)) (Fin.castAdd 1 i))
        (formalState S x + (Fin.append Y (0 : Fin 0 → ℂ)) (Fin.last n))) = g := by
    funext Y
    rw [happ Y]
  unfold residualFormalTaylor profileTaylorCoefficient
  rw [hfun, hjet, zero_div]

private lemma residualFormalCoeffs_eq_next_of_room (S : AdditiveBSpec)
    (kind : Bool) (μ : AdditiveFastIndex S) (j : ℕ) (x : AdditiveBSlowArguments S)
    (hx : x ∈ formalRoom S S.profileRadius S.stateRadius S.parameterRadius) :
    residualFormalCoeffs S kind μ j x =
      residualFormalNext S (residualFormalCoeffs S) kind μ j x := by
  let c₀ := residualFormalInner S j (residualFormalOuter S j) (additiveFastDegree μ)
  rw [residualFormalCoeffs_eq_next_inner]
  have hpure : ∀ α, (∀ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i) = 0) →
      Polynomial.C (residualFormalTaylor S x α) = (0 : Polynomial ℂ) := by
    intro α hα
    rw [residualFormalTaylor_pure_of_room S x hx α hα, Polynomial.C_0]
  have hc0_zero : ∀ k i y, c₀ k 0 i y = 0 := by
    intro k i y
    dsimp [c₀]
    rw [residualFormalInner_outer_eq]
    split_ifs
    · exact residualFormalCoeffs_zero S k i y
    · rfl
  have hc_zero : ∀ k i y, residualFormalCoeffs S k 0 i y = 0 :=
    fun k i y => residualFormalCoeffs_zero S k i y
  have hc0_agree : ∀ k ν, ν < μ → ∀ i ≤ j, ∀ y, c₀ k ν i y = residualFormalCoeffs S k ν i y := by
    intro k ν hν i hi y
    dsimp [c₀]
    rw [residualFormalInner_outer_eq]
    have hdeg : additiveFastDegree ν < additiveFastDegree μ := by
      dsimp [additiveFastDegree]
      exact Finset.sum_lt_sum (fun m _ => hν.le m)
        (Function.ne_iff.mp hν.ne |> fun ⟨m, hm⟩ => ⟨m, Finset.mem_univ m, lt_of_le_of_ne (hν.le m) hm⟩)
    have hcond : i < j ∨ (i = j ∧ additiveFastDegree ν < additiveFastDegree μ) := by
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, hdeg⟩
    simp only [hcond, ↓reduceIte]
  have hcomp : residualFormalComposition S c₀ μ j x =
      residualFormalComposition S (residualFormalCoeffs S) μ j x := by
    dsimp [residualFormalComposition]
    apply congrArg (fun P : Polynomial ℂ => P.coeff j)
    refine ringCompositionCoefficient_congr_lt _ _ _ μ hpure ?_ ?_ ?_
    · simp [formalSlowPolynomial, hc0_zero]
    · simp [formalSlowPolynomial, hc_zero]
    · intro ν hν
      dsimp only [formalSlowPolynomial]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hc0_agree true ν hν i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x]
  have hdrift : residualFormalDrift S c₀ μ j x =
      residualFormalDrift S (residualFormalCoeffs S) μ j x := by
    dsimp [residualFormalDrift]
    apply congrArg (fun P : Polynomial ℂ => P.coeff j)
    refine ringConvolutionCoefficient_congr_lt _ _ _ _ μ ?_ ?_ ?_ ?_ ?_ ?_
    · have hd0 : ∀ i, formalStateDeriv S (c₀ true 0 i) x = 0 := by
        intro i
        have hfun : (fun u => c₀ true 0 i (additiveBSlowState S x u)) = fun _ => 0 :=
          funext fun u => hc0_zero true i _
        simp [formalStateDeriv, hfun]
      simp [formalSlowPolynomial, hd0]
    · have hd0 : ∀ i, formalStateDeriv S (residualFormalCoeffs S true 0 i) x = 0 := by
        intro i
        have hfun : (fun u => residualFormalCoeffs S true 0 i (additiveBSlowState S x u)) =
            fun _ => 0 := funext fun u => hc_zero true i _
        simp [formalStateDeriv, hfun]
      simp [formalSlowPolynomial, hd0]
    · simp [formalSlowPolynomial, hc0_zero]
    · simp [formalSlowPolynomial, hc_zero]
    · intro ν hν
      dsimp only [formalSlowPolynomial]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hfun : c₀ true ν i = residualFormalCoeffs S true ν i :=
        funext fun y => hc0_agree true ν hν i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) y
      rw [hfun]
    · intro ν hν
      dsimp only [formalSlowPolynomial]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hc0_agree false ν hν i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x]
  have heuler : (if j = 0 then (0 : ℂ) else formalEuler S (c₀ true μ (j - 1)) x -
      (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) * c₀ true μ (j - 1) x) =
      (if j = 0 then 0 else formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
      (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
        residualFormalCoeffs S true μ (j - 1) x) := by
    split_ifs with hj
    · rfl
    · have hfun : c₀ true μ (j - 1) = residualFormalCoeffs S true μ (j - 1) := by
        funext y
        dsimp [c₀]
        have hcond : j - 1 < j ∨ (j - 1 = j ∧ additiveFastDegree μ < additiveFastDegree μ) :=
          Or.inl (by omega)
        rw [residualFormalInner_outer_eq]
        simp only [hcond, ↓reduceIte]
      rw [hfun]
  dsimp [residualFormalNext]
  rw [hcomp, hdrift, heuler]

/-! ### Joint analyticity of `residualFormalTaylor` and Cauchy bound -/

private def jetSliceJointJet {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {n : ℕ} (word : List (Fin n)) (F : ComplexSpace n × W → ℂ) :
    ComplexSpace n × W → ℂ :=
  match word with
  | [] => F
  | i :: rest => fun z => fderiv ℂ (jetSliceJointJet rest F) z (Pi.single i 1, 0)

private theorem jetSliceJointJet_analytic {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] {n : ℕ}
    {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ word : List (Fin n), AnalyticOnNhd ℂ (jetSliceJointJet word F) O := by
  intro word
  induction word with
  | nil => exact hF
  | cons i rest ih =>
      exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ), (0 : W))).comp_analyticOnNhd
        (ih.fderiv_of_isOpen hO)

private theorem jetSlice_eq_joint {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] {n : ℕ}
    {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ (word : List (Fin n)) (X : ComplexSpace n) (w : W), (X, w) ∈ O →
      complexProfileJet word (fun Y => F (Y, w)) X = jetSliceJointJet word F (X, w) := by
  intro word
  induction word with
  | nil => intro X w _; rfl
  | cons i rest ih =>
      intro X w hXw
      let V : Set (ComplexSpace n) := {Y | (Y, w) ∈ O}
      have hV : IsOpen V := hO.preimage (continuous_id.prodMk continuous_const)
      have hXV : X ∈ V := hXw
      have hfun : EqOn
          (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y)
          (fun Y => jetSliceJointJet rest F (Y, w)) V :=
        fun Y hY => ih Y w hY
      have hderivEq :
          fderiv ℂ (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) X =
            fderiv ℂ (fun Y => jetSliceJointJet rest F (Y, w)) X := by
        calc
          _ = fderivWithin ℂ
              (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) V X :=
            (fderivWithin_of_isOpen hV hXV).symm
          _ = fderivWithin ℂ (fun Y => jetSliceJointJet rest F (Y, w)) V X :=
            fderivWithin_congr hfun (ih X w hXw)
          _ = _ := fderivWithin_of_isOpen hV hXV
      have hJoint : AnalyticOnNhd ℂ (jetSliceJointJet rest F) O :=
        jetSliceJointJet_analytic hO hF rest
      have hJointDiff : DifferentiableAt ℂ (jetSliceJointJet rest F) (X, w) :=
        (hJoint (X, w) hXw).differentiableAt
      have hmapDiff : DifferentiableAt ℂ (fun Y : ComplexSpace n => (Y, w)) X :=
        (hasFDerivAt_prodMk_left X w).differentiableAt
      have hmapFDeriv : fderiv ℂ (fun Y : ComplexSpace n => (Y, w)) X =
          ContinuousLinearMap.inl ℂ (ComplexSpace n) W :=
        (hasFDerivAt_prodMk_left X w).fderiv
      calc
        complexProfileJet (i :: rest) (fun Y => F (Y, w)) X =
            fderiv ℂ (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) X
              (Pi.single i 1) := rfl
        _ = fderiv ℂ (fun Y => jetSliceJointJet rest F (Y, w)) X
              (Pi.single i 1) := congrArg (fun D => D (Pi.single i 1)) hderivEq
        _ = fderiv ℂ (jetSliceJointJet rest F) (X, w) (Pi.single i 1, 0) := by
          change fderiv ℂ (jetSliceJointJet rest F ∘
            (fun Y : ComplexSpace n => (Y, w))) X (Pi.single i 1) = _
          rw [fderiv_comp X hJointDiff hmapDiff, hmapFDeriv]
          simp [ContinuousLinearMap.comp_apply]

private theorem analyticOnNhd_jet_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {n : ℕ} {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) (word : List (Fin n)) (X₀ : ComplexSpace n) :
    AnalyticOnNhd ℂ (fun w => complexProfileJet word (fun X => F (X, w)) X₀)
      {w | (X₀, w) ∈ O} := by
  let A : Set W := {w | (X₀, w) ∈ O}
  have hA : IsOpen A := hO.preimage (continuous_const.prodMk continuous_id)
  have hJoint : AnalyticOnNhd ℂ (jetSliceJointJet word F) O :=
    jetSliceJointJet_analytic hO hF word
  have hpair : AnalyticOnNhd ℂ (fun w : W => (X₀, w)) A :=
    fun _ _ => analyticAt_const.prod analyticAt_id
  have hcomp : AnalyticOnNhd ℂ (fun w : W => jetSliceJointJet word F (X₀, w)) A :=
    hJoint.comp hpair (fun _ hw => hw)
  have hEq : A.EqOn (fun w => jetSliceJointJet word F (X₀, w))
      (fun w => complexProfileJet word (fun X => F (X, w)) X₀) :=
    fun w hw => (jetSlice_eq_joint hO hF word X₀ w hw).symm
  exact AnalyticOnNhd.congr hA hcomp hEq

private theorem analyticAt_fin_append_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {m k : ℕ} {f : E → ComplexSpace m} {g : E → ComplexSpace k}
    {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  rw [analyticAt_pi_iff] at hf hg ⊢
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hf j
  · simpa only [Fin.append_right] using hg j

private def formalFieldJoint (S : AdditiveBSpec)
    (p : ComplexSpace (S.left.count + S.right.count + 1) × AdditiveBSlowArguments S) : ℂ :=
  residualFormalFieldValue S p.2
    (fun i => p.1 (Fin.castAdd 1 i))
    (formalState S p.2 + p.1 (Fin.last (S.left.count + S.right.count)))

private def formalFieldJointArgs (S : AdditiveBSpec)
    (p : ComplexSpace (S.left.count + S.right.count + 1) × AdditiveBSlowArguments S) :
    ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (fun i => formalProfiles S p.2 (Fin.castAdd 1 i))
    (fun i => p.1 (Fin.castAdd 1 (Fin.castAdd S.right.count i))))
    (fun i => p.1 (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
    (fun _ : Fin 1 => formalState S p.2 + p.1 (Fin.last (S.left.count + S.right.count))))
    (fun i => formalParams S p.2 i)

private lemma formalFieldJointArgs_analyticAt (S : AdditiveBSpec)
    (p : ComplexSpace (S.left.count + S.right.count + 1) × AdditiveBSlowArguments S) :
    AnalyticAt ℂ (formalFieldJointArgs S) p := by
  let K := S.left.count + S.right.count
  let E := ComplexSpace (K + 1) × AdditiveBSlowArguments S
  refine analyticAt_fin_append_gen (analyticAt_fin_append_gen (analyticAt_fin_append_gen
    (analyticAt_fin_append_gen ?_ ?_) ?_) ?_) ?_
  · rw [analyticAt_pi_iff]
    intro i
    exact ((ContinuousLinearMap.proj _).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt p
  · rw [analyticAt_pi_iff]
    intro i
    exact ((ContinuousLinearMap.proj _).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  · rw [analyticAt_pi_iff]
    intro i
    exact ((ContinuousLinearMap.proj _).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  · rw [analyticAt_pi_iff]
    intro _
    exact (((ContinuousLinearMap.proj _).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt p).add
      (((ContinuousLinearMap.proj _).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p)
  · rw [analyticAt_pi_iff]
    intro i
    exact ((ContinuousLinearMap.proj _).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt p

private lemma analyticOnNhd_residualFormalTaylor_of_room (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    AnalyticOnNhd ℂ (fun x => residualFormalTaylor S x α)
      (formalRoom S S.profileRadius S.stateRadius S.parameterRadius) := by
  let K := S.left.count + S.right.count
  let word := (List.finRange (K + 1)).flatMap fun i => List.replicate (α i) i
  let denom := ∏ i : Fin (K + 1), ((α i).factorial : ℂ)
  let F := formalFieldJoint S
  let O : Set (ComplexSpace (K + 1) × AdditiveBSlowArguments S) := {p | AnalyticAt ℂ F p}
  have hO : IsOpen O := isOpen_analyticAt ℂ F
  have hF : AnalyticOnNhd ℂ F O := fun _ hp => hp
  have hjet := analyticOnNhd_jet_slice hO hF word (0 : ComplexSpace (K + 1))
  intro x ⟨hprof, hstate, hparam⟩
  have hJointAt : ((0 : ComplexSpace (K + 1)), x) ∈ O := by
    have hmem : formalFieldJointArgs S (0, x) ∈ S.field.domain := by
      refine S.larger_room
        (fun i => formalProfiles S x (Fin.castAdd 1 i)) 0 0
        (formalState S x + (0 : ComplexSpace (K + 1)) (Fin.last K))
        (formalParams S x) ?_ ?_ ?_ ?_ hparam
      · refine lt_of_le_of_lt ?_ hprof
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
        exact norm_le_pi_norm (formalProfiles S x) (Fin.castAdd 1 i)
      · simpa using S.profileRadius_positive
      · simpa using S.profileRadius_positive
      · simpa using hstate
    exact (S.field.analytic _ hmem).comp (formalFieldJointArgs_analyticAt S (0, x))
  have hjet_div : AnalyticAt ℂ (fun w => complexProfileJet word (fun X => F (X, w)) 0 / denom) x :=
    (hjet x hJointAt).div_const
  have happ (Y : Fin (K + 1) → ℂ) : Fin.append Y (0 : Fin 0 → ℂ) = Y := by
    rw [show (0 : Fin 0 → ℂ) = Fin.elim0 from Subsingleton.elim _ _, Fin.append_elim0]
    simp
  have heq : (fun w => residualFormalTaylor S w α) =
      (fun w => complexProfileJet word (fun X => F (X, w)) 0 / denom) := by
    funext w
    dsimp [residualFormalTaylor, profileTaylorCoefficient, F, formalFieldJoint, word, denom]
    have hslice : (fun y : ComplexSpace (K + 1) =>
        residualFormalFieldValue S w
          (fun i => (Fin.append y (0 : Fin 0 → ℂ)) (Fin.castAdd 1 i))
          (formalState S w + (Fin.append y (0 : Fin 0 → ℂ)) (Fin.last K))) =
        (fun y : ComplexSpace (K + 1) =>
          residualFormalFieldValue S w (fun i => y (Fin.castAdd 1 i))
            (formalState S w + y (Fin.last K))) := by
      funext y
      rw [happ y]
    rw [hslice]
  rw [heq]
  exact hjet_div

/-! ### Cauchy estimate for `complexProfileJet` and `norm_residualFormalTaylor_le` -/

private theorem analyticOnNhd_complexProfileJet {m : ℕ} {U : Set (ComplexSpace m)}
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ word : List (Fin m), AnalyticOnNhd ℂ (complexProfileJet word f) U
  | [] => hf
  | i :: tail =>
      show AnalyticOnNhd ℂ (complexProfileJet (i :: tail) f) U from
        (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : ComplexSpace m)).comp_analyticOnNhd
          (analyticOnNhd_complexProfileJet hf tail).fderiv

private theorem deriv_affine_comp_jet {m : ℕ} {G : ComplexSpace m → ℂ} {y : ComplexSpace m}
    {v : ComplexSpace m} (hG : DifferentiableAt ℂ G y) :
    deriv (fun ζ : ℂ => G (y + ζ • v)) 0 = fderiv ℂ G y v := by
  let L : ℂ → ComplexSpace m := fun ζ => y + ζ • v
  have hL : HasDerivAt L v 0 := by
    have h1 : HasFDerivAt (fun ζ : ℂ => ζ • v)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v) 0 :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).hasFDerivAt
    simpa [L, add_comm] using (h1.const_add y).hasDerivAt
  have hG' : HasFDerivAt G (fderiv ℂ G y) (L 0) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hG' hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => G (y + ζ • v)) 0 = deriv (G ∘ L) 0 := rfl
    _ = fderiv ℂ G y v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem re_le_of_sphere_le {U : Set ℂ} {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {R M : ℝ} (hR : 0 < R) (hU : Metric.closedBall (0 : ℂ) R ⊆ U)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, (F z).re ≤ M) :
    ∀ w ∈ Metric.closedBall (0 : ℂ) R, (F w).re ≤ M := by
  intro w hw
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε : ℝ := δ / (2 * R ^ 2 + 1)
  have hdenom_pos : 0 < 2 * R ^ 2 + 1 := by positivity
  have hε_pos : 0 < ε := div_pos hδ hdenom_pos
  let q : ℂ → ℝ := fun z => z.re ^ 2 + z.im ^ 2
  let v : ℂ → ℝ := fun z => (F z).re + ε * q z
  have hq_cont : Continuous q :=
    (Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)
  have hv_cont : ContinuousOn v (Metric.closedBall (0 : ℂ) R) :=
    (Complex.continuous_re.comp_continuousOn (hF.continuousOn.mono hU)).add
      (continuous_const.mul hq_cont).continuousOn
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr hR.le) hv_cont
  have hz₀_le : ∀ z ∈ Metric.closedBall (0 : ℂ) R, v z ≤ v z₀ :=
    isMaxOn_iff.mp hz₀_max
  have hz₀_sphere : z₀ ∈ Metric.sphere (0 : ℂ) R := by
    by_contra hz₀_not
    have hz₀_lt : ‖z₀‖ < R := by
      have h1 : dist z₀ 0 ≤ R := Metric.mem_closedBall.mp hz₀_mem
      have h2 : dist z₀ 0 ≠ R := Metric.mem_sphere.not.mp hz₀_not
      simpa [dist_zero_right] using lt_of_le_of_ne h1 h2
    let c : ℕ → ℂ := fun n => iteratedDeriv n F z₀ / n.factorial
    let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
    have hp : HasFPowerSeriesAt F p z₀ := (hF z₀ (hU hz₀_mem)).hasFPowerSeriesAt
    obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp (hp.isBigO_sub_partialSum_pow 3)
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hC₀
    let C : ℝ := max C₀ 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
    have hC₀_le : C₀ ≤ C := le_max_left C₀ 1
    have hrem : ∀ y : ℂ, ‖y‖ < r₀ →
        ‖F (z₀ + y) - p.partialSum 3 y‖ ≤ C * ‖y‖ ^ 3 := by
      intro y hy
      have h1 := hr₀ (by simpa [dist_zero_right] using hy)
      have h2 : ‖‖y‖ ^ 3‖ = ‖y‖ ^ 3 :=
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) 3)
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hC₀_le (pow_nonneg (norm_nonneg y) 3))
    have hrem_re : ∀ y : ℂ, ‖y‖ < r₀ →
        (p.partialSum 3 y).re - C * ‖y‖ ^ 3 ≤ (F (z₀ + y)).re := by
      intro y hy
      have h1 : (p.partialSum 3 y - F (z₀ + y)).re ≤ ‖F (z₀ + y) - p.partialSum 3 y‖ := by
        calc (p.partialSum 3 y - F (z₀ + y)).re
            ≤ |(p.partialSum 3 y - F (z₀ + y)).re| := le_abs_self _
          _ ≤ ‖p.partialSum 3 y - F (z₀ + y)‖ := Complex.abs_re_le_norm _
          _ = ‖F (z₀ + y) - p.partialSum 3 y‖ := norm_sub_rev _ _
      have h2 := h1.trans (hrem y hy)
      simp only [Complex.sub_re] at h2
      linarith
    have hp_formula : ∀ y : ℂ, p.partialSum 3 y = c 0 + c 1 * y + c 2 * y ^ 2 := by
      intro y
      simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, p, FormalMultilinearSeries.ofScalars_apply_eq,
        smul_eq_mul, pow_zero, pow_one, mul_one]
    have hc0 : F z₀ = c 0 := by
      have h0 := hrem 0 (by simpa using hr₀_pos)
      simp only [add_zero, hp_formula, mul_zero, zero_pow (by omega : 2 ≠ 0),
        zero_pow (by omega : 3 ≠ 0), norm_zero] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    let t : ℝ := min (min (r₀ / 2) ((R - ‖z₀‖) / 2)) (ε / (2 * C))
    have ht_pos : 0 < t := by
      refine lt_min (lt_min (half_pos hr₀_pos) (half_pos (sub_pos.mpr hz₀_lt))) ?_
      exact div_pos hε_pos (by positivity)
    have ht_lt_r₀ : t < r₀ :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr₀_pos)
    have ht_le_R : t ≤ R - ‖z₀‖ :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (half_le_self (sub_nonneg.mpr hz₀_lt.le))
    have ht_le_ε : C * t ≤ ε / 2 := by
      have h1 : t ≤ ε / (2 * C) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hC_pos.le
      have h3 : C * (ε / (2 * C)) = ε / 2 := by
        field_simp [hC_pos.ne']
      linarith
    let y₁ : ℂ := (t : ℂ)
    let y₂ : ℂ := -(t : ℂ)
    let y₃ : ℂ := Complex.I * (t : ℂ)
    let y₄ : ℂ := -(Complex.I * (t : ℂ))
    have hy1_norm : ‖y₁‖ = t := by
      dsimp [y₁]
      rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hy2_norm : ‖y₂‖ = t := by
      dsimp [y₂]
      rw [norm_neg, hy1_norm]
    have hy3_norm : ‖y₃‖ = t := by
      dsimp [y₃]
      rw [norm_mul, Complex.norm_I, one_mul, hy1_norm]
    have hy4_norm : ‖y₄‖ = t := by
      dsimp [y₄]
      rw [norm_neg, hy3_norm]
    have hmem_ball : ∀ y : ℂ, ‖y‖ = t → z₀ + y ∈ Metric.closedBall (0 : ℂ) R := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖z₀ + y‖ ≤ ‖z₀‖ + ‖y‖ := norm_add_le _ _
        _ = ‖z₀‖ + t := by rw [hy]
        _ ≤ R := by linarith
    have hv1 := hz₀_le (z₀ + y₁) (hmem_ball y₁ hy1_norm)
    have hv2 := hz₀_le (z₀ + y₂) (hmem_ball y₂ hy2_norm)
    have hv3 := hz₀_le (z₀ + y₃) (hmem_ball y₃ hy3_norm)
    have hv4 := hz₀_le (z₀ + y₄) (hmem_ball y₄ hy4_norm)
    have hre1 := hrem_re y₁ (by rw [hy1_norm]; exact ht_lt_r₀)
    have hre2 := hrem_re y₂ (by rw [hy2_norm]; exact ht_lt_r₀)
    have hre3 := hrem_re y₃ (by rw [hy3_norm]; exact ht_lt_r₀)
    have hre4 := hrem_re y₄ (by rw [hy4_norm]; exact ht_lt_r₀)
    rw [hy1_norm] at hre1
    rw [hy2_norm] at hre2
    rw [hy3_norm] at hre3
    rw [hy4_norm] at hre4
    have hp_sum : p.partialSum 3 y₁ + p.partialSum 3 y₂ +
        p.partialSum 3 y₃ + p.partialSum 3 y₄ = 4 * F z₀ := by
      simp only [hp_formula, hc0, y₁, y₂, y₃, y₄]
      have hI2 : (Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
        rw [mul_pow, Complex.I_sq, neg_one_mul]
      have hI2' : (-(Complex.I * (t : ℂ))) ^ 2 = -((t : ℂ) ^ 2) := by
        rw [neg_sq, hI2]
      rw [neg_sq, hI2, hI2']
      ring
    have hp_sum_re : (p.partialSum 3 y₁).re + (p.partialSum 3 y₂).re +
        (p.partialSum 3 y₃).re + (p.partialSum 3 y₄).re = 4 * (F z₀).re := by
      have h := congrArg Complex.re hp_sum
      simpa [Complex.add_re, Complex.mul_re] using h
    have hq_sum : q (z₀ + y₁) + q (z₀ + y₂) + q (z₀ + y₃) + q (z₀ + y₄) =
        4 * q z₀ + 4 * t ^ 2 := by
      dsimp [q, y₁, y₂, y₃, y₄]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hεq_sum : ε * q (z₀ + y₁) + ε * q (z₀ + y₂) + ε * q (z₀ + y₃) + ε * q (z₀ + y₄) =
        4 * (ε * q z₀) + 4 * (ε * t ^ 2) := by
      calc ε * q (z₀ + y₁) + ε * q (z₀ + y₂) + ε * q (z₀ + y₃) + ε * q (z₀ + y₄)
          = ε * (q (z₀ + y₁) + q (z₀ + y₂) + q (z₀ + y₃) + q (z₀ + y₄)) := by ring
        _ = ε * (4 * q z₀ + 4 * t ^ 2) := by rw [hq_sum]
        _ = 4 * (ε * q z₀) + 4 * (ε * t ^ 2) := by ring
    have hCt3 : C * t ^ 3 ≤ (1 / 2) * (ε * t ^ 2) := by
      calc C * t ^ 3 = (C * t) * t ^ 2 := by ring
        _ ≤ (ε / 2) * t ^ 2 := mul_le_mul_of_nonneg_right ht_le_ε (sq_nonneg t)
        _ = (1 / 2) * (ε * t ^ 2) := by ring
    have hεt2_pos : 0 < ε * t ^ 2 := mul_pos hε_pos (sq_pos_of_pos ht_pos)
    have hsum_le : v (z₀ + y₁) + v (z₀ + y₂) + v (z₀ + y₃) + v (z₀ + y₄) ≤ 4 * v z₀ := by
      linarith
    dsimp [v] at hsum_le
    linarith
  have hqz0 : q z₀ ≤ 2 * R ^ 2 := by
    have h1 : z₀ ∈ Metric.closedBall (0 : ℂ) R := hz₀_mem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have hre : z₀.re ^ 2 ≤ R ^ 2 := by
      have : |z₀.re| ≤ R := (Complex.abs_re_le_norm z₀).trans h1
      nlinarith [abs_nonneg z₀.re, le_abs_self z₀.re, neg_le_abs z₀.re]
    have him : z₀.im ^ 2 ≤ R ^ 2 := by
      have : |z₀.im| ≤ R := (Complex.abs_im_le_norm z₀).trans h1
      nlinarith [abs_nonneg z₀.im, le_abs_self z₀.im, neg_le_abs z₀.im]
    dsimp [q]
    linarith
  have hεq : ε * q z₀ ≤ δ := by
    calc ε * q z₀ ≤ ε * (2 * R ^ 2 + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
          linarith
      _ = δ := div_mul_cancel₀ δ hdenom_pos.ne'
  have hqw_nonneg : 0 ≤ ε * q w := by
    dsimp [q]
    positivity
  have hvw := hz₀_le w hw
  have hFz0 := hsphere z₀ hz₀_sphere
  dsimp [v] at hvw
  linarith

private theorem norm_le_of_sphere_le {U : Set ℂ} {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {R M : ℝ} (hR : 0 < R) (hU : Metric.closedBall (0 : ℂ) R ⊆ U) (hM : 0 ≤ M)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖F z‖ ≤ M) :
    ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖F w‖ ≤ M := by
  intro w hw
  by_cases hw0 : F w = 0
  · simp [hw0, hM]
  · let u : ℂ := (‖F w‖ : ℂ) / F w
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hw0)]
    have huF_anal : AnalyticOnNhd ℂ (fun z => u * F z) U :=
      fun z hz => analyticAt_const.mul (hF z hz)
    have huF_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, (u * F z).re ≤ M := by
      intro z hz
      calc (u * F z).re ≤ ‖u * F z‖ := Complex.re_le_norm _
        _ = ‖u‖ * ‖F z‖ := norm_mul u (F z)
        _ = ‖F z‖ := by rw [hu_norm, one_mul]
        _ ≤ M := hsphere z hz
    have hle := re_le_of_sphere_le huF_anal hR hU huF_sphere w hw
    have huFw : u * F w = (‖F w‖ : ℂ) := div_mul_cancel₀ (‖F w‖ : ℂ) hw0
    simpa [huFw] using hle

private theorem analyticAt_dslope_zero {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) :
    AnalyticAt ℂ (fun w => if w = 0 then deriv h 0 else h w / w) 0 := by
  let c : ℕ → ℂ := fun n => iteratedDeriv n h 0 / n.factorial
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n => c (n + 1))
  have hp : HasFPowerSeriesAt h p 0 := hh.hasFPowerSeriesAt
  have hc0 : c 0 = 0 := by
    simp [c, h0]
  have hc1 : c 1 = deriv h 0 := by
    simp [c]
  refine HasFPowerSeriesAt.analyticAt (p := q) ?_
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [hasFPowerSeriesAt_iff.mp hp] with z hz
  simp only [q, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]
  simp only [p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add] at hz
  by_cases hz0 : z = 0
  · subst hz0
    simp only [↓reduceIte, ← hc1]
    simpa using hasSum_single (f := fun n : ℕ => (0 : ℂ) ^ n * c (n + 1)) 0
      (fun n hn => by simp [zero_pow hn])
  · simp only [hz0, ↓reduceIte]
    have hz1 := (hasSum_nat_add_iff' 1).mpr hz
    simp only [Finset.sum_range_one, pow_zero, one_mul, hc0, sub_zero] at hz1
    have hz2 := hz1.mul_left z⁻¹
    rw [← div_eq_inv_mul] at hz2
    refine hz2.congr_fun fun n => ?_
    rw [pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]

private theorem norm_deriv_le_of_closedBall {U : Set ℂ} {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) {z₀ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hball : Metric.closedBall z₀ R ⊆ U)
    (hM : ∀ z ∈ Metric.closedBall z₀ R, ‖g z‖ ≤ M) :
    ‖deriv g z₀‖ ≤ M / R := by
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (g z₀)).trans (hM z₀ (Metric.mem_closedBall_self hR.le))
  let h : ℂ → ℂ := fun w => (2 : ℂ)⁻¹ * (g (z₀ + w) - g (z₀ + -w))
  have hh_anal : ∀ w ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ h w := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hw_plus : z₀ + w ∈ U := by
      apply hball
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hw
    have hw_minus : z₀ + -w ∈ U := by
      apply hball
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_neg]
      exact hw
    have h1 : AnalyticAt ℂ (fun ζ => g (z₀ + ζ)) w :=
      AnalyticAt.comp (g := g) (f := fun ζ => z₀ + ζ) (hg (z₀ + w) hw_plus)
        (analyticAt_const.add analyticAt_id)
    have h2 : AnalyticAt ℂ (fun ζ => g (z₀ + -ζ)) w :=
      AnalyticAt.comp (g := g) (f := fun ζ => z₀ + -ζ) (hg (z₀ + -w) hw_minus)
        (analyticAt_const.add analyticAt_id.neg)
    exact analyticAt_const.mul (h1.sub h2)
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv_h0 : deriv h 0 = deriv g z₀ := by
    have hz0U : z₀ ∈ U := hball (Metric.mem_closedBall_self hR.le)
    have hgd : HasFDerivAt g (fderiv ℂ g z₀) z₀ := (hg z₀ hz0U).differentiableAt.hasFDerivAt
    have h_plus : HasFDerivAt (fun w : ℂ => z₀ + w) (ContinuousLinearMap.id ℂ ℂ) 0 := by
      simpa using (hasFDerivAt_id (0 : ℂ)).const_add z₀
    have h_minus : HasFDerivAt (fun w : ℂ => z₀ + -w) (-ContinuousLinearMap.id ℂ ℂ) 0 := by
      simpa using (hasFDerivAt_id (0 : ℂ)).neg.const_add z₀
    have hg_plus : HasFDerivAt (fun w => g (z₀ + w))
        ((fderiv ℂ g z₀).comp (ContinuousLinearMap.id ℂ ℂ)) 0 :=
      HasFDerivAt.comp (0 : ℂ) (by simpa using hgd) h_plus
    have hg_minus : HasFDerivAt (fun w => g (z₀ + -w))
        ((fderiv ℂ g z₀).comp (-ContinuousLinearMap.id ℂ ℂ)) 0 :=
      HasFDerivAt.comp (0 : ℂ) (by simpa using hgd) h_minus
    have hh_fderiv : HasFDerivAt h
        ((ContinuousLinearMap.mul ℂ ℂ (2 : ℂ)⁻¹).comp
          (((fderiv ℂ g z₀).comp (ContinuousLinearMap.id ℂ ℂ)) -
            ((fderiv ℂ g z₀).comp (-ContinuousLinearMap.id ℂ ℂ)))) 0 :=
      ((ContinuousLinearMap.mul ℂ ℂ (2 : ℂ)⁻¹).hasFDerivAt).comp (0 : ℂ) (hg_plus.sub hg_minus)
    change fderiv ℂ h 0 1 = fderiv ℂ g z₀ 1
    rw [hh_fderiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      neg_apply, ContinuousLinearMap.id_apply, map_neg,
      ContinuousLinearMap.mul_apply']
    ring
  let F : ℂ → ℂ := fun w => if w = 0 then deriv h 0 else h w / w
  have hF_anal : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) R) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      exact analyticAt_dslope_zero (hh_anal 0 hw) hh0
    · have hinv : AnalyticAt ℂ (fun ζ : ℂ => ζ⁻¹) w := analyticAt_inv hw0
      have hmul : AnalyticAt ℂ (fun ζ : ℂ => h ζ * ζ⁻¹) w := (hh_anal w hw).mul hinv
      refine hmul.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw0] with ζ hζ
      simp [F, hζ, div_eq_mul_inv]
  have hF_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖F w‖ ≤ M / R := by
    intro w hw
    have hw_norm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw_norm
      linarith
    have hw_plus : z₀ + w ∈ Metric.closedBall z₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hw_norm]
    have hw_minus : z₀ + -w ∈ Metric.closedBall z₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_neg, hw_norm]
    have hhw : ‖h w‖ ≤ M := by
      dsimp [h]
      rw [norm_mul, norm_inv, Complex.norm_ofNat]
      have htri : ‖g (z₀ + w) - g (z₀ + -w)‖ ≤ ‖g (z₀ + w)‖ + ‖g (z₀ + -w)‖ :=
        norm_sub_le _ _
      have h1 := hM (z₀ + w) hw_plus
      have h2 := hM (z₀ + -w) hw_minus
      linarith
    dsimp [F]
    simp only [hw0, ↓reduceIte, norm_div, hw_norm]
    exact div_le_div_of_nonneg_right hhw hR.le
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := Metric.mem_closedBall_self hR.le
  have hF0 := norm_le_of_sphere_le hF_anal hR Subset.rfl (div_nonneg hM_nonneg hR.le) hF_sphere 0 h0_mem
  simpa [F, hderiv_h0] using hF0

private theorem norm_complexProfileJet_le_private {m : ℕ} {U : Set (ComplexSpace m)}
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ComplexSpace m} {δ M : ℝ} (hδ : 0 < δ) (hball : Metric.closedBall z δ ⊆ U)
    (hM : ∀ y ∈ Metric.closedBall z δ, ‖f y‖ ≤ M) (word : List (Fin m)) :
    ‖complexProfileJet word f z‖ ≤ M * ((word.length : ℝ) / δ) ^ word.length := by
  cases word with
  | nil =>
      have hcenter : z ∈ Metric.closedBall z δ := by
        rw [Metric.mem_closedBall, dist_self]
        exact le_of_lt hδ
      simpa [complexProfileJet] using hM z hcenter
  | cons i tail =>
      let n : ℕ := tail.length + 1
      let nr : ℝ := n
      let ε : ℝ := δ / nr
      have hn : 0 < n := by dsimp [n]; omega
      have hnr : 0 < nr := by dsimp [nr]; exact_mod_cast hn
      have hε : 0 < ε := div_pos hδ hnr
      have hbound : ∀ w : List (Fin m), w.length ≤ n → ∀ y : ComplexSpace m,
          dist y z ≤ δ - (w.length : ℝ) * ε →
          ‖complexProfileJet w f y‖ ≤ M * (nr / δ) ^ w.length := by
        intro w
        induction w with
        | nil =>
            intro _ y hy
            have hy' : dist y z ≤ δ := by simpa using hy
            have hyball : y ∈ Metric.closedBall z δ := Metric.mem_closedBall.mpr hy'
            simpa [complexProfileJet] using hM y hyball
        | cons j w ih =>
            intro hw y hy
            have hlen : w.length + 1 ≤ n := by simpa using hw
            have htail : w.length ≤ n := Nat.le_of_succ_le hlen
            have hy' : dist y z ≤ δ - ((w.length : ℝ) + 1) * ε := by
              simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hy
            have hlen_nonneg : 0 ≤ (w.length : ℝ) := Nat.cast_nonneg _
            have hmove (ζ : ℂ) (hζ : ‖ζ‖ ≤ ε) :
                dist (y + ζ • Pi.single j (1 : ℂ)) z ≤ δ - (w.length : ℝ) * ε := by
              have heq : (y + ζ • Pi.single j (1 : ℂ)) - z =
                  (y - z) + ζ • Pi.single j (1 : ℂ) := by abel
              rw [dist_eq_norm, heq]
              calc
                ‖(y - z) + ζ • Pi.single j (1 : ℂ)‖ ≤
                    ‖y - z‖ + ‖ζ • Pi.single j (1 : ℂ)‖ := norm_add_le _ _
                _ = dist y z + ‖ζ‖ := by simp [dist_eq_norm, norm_smul, Pi.norm_single]
                _ ≤ (δ - ((w.length : ℝ) + 1) * ε) + ε := add_le_add hy' hζ
                _ = δ - (w.length : ℝ) * ε := by ring
            have hmoveδ (ζ : ℂ) (hζ : ‖ζ‖ ≤ ε) :
                dist (y + ζ • Pi.single j (1 : ℂ)) z ≤ δ :=
              (hmove ζ hζ).trans (sub_le_self _ (mul_nonneg hlen_nonneg hε.le))
            have hyδ : dist y z ≤ δ := by
              have hnonneg : 0 ≤ ((w.length : ℝ) + 1) * ε :=
                mul_nonneg (add_nonneg (Nat.cast_nonneg w.length) zero_le_one) hε.le
              exact hy'.trans (sub_le_self _ hnonneg)
            have hyU : y ∈ U := hball (Metric.mem_closedBall.mpr hyδ)
            let G : ComplexSpace m → ℂ := complexProfileJet w f
            let L : ℂ → ComplexSpace m := fun ζ => y + ζ • Pi.single j (1 : ℂ)
            let g : ℂ → ℂ := fun ζ => G (L ζ)
            have hGanalytic : AnalyticOnNhd ℂ G U :=
              analyticOnNhd_complexProfileJet hf w
            have hL_anal : ∀ ζ : ℂ, AnalyticAt ℂ L ζ := fun ζ =>
              have hsmul : AnalyticAt ℂ
                  (fun ζ : ℂ => ζ • (Pi.single j (1 : ℂ) : ComplexSpace m)) ζ :=
                ((ContinuousLinearMap.id ℂ ℂ).smulRight
                  (Pi.single j (1 : ℂ) : ComplexSpace m)).analyticAt ζ
              analyticAt_const.add hsmul
            have hg_anal : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) ε) := by
              intro ζ hζ
              have hζnorm : ‖ζ‖ ≤ ε := by
                simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
              have hLζU : L ζ ∈ U := hball (Metric.mem_closedBall.mpr (hmoveδ ζ hζnorm))
              exact AnalyticAt.comp (g := G) (f := L) (hGanalytic (L ζ) hLζU) (hL_anal ζ)
            have hC : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ε,
                ‖g ζ‖ ≤ M * (nr / δ) ^ w.length := by
              intro ζ hζ
              have hζnorm : ‖ζ‖ ≤ ε := by
                simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
              have hsmall := hmove ζ hζnorm
              simpa [g, G, L] using ih htail _ hsmall
            have hderivBound := norm_deriv_le_of_closedBall hg_anal hε Subset.rfl hC
            have hderivId :
                deriv g 0 = fderiv ℂ G y (Pi.single j (1 : ℂ)) := by
              simpa [g, G, L] using
                deriv_affine_comp_jet (G := G) (y := y)
                  (v := Pi.single j (1 : ℂ)) ((hGanalytic y hyU).differentiableAt)
            have hrecip : ε⁻¹ = nr / δ := by
              dsimp [ε]
              field_simp [hδ.ne', hnr.ne']
            calc
              ‖complexProfileJet (j :: w) f y‖ = ‖deriv g 0‖ := by
                change ‖fderiv ℂ G y (Pi.single j 1)‖ = ‖deriv g 0‖
                rw [← hderivId]
              _ ≤ (M * (nr / δ) ^ w.length) / ε := hderivBound
              _ = M * (nr / δ) ^ (w.length + 1) := by
                rw [div_eq_mul_inv, hrecip, pow_succ]
                ring
      have hlen_real : ((i :: tail).length : ℝ) = nr := by simp [n, nr]
      have hprod : nr * ε = δ := mul_div_cancel₀ δ hnr.ne'
      have hcenter : dist z z ≤ δ - ((i :: tail).length : ℝ) * ε := by
        rw [dist_self, hlen_real, hprod]
        linarith [hδ]
      have hfinal := hbound (i :: tail) (by simp [n]) z hcenter
      simpa [n, nr] using hfinal

private theorem sum_le_card_mul_max_private {d : ℕ} (hd : 0 < d) (ν : Fin d → ℕ) :
    ∃ k : Fin d, ∑ i : Fin d, ν i ≤ d * ν k := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' hne ν
  refine ⟨k, ?_⟩
  calc ∑ i : Fin d, ν i ≤ ∑ _i : Fin d, ν k := Finset.sum_le_sum fun i _ => by
         rw [← hk]
         exact Finset.le_sup' ν (Finset.mem_univ i)
    _ = d * ν k := by simp

private theorem nat_factorial_sum_le_pow_mul_prod_factorial_aux_private {d : ℕ} :
    ∀ (N : ℕ) (ν : Fin d → ℕ), ∑ i : Fin d, ν i = N →
      N.factorial ≤ d ^ N * ∏ i : Fin d, (ν i).factorial := by
  intro N
  refine Nat.strong_induction_on N fun N ih ν hN => ?_
  cases N with
  | zero =>
    have hzero : ∀ i : Fin d, ν i = 0 := by
      intro i
      have : ν i ≤ ∑ j : Fin d, ν j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hprod : ∏ i : Fin d, (ν i).factorial = 1 := by
      rw [Finset.prod_congr rfl (fun i _ => by rw [hzero i, Nat.factorial_zero])]
      simp
    simp [hprod]
  | succ n =>
    have hd : 0 < d := by
      by_contra hc
      have : d = 0 := by omega
      subst this
      have : ∑ i : Fin 0, ν i = 0 := rfl
      omega
    obtain ⟨k, hk⟩ := sum_le_card_mul_max_private hd ν
    rw [hN] at hk
    have hpos : 0 < ν k := by
      by_contra hc
      have : ν k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    let ν' : Fin d → ℕ := Function.update ν k (ν k - 1)
    have heq : ∀ i ∈ Finset.univ.erase k, ν' i = ν i := by
      intro i hi
      exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ ν
    have hsum_ν' : ∑ i : Fin d, ν' i = n := by
      calc ∑ i : Fin d, ν' i = ν' k + ∑ i ∈ Finset.univ.erase k, ν' i :=
            (Finset.add_sum_erase Finset.univ ν' (Finset.mem_univ k)).symm
        _ = (ν k - 1) + ∑ i ∈ Finset.univ.erase k, ν i := by
            rw [show ν' k = ν k - 1 by simp [ν'], Finset.sum_congr rfl heq]
        _ = n := by
            have h1 := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ k)
            rw [hN] at h1
            omega
    have hih := ih n (by omega) ν' hsum_ν'
    have hprod_ν' : ∏ i : Fin d, (ν' i).factorial =
        (ν k - 1).factorial * ∏ i ∈ Finset.univ.erase k, (ν i).factorial := by
      have h := (Finset.mul_prod_erase Finset.univ
        (fun i => (ν' i).factorial) (Finset.mem_univ k)).symm
      rw [h]
      congr 1
      · dsimp [ν']; rw [Function.update_self]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        dsimp [ν']
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hprod_ν : ∏ i : Fin d, (ν i).factorial =
        (ν k).factorial * ∏ i ∈ Finset.univ.erase k, (ν i).factorial :=
      (Finset.mul_prod_erase Finset.univ (fun i => (ν i).factorial) (Finset.mem_univ k)).symm
    rw [hprod_ν'] at hih
    have hrec : (n + 1).factorial = (n + 1) * n.factorial := rfl
    rw [hrec]
    have hstep1 : (n + 1) * n.factorial ≤
        (n + 1) * (d ^ n * ((ν k - 1).factorial * ∏ i ∈ Finset.univ.erase k, (ν i).factorial)) :=
      Nat.mul_le_mul_left (n + 1) hih
    have hstep3 : (n + 1) * (ν k - 1).factorial ≤ d * (ν k).factorial := by
      have hfac : (ν k).factorial = ν k * (ν k - 1).factorial := by
        conv_lhs => rw [show ν k = (ν k - 1) + 1 by omega]
        rw [Nat.factorial_succ, show (ν k - 1) + 1 = ν k by omega]
      calc (n + 1) * (ν k - 1).factorial ≤ (d * ν k) * (ν k - 1).factorial :=
            Nat.mul_le_mul_right _ hk
        _ = d * (ν k * (ν k - 1).factorial) := by ring
        _ = d * (ν k).factorial := by rw [← hfac]
    have hstep4 : d ^ n * ((n + 1) * (ν k - 1).factorial) *
        ∏ i ∈ Finset.univ.erase k, (ν i).factorial ≤
        d ^ n * (d * (ν k).factorial) * ∏ i ∈ Finset.univ.erase k, (ν i).factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep3)
    have hstep5 : d ^ n * (d * (ν k).factorial) * ∏ i ∈ Finset.univ.erase k, (ν i).factorial =
        d ^ (n + 1) * ∏ i : Fin d, (ν i).factorial := by
      rw [hprod_ν]
      ring
    have hstep2 : (n + 1) * (d ^ n * ((ν k - 1).factorial *
        ∏ i ∈ Finset.univ.erase k, (ν i).factorial)) =
        d ^ n * ((n + 1) * (ν k - 1).factorial) * ∏ i ∈ Finset.univ.erase k, (ν i).factorial := by
      ring
    omega

private theorem pow_self_le_exp_pow_mul_prod_factorial_private {d : ℕ} (ν : Fin d → ℕ) :
    ((∑ i : Fin d, ν i : ℕ) : ℝ) ^ (∑ i : Fin d, ν i) ≤
      (Real.exp 1 * (d : ℝ)) ^ (∑ i : Fin d, ν i) * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
  let N := ∑ i : Fin d, ν i
  have h1 := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at h1
  have hexp : Real.exp (N : ℝ) = Real.exp 1 ^ N := by
    have : (N : ℝ) = (N : ℝ) * 1 := by ring
    rw [this, Real.exp_nat_mul]
  rw [hexp] at h1
  have h2 : ((∑ i : Fin d, ν i).factorial : ℝ) ≤
      (d : ℝ) ^ (∑ i : Fin d, ν i) * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
    exact_mod_cast nat_factorial_sum_le_pow_mul_prod_factorial_aux_private _ ν rfl
  calc (N : ℝ) ^ N
      ≤ Real.exp 1 ^ N * (N.factorial : ℝ) := h1
    _ ≤ Real.exp 1 ^ N * ((d : ℝ) ^ N * ∏ i : Fin d, ((ν i).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (d : ℝ)) ^ N * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
        rw [mul_pow, mul_assoc]

private theorem jetWord_length_private {s : ℕ} (ν : Fin s → ℕ) :
    ((List.finRange s).flatMap (fun i => List.replicate (ν i) i)).length = ∑ i, ν i := by
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  have h1 : (∑ i, ν i) = Multiset.sum (Multiset.map ν Finset.univ.val) := rfl
  rw [h1, Finset.val_univ_fin, Multiset.map_coe, Multiset.sum_coe]

private def diagCLM_private {m : ℕ} (c : ComplexSpace m) : ComplexSpace m →L[ℂ] ComplexSpace m where
  toFun y := fun i => c i * y i
  map_add' _ _ := by funext i; simp [mul_add]
  map_smul' _ _ := by funext i; dsimp; ring
  cont := continuous_pi fun i => continuous_const.mul (continuous_apply i)

@[simp] private theorem diagCLM_private_apply {m : ℕ} (c y : ComplexSpace m) :
    diagCLM_private c y = fun i => c i * y i := rfl

private theorem diagCLM_private_single {m : ℕ} (c : ComplexSpace m) (i : Fin m) :
    diagCLM_private c (Pi.single i 1) = c i • Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private def wordScale_private {m : ℕ} (c : ComplexSpace m) (word : List (Fin m)) : ℂ :=
  (word.map c).prod

private theorem jet_comp_diag_private {m : ℕ} {U V : Set (ComplexSpace m)} (hU : IsOpen U)
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f V) (c : ComplexSpace m)
    (hmaps : ∀ y ∈ U, diagCLM_private c y ∈ V) :
    ∀ (word : List (Fin m)) {z : ComplexSpace m}, z ∈ U →
      complexProfileJet word (fun y => f (diagCLM_private c y)) z =
        wordScale_private c word * complexProfileJet word f (diagCLM_private c z)
  | [], _, _ => by simp [wordScale_private, complexProfileJet]
  | i :: word, z, hz => by
    change fderiv ℂ (complexProfileJet word (fun y => f (diagCLM_private c y))) z (Pi.single i 1) =
      wordScale_private c (i :: word) * complexProfileJet (i :: word) f (diagCLM_private c z)
    have heq : complexProfileJet word (fun y => f (diagCLM_private c y)) =ᶠ[𝓝 z]
        fun y => wordScale_private c word * complexProfileJet word f (diagCLM_private c y) := by
      filter_upwards [hU.mem_nhds hz] with y hy using jet_comp_diag_private hU hf c hmaps word hy
    rw [heq.fderiv_eq]
    have hd : DifferentiableAt ℂ (complexProfileJet word f) (diagCLM_private c z) :=
      (analyticOnNhd_complexProfileJet hf word _ (hmaps z hz)).differentiableAt
    have hcomp : HasFDerivAt (fun y => complexProfileJet word f (diagCLM_private c y))
        ((fderiv ℂ (complexProfileJet word f) (diagCLM_private c z)).comp (diagCLM_private c)) z :=
      hd.hasFDerivAt.comp z (diagCLM_private c).hasFDerivAt
    have hmul : HasFDerivAt
        (fun y => wordScale_private c word * complexProfileJet word f (diagCLM_private c y))
        ((ContinuousLinearMap.mul ℂ ℂ (wordScale_private c word)).comp
          ((fderiv ℂ (complexProfileJet word f) (diagCLM_private c z)).comp (diagCLM_private c))) z :=
      ((ContinuousLinearMap.mul ℂ ℂ (wordScale_private c word)).hasFDerivAt).comp z hcomp
    rw [hmul.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      diagCLM_private_single, map_smul, smul_eq_mul, wordScale_private, List.map_cons,
      List.prod_cons]
    change wordScale_private c word *
      (c i * complexProfileJet (i :: word) f (diagCLM_private c z)) =
      (c i * wordScale_private c word) * complexProfileJet (i :: word) f (diagCLM_private c z)
    ring

private def residualScale_private (S : AdditiveBSpec) :
    ComplexSpace (S.left.count + S.right.count + 1) :=
  Fin.append
    (fun _ : Fin (S.left.count + S.right.count) => ((S.profileRadius / 2 : ℝ) : ℂ))
    (fun _ : Fin 1 => ((S.stateRadius / 2 : ℝ) : ℂ))

private def formalArg_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  formalFieldJointArgs S (y, x)

private theorem analyticAt_formalArg_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    AnalyticAt ℂ (formalArg_private S x) y := by
  have h1 : AnalyticAt ℂ (fun y => (y, x)) y := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (g := formalFieldJointArgs S) (f := fun y => (y, x))
    (formalFieldJointArgs_analyticAt S (y, x)) h1

private theorem continuous_formalArg_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S) :
    Continuous (formalArg_private S x) :=
  continuous_iff_continuousAt.2 fun y =>
    (analyticAt_formalArg_private S x y).differentiableAt.continuousAt

private def formalEmbed_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  formalArg_private S x (diagCLM_private (residualScale_private S) y)

private theorem analyticAt_formalEmbed_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    AnalyticAt ℂ (formalEmbed_private S x) y :=
  (analyticAt_formalArg_private S x (diagCLM_private (residualScale_private S) y)).comp
    ((diagCLM_private (residualScale_private S)).analyticAt y)

private theorem formalEmbed_mem_domain_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (hx : x ∈ formalRoom S S.profileRadius (S.stateRadius / 2) S.parameterRadius)
    {y : ComplexSpace (S.left.count + S.right.count + 1)}
    (hy : y ∈ Metric.closedBall 0 1) :
    formalEmbed_private S x y ∈ S.field.domain := by
  rcases hx with ⟨hprof, hu, hη⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hs_pos := S.stateRadius_positive
  have hp_pos := S.profileRadius_positive
  dsimp [formalEmbed_private, formalArg_private, formalFieldJointArgs]
  refine S.larger_room _ _ _ _ _ ?_ ?_ ?_ ?_ hη
  · refine lt_of_le_of_lt ?_ hprof
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    exact norm_le_pi_norm _ (Fin.castAdd 1 i)
  · have hle : ‖fun i => diagCLM_private (residualScale_private S) y
        (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ ≤ S.profileRadius / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      simp only [diagCLM_private_apply]
      have hcast : residualScale_private S (Fin.castAdd 1 (Fin.castAdd S.right.count i)) =
          ((S.profileRadius / 2 : ℝ) : ℂ) := Fin.append_left _ _ _
      rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hy_i : ‖y (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ ≤ 1 :=
        (norm_le_pi_norm y _).trans hy
      nlinarith
    exact lt_of_le_of_lt hle (by linarith)
  · have hle : ‖fun i => diagCLM_private (residualScale_private S) y
        (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ ≤ S.profileRadius / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      simp only [diagCLM_private_apply]
      have hcast : residualScale_private S (Fin.castAdd 1 (Fin.natAdd S.left.count i)) =
          ((S.profileRadius / 2 : ℝ) : ℂ) := Fin.append_left _ _ _
      rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hy_i : ‖y (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ ≤ 1 :=
        (norm_le_pi_norm y _).trans hy
      nlinarith
    exact lt_of_le_of_lt hle (by linarith)
  · have hlast : ‖diagCLM_private (residualScale_private S) y
        (Fin.last (S.left.count + S.right.count))‖ ≤ S.stateRadius / 2 := by
      simp only [diagCLM_private_apply]
      have hlast_eq : residualScale_private S (Fin.last (S.left.count + S.right.count)) =
          ((S.stateRadius / 2 : ℝ) : ℂ) := by
        change residualScale_private S (Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1)) = _
        exact Fin.append_right _ _ (0 : Fin 1)
      rw [hlast_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hy_last : ‖y (Fin.last _)‖ ≤ 1 := (norm_le_pi_norm y _).trans hy
      nlinarith
    have htri : ‖formalState S x + diagCLM_private (residualScale_private S) y (Fin.last _) -
        (S.stateCenter : ℂ)‖ ≤
        ‖formalState S x - (S.stateCenter : ℂ)‖ +
          ‖diagCLM_private (residualScale_private S) y (Fin.last _)‖ := by
      have : formalState S x + diagCLM_private (residualScale_private S) y (Fin.last _) -
          (S.stateCenter : ℂ) =
          (formalState S x - (S.stateCenter : ℂ)) +
            diagCLM_private (residualScale_private S) y (Fin.last _) := by ring
      rw [this]
      exact norm_add_le _ _
    exact lt_of_le_of_lt htri (by linarith)

private theorem prod_map_flatMap_replicate_private {α β : Type*} [CommMonoid β]
    (l : List α) (c : α → β) (ν : α → ℕ) :
    ((l.flatMap (fun i => List.replicate (ν i) i)).map c).prod =
      (l.map (fun i => (c i) ^ (ν i))).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, ih]

private theorem norm_wordScale_residualScale_private (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    ‖wordScale_private (residualScale_private S)
        ((List.finRange (S.left.count + S.right.count + 1)).flatMap
          (fun i => List.replicate (α i) i))‖ =
      (S.profileRadius / 2) ^ (∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)) *
      (S.stateRadius / 2) ^ (α (Fin.last (S.left.count + S.right.count))) := by
  have hword : wordScale_private (residualScale_private S)
        ((List.finRange (S.left.count + S.right.count + 1)).flatMap
          (fun i => List.replicate (α i) i)) =
      ((S.profileRadius / 2 : ℝ) : ℂ) ^
        (∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)) *
      ((S.stateRadius / 2 : ℝ) : ℂ) ^ (α (Fin.last (S.left.count + S.right.count))) := by
    dsimp [wordScale_private]
    rw [prod_map_flatMap_replicate_private, ← Fin.prod_univ_def, Fin.prod_univ_castSucc]
    have hcast : ∀ i : Fin (S.left.count + S.right.count),
        residualScale_private S (Fin.castSucc i) = ((S.profileRadius / 2 : ℝ) : ℂ) :=
      fun i => Fin.append_left _ _ i
    have hlast : residualScale_private S (Fin.last (S.left.count + S.right.count)) =
        ((S.stateRadius / 2 : ℝ) : ℂ) := by
      change residualScale_private S (Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1)) = _
      exact Fin.append_right _ _ (0 : Fin 1)
    have hprod_fast : ∏ i : Fin (S.left.count + S.right.count),
        (residualScale_private S (Fin.castSucc i)) ^ (α (Fin.castSucc i)) =
        ((S.profileRadius / 2 : ℝ) : ℂ) ^
          (∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)) := by
      rw [Finset.prod_congr rfl (fun i _ => by rw [hcast i])]
      exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i => α (Fin.castAdd 1 i)) _
    rw [hprod_fast, hlast]
  have hp : 0 ≤ S.profileRadius / 2 := by linarith [S.profileRadius_positive]
  have hs : 0 ≤ S.stateRadius / 2 := by linarith [S.stateRadius_positive]
  rw [hword, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hp, Complex.norm_real, Real.norm_of_nonneg hs]

private theorem norm_residualFormalTaylor_le_of_room (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S)
    (hx : x ∈ formalRoom S S.profileRadius (S.stateRadius / 2) S.parameterRadius)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    ‖residualFormalTaylor S x α‖ ≤ residualFieldMajorant S α := by
  by_cases hpure : ∀ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i) = 0
  · have hx' : x ∈ formalRoom S S.profileRadius S.stateRadius S.parameterRadius :=
      formalRoom_mono le_rfl (by linarith [S.stateRadius_positive]) le_rfl hx
    rw [residualFormalTaylor_pure_of_room S x hx' α hpure, norm_zero]
    exact residualFieldMajorant_nonneg S α
  · let m := S.left.count + S.right.count + 1
    let word := (List.finRange m).flatMap (fun i => List.replicate (α i) i)
    let f : ComplexSpace m → ℂ := fun y =>
      residualFormalFieldValue S x (fun i => y (Fin.castAdd 1 i))
        (formalState S x + y (Fin.last (S.left.count + S.right.count)))
    let φ : ComplexSpace m → ℂ := fun y => f (diagCLM_private (residualScale_private S) y)
    have hf_app : (fun X : ComplexSpace m => f (@Fin.append m 0 ℂ X 0)) = f := by
      funext X
      have : @Fin.append m 0 ℂ X 0 = X := funext fun i => Fin.append_left X 0 i
      rw [this]
    have hφ_eq : φ = S.field.value ∘ formalEmbed_private S x := rfl
    have hφ_anal : AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) := by
      intro y hy
      rw [hφ_eq]
      exact (S.field.analytic _ (formalEmbed_mem_domain_private S x hx hy)).comp
        (analyticAt_formalEmbed_private S x y)
    have hφ_bound : ∀ y ∈ Metric.closedBall (0 : ComplexSpace m) 1, ‖φ y‖ ≤ S.field.bound := by
      intro y hy
      rw [hφ_eq]
      exact S.field.bounded _ (formalEmbed_mem_domain_private S x hx hy)
    have hjet := norm_complexProfileJet_le_private hφ_anal zero_lt_one Subset.rfl hφ_bound word
    rw [jetWord_length_private α, div_one] at hjet
    let V := (formalArg_private S x) ⁻¹' S.field.domain
    have hV_open : IsOpen V := S.field.domain_open.preimage (continuous_formalArg_private S x)
    have hf_anal : AnalyticOnNhd ℂ f V := by
      intro y hy
      exact (S.field.analytic _ hy).comp (analyticAt_formalArg_private S x y)
    have hmaps : ∀ y ∈ Metric.ball (0 : ComplexSpace m) 1,
        diagCLM_private (residualScale_private S) y ∈ V :=
      fun y hy => formalEmbed_mem_domain_private S x hx (Metric.ball_subset_closedBall hy)
    have h0_mem : (0 : ComplexSpace m) ∈ Metric.ball (0 : ComplexSpace m) 1 :=
      Metric.mem_ball_self zero_lt_one
    have hdiag := jet_comp_diag_private Metric.isOpen_ball hf_anal
      (residualScale_private S) hmaps word h0_mem
    rw [map_zero] at hdiag
    have hw_pos : 0 < ‖wordScale_private (residualScale_private S) word‖ := by
      rw [norm_wordScale_residualScale_private]
      have hp : 0 < S.profileRadius / 2 := by linarith [S.profileRadius_positive]
      have hs : 0 < S.stateRadius / 2 := by linarith [S.stateRadius_positive]
      exact mul_pos (pow_pos hp _) (pow_pos hs _)
    have hdiag_norm : ‖complexProfileJet word φ 0‖ =
        ‖wordScale_private (residualScale_private S) word‖ * ‖complexProfileJet word f 0‖ := by
      rw [hdiag, norm_mul]
    have hf_jet_norm : ‖complexProfileJet word f 0‖ =
        ‖complexProfileJet word φ 0‖ / ‖wordScale_private (residualScale_private S) word‖ := by
      rw [hdiag_norm, mul_div_cancel_left₀ _ hw_pos.ne']
    let N := ∑ i : Fin m, α i
    let fact := ∏ i : Fin m, ((α i).factorial : ℝ)
    have hfact_pos : 0 < fact :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (α i))
    have hnorm_fact : ‖∏ i : Fin m, ((α i).factorial : ℂ)‖ = fact := by
      rw [norm_prod]
      exact Finset.prod_congr rfl fun i _ => Complex.norm_natCast _
    have hdiv_fact : (N : ℝ) ^ N / fact ≤ (Real.exp 1 * (m : ℝ)) ^ N := by
      rw [div_le_iff₀ hfact_pos]
      exact pow_self_le_exp_pow_mul_prod_factorial_private α
    have hbound_pos : 0 ≤ S.field.bound := S.field.bound_positive.le
    have hjet_step : ‖complexProfileJet word f 0‖ / fact ≤
        S.field.bound * (Real.exp 1 * (m : ℝ)) ^ N /
          ‖wordScale_private (residualScale_private S) word‖ := by
      rw [hf_jet_norm, div_div, mul_comm, ← div_div]
      refine div_le_div_of_nonneg_right ?_ hw_pos.le
      calc ‖complexProfileJet word φ 0‖ / fact
          ≤ (S.field.bound * (N : ℝ) ^ N) / fact :=
            div_le_div_of_nonneg_right hjet hfact_pos.le
        _ = S.field.bound * ((N : ℝ) ^ N / fact) := by rw [mul_div_assoc]
        _ ≤ S.field.bound * (Real.exp 1 * (m : ℝ)) ^ N :=
            mul_le_mul_of_nonneg_left hdiv_fact hbound_pos
    let s_fast := ∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)
    let s_state := α (Fin.last (S.left.count + S.right.count))
    have hN_split : N = s_fast + s_state := Fin.sum_univ_castSucc α
    have hpow_add : (Real.exp 1 * (m : ℝ)) ^ N =
        (Real.exp 1 * (m : ℝ)) ^ s_fast * (Real.exp 1 * (m : ℝ)) ^ s_state := by
      rw [hN_split, pow_add]
    have h_fast_scale : (Real.exp 1 * (m : ℝ)) / (S.profileRadius / 2) =
        residualCauchyConstant S / S.profileRadius := by
      dsimp [residualCauchyConstant]
      rw [div_div_eq_mul_div]
      ring
    have h_state_scale : (Real.exp 1 * (m : ℝ)) / (S.stateRadius / 2) =
        residualCauchyConstant S / S.stateRadius := by
      dsimp [residualCauchyConstant]
      rw [div_div_eq_mul_div]
      ring
    have h_scale_comb : (Real.exp 1 * (m : ℝ)) ^ N /
        ‖wordScale_private (residualScale_private S) word‖ =
        (residualCauchyConstant S / S.profileRadius) ^ s_fast *
        (residualCauchyConstant S / S.stateRadius) ^ s_state := by
      rw [norm_wordScale_residualScale_private, hpow_add, mul_div_mul_comm, ← div_pow, ← div_pow,
        h_fast_scale, h_state_scale]
    have hfinal : S.field.bound * (Real.exp 1 * (m : ℝ)) ^ N /
        ‖wordScale_private (residualScale_private S) word‖ =
        residualFieldMajorant S α := by
      rw [mul_div_assoc, h_scale_comb]
      dsimp [residualFieldMajorant, s_fast, s_state]
      simp only [hpure, ↓reduceIte]
      ring
    unfold residualFormalTaylor profileTaylorCoefficient
    rw [hf_app, norm_div, hnorm_fact]
    exact hjet_step.trans_eq hfinal

/-! ## Section 3: Analyticity of `residualFormalCoeffs` and Cauchy bounds for slow operators -/

private def stateCoordIndex (S : AdditiveBSpec) :
    Fin ((S.slow.count + 1) + (1 + S.ordinaryDimension)) :=
  Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))

private lemma additiveBSlowState_eq_add_smul (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) (u : ℂ) :
    additiveBSlowState S x u =
      x + (u - formalState S x) • Pi.single (stateCoordIndex S) (1 : ℂ) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · have hne : Fin.castAdd (1 + S.ordinaryDimension) i ≠ stateCoordIndex S := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, stateCoordIndex, Fin.val_natAdd] at hval
      have hi := i.isLt
      omega
    simp [additiveBSlowState, Pi.single_eq_of_ne hne]
  · refine Fin.addCases (fun j₀ => ?_) (fun j₁ => ?_) j
    · have hj₀ : j₀ = 0 := Subsingleton.elim _ _
      subst hj₀
      simp [additiveBSlowState, stateCoordIndex, formalState]
    · have hne : Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 j₁) ≠ stateCoordIndex S := by
        intro h
        have h1 := Fin.natAdd_injective _ _ h
        have hval := congrArg Fin.val h1
        simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at hval
        omega
      simp [additiveBSlowState, Pi.single_eq_of_ne hne]

private lemma hasFDerivAt_additiveBSlowState (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) (u₀ : ℂ) :
    HasFDerivAt (additiveBSlowState S x)
      (ContinuousLinearMap.toSpanSingleton ℂ (Pi.single (stateCoordIndex S) (1 : ℂ))) u₀ := by
  rw [hasFDerivAt_pi']
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · have hne : Fin.castAdd (1 + S.ordinaryDimension) i ≠ stateCoordIndex S := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, stateCoordIndex, Fin.val_natAdd] at hval
      have hi := i.isLt
      omega
    convert hasFDerivAt_const (x (Fin.castAdd (1 + S.ordinaryDimension) i)) u₀ using 1
    · funext u
      simp [additiveBSlowState]
    · ext
      simp [Pi.single_eq_of_ne hne]
  · refine Fin.addCases (fun j₀ => ?_) (fun j₁ => ?_) j
    · have hj₀ : j₀ = 0 := Subsingleton.elim _ _
      subst hj₀
      convert hasFDerivAt_id u₀ using 1
      · funext u
        simp [additiveBSlowState]
      · ext
        simp [stateCoordIndex]
    · have hne : Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 j₁) ≠ stateCoordIndex S := by
        intro h
        have h1 := Fin.natAdd_injective _ _ h
        have hval := congrArg Fin.val h1
        simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at hval
        omega
      convert hasFDerivAt_const (x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 j₁))) u₀ using 1
      · funext u
        simp [additiveBSlowState]
      · ext
        simp [Pi.single_eq_of_ne hne]

private lemma formalStateDeriv_eq_fderiv (S : AdditiveBSpec)
    {f : AdditiveBSlowArguments S → ℂ} {x : AdditiveBSlowArguments S}
    (hf : DifferentiableAt ℂ f x) :
    formalStateDeriv S f x =
      fderiv ℂ f x (Pi.single (stateCoordIndex S) (1 : ℂ)) := by
  have hf' : HasFDerivAt f (fderiv ℂ f x) (additiveBSlowState S x (formalState S x)) := by
    have hself : additiveBSlowState S x (formalState S x) = x := by
      simp [additiveBSlowState_eq_add_smul]
    simpa [hself] using hf.hasFDerivAt
  have hcomp := hf'.comp (formalState S x) (hasFDerivAt_additiveBSlowState S x (formalState S x))
  change fderiv ℂ (f ∘ additiveBSlowState S x) (formalState S x) 1 = _
  rw [hcomp.fderiv]
  simp

private lemma hasDerivAt_cexp_zero : HasDerivAt Complex.exp 1 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 c, lt_min zero_lt_one hc, fun z hz => ?_⟩
  rw [dist_zero_right] at hz
  have hz1 : ‖z‖ ≤ 1 := (hz.trans_le (min_le_left 1 c)).le
  have hzc : ‖z‖ ≤ c := (hz.trans_le (min_le_right 1 c)).le
  have hexp := Complex.norm_exp_sub_one_sub_id_le hz1
  simp only [Complex.exp_zero, sub_zero, smul_eq_mul, mul_one]
  calc ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 := hexp
    _ = ‖z‖ * ‖z‖ := sq ‖z‖
    _ ≤ c * ‖z‖ := mul_le_mul_of_nonneg_right hzc (norm_nonneg z)

private def formalEulerVector (S : AdditiveBSpec) (x : AdditiveBSlowArguments S) :
    AdditiveBSlowArguments S :=
  Fin.append
    (fun i => (additiveSlowWeight S.slow i : ℂ) * formalProfiles S x i)
    0

private lemma formalEulerVector_eq_sum (S : AdditiveBSpec) (x : AdditiveBSlowArguments S) :
    formalEulerVector S x =
      ∑ i : Fin (S.slow.count + 1),
        ((additiveSlowWeight S.slow i : ℂ) * formalProfiles S x i) •
          Pi.single (Fin.castAdd (1 + S.ordinaryDimension) i) (1 : ℂ) := by
  funext k
  rw [Finset.sum_apply]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [formalEulerVector, Fin.append_left, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne
      have hne' : Fin.castAdd (1 + S.ordinaryDimension) i ≠
          Fin.castAdd (1 + S.ordinaryDimension) i' :=
        fun h => hne (Fin.castAdd_injective _ _ h).symm
      simp [Pi.single_eq_of_ne hne']
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim
  · simp only [formalEulerVector, Fin.append_right, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : Fin.natAdd (S.slow.count + 1) j ≠ Fin.castAdd (1 + S.ordinaryDimension) i := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      have hi := i.isLt
      omega
    simp [Pi.single_eq_of_ne hne]

private lemma hasFDerivAt_formalProfileScale_zero (S : AdditiveBSpec)
    (x : AdditiveBSlowArguments S) :
    HasFDerivAt (fun s : ℂ => formalProfileScale S s x)
      (ContinuousLinearMap.toSpanSingleton ℂ (formalEulerVector S x)) 0 := by
  rw [hasFDerivAt_pi']
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · let w : ℂ := (additiveSlowWeight S.slow i : ℂ)
    let a : ℂ := formalProfiles S x i
    have h1 : HasFDerivAt (fun s : ℂ => w * s) (ContinuousLinearMap.mul ℂ ℂ w) 0 :=
      (ContinuousLinearMap.mul ℂ ℂ w).hasFDerivAt
    have h2 : HasFDerivAt Complex.exp (ContinuousLinearMap.toSpanSingleton ℂ 1) (w * 0) := by
      simpa using hasDerivAt_cexp_zero.hasFDerivAt
    have h3 : HasFDerivAt (fun s : ℂ => Complex.exp (w * s))
        ((ContinuousLinearMap.toSpanSingleton ℂ 1).comp (ContinuousLinearMap.mul ℂ ℂ w)) 0 :=
      h2.comp 0 h1
    have h4 : HasFDerivAt (fun z : ℂ => z • a)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) a) (Complex.exp (w * 0)) :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) a).hasFDerivAt
    have h5 := h4.comp 0 h3
    convert h5 using 1
    · funext s
      simp [formalProfileScale, w, a, smul_eq_mul]
    · ext
      simp [formalEulerVector, w, a, smul_eq_mul]
  · have hconst : HasFDerivAt
        (fun _s : ℂ => x (Fin.natAdd (S.slow.count + 1) j))
        (0 : ℂ →L[ℂ] ℂ) 0 := hasFDerivAt_const _ 0
    convert hconst using 1
    · funext s
      simp [formalProfileScale]
    · ext
      simp [formalEulerVector]

private lemma formalEuler_eq_sum_fderiv (S : AdditiveBSpec)
    {f : AdditiveBSlowArguments S → ℂ} {x : AdditiveBSlowArguments S}
    (hf : DifferentiableAt ℂ f x) :
    formalEuler S f x =
      ∑ i : Fin (S.slow.count + 1),
        ((additiveSlowWeight S.slow i : ℂ) * formalProfiles S x i) *
          fderiv ℂ f x (Pi.single (Fin.castAdd (1 + S.ordinaryDimension) i) (1 : ℂ)) := by
  have hf' : HasFDerivAt f (fderiv ℂ f x) (formalProfileScale S 0 x) := by
    simpa [formalProfileScale_zero] using hf.hasFDerivAt
  have hcomp := hf'.comp 0 (hasFDerivAt_formalProfileScale_zero S x)
  have h1 : formalEuler S f x = fderiv ℂ f x (formalEulerVector S x) := by
    change fderiv ℂ (f ∘ fun s => formalProfileScale S s x) 0 1 = _
    rw [hcomp.fderiv]
    simp
  rw [h1, formalEulerVector_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

private theorem analyticOnNhd_formalStateDeriv (S : AdditiveBSpec)
    {U : Set (AdditiveBSlowArguments S)} (hU : IsOpen U)
    {f : AdditiveBSlowArguments S → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (formalStateDeriv S f) U := by
  have h1 : AnalyticOnNhd ℂ
      (fun x => fderiv ℂ f x (Pi.single (stateCoordIndex S) (1 : ℂ))) U :=
    (ContinuousLinearMap.apply ℂ ℂ
      (Pi.single (stateCoordIndex S) (1 : ℂ) : AdditiveBSlowArguments S)).comp_analyticOnNhd
      hf.fderiv
  refine AnalyticOnNhd.congr hU h1 fun x hx => ?_
  exact (formalStateDeriv_eq_fderiv S (hf x hx).differentiableAt).symm

private theorem analyticOnNhd_formalEuler (S : AdditiveBSpec)
    {U : Set (AdditiveBSlowArguments S)} (hU : IsOpen U)
    {f : AdditiveBSlowArguments S → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (formalEuler S f) U := by
  have hsum : AnalyticOnNhd ℂ
      (fun x => ∑ i : Fin (S.slow.count + 1),
        ((additiveSlowWeight S.slow i : ℂ) * formalProfiles S x i) *
          fderiv ℂ f x (Pi.single (Fin.castAdd (1 + S.ordinaryDimension) i) (1 : ℂ))) U := by
    intro x hx
    refine Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_
    have hcoord : AnalyticAt ℂ (fun y : AdditiveBSlowArguments S => formalProfiles S y i) x :=
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin ((S.slow.count + 1) + (1 + S.ordinaryDimension)) => ℂ)
        (Fin.castAdd (1 + S.ordinaryDimension) i)).analyticAt x
    have hweight : AnalyticAt ℂ
        (fun y : AdditiveBSlowArguments S =>
          (additiveSlowWeight S.slow i : ℂ) * formalProfiles S y i) x :=
      analyticAt_const.mul hcoord
    have hdir : AnalyticAt ℂ
        (fun y : AdditiveBSlowArguments S =>
          fderiv ℂ f y (Pi.single (Fin.castAdd (1 + S.ordinaryDimension) i) (1 : ℂ))) x :=
      ((ContinuousLinearMap.apply ℂ ℂ
        (Pi.single (Fin.castAdd (1 + S.ordinaryDimension) i) (1 : ℂ) :
          AdditiveBSlowArguments S)).comp_analyticOnNhd hf.fderiv) x hx
    exact hweight.mul hdir
  refine AnalyticOnNhd.congr hU hsum fun x hx => ?_
  exact (formalEuler_eq_sum_fderiv S (hf x hx).differentiableAt).symm

/-! ### Polynomial analyticity preservation -/

private def PolyAnalyticOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (P : E → Polynomial ℂ) : Prop :=
  ∀ j, AnalyticOnNhd ℂ (fun x => (P x).coeff j) U

private def MvPolyAnalyticOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (U : Set E) (Φ : E → MvPolynomial (Fin n) (Polynomial ℂ)) : Prop :=
  ∀ m, PolyAnalyticOn U (fun x => (Φ x).coeff m)

private lemma polyAnalyticOn_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) : PolyAnalyticOn U (fun _ => 0) := by
  intro j
  simpa using analyticOnNhd_const (v := (0 : ℂ))

private lemma polyAnalyticOn_C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    PolyAnalyticOn U (fun x => Polynomial.C (f x)) := by
  intro j
  by_cases hj : j = 0
  · subst hj
    simpa [Polynomial.coeff_C_zero] using hf
  · have hEq : (fun x => (Polynomial.C (f x)).coeff j) = fun _ => 0 := by
      funext x
      exact Polynomial.coeff_C_of_ne_zero hj
    rw [hEq]
    exact analyticOnNhd_const

private lemma polyAnalyticOn_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → Polynomial ℂ}
    (hP : PolyAnalyticOn U P) (hQ : PolyAnalyticOn U Q) :
    PolyAnalyticOn U (fun x => P x + Q x) := by
  intro j x hx
  have hEq : (fun y => (P y + Q y).coeff j) = fun y => (P y).coeff j + (Q y).coeff j := by
    funext y
    exact Polynomial.coeff_add (P y) (Q y) j
  rw [hEq]
  exact (hP j x hx).add (hQ j x hx)

private lemma polyAnalyticOn_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → Polynomial ℂ}
    (hP : PolyAnalyticOn U P) (hQ : PolyAnalyticOn U Q) :
    PolyAnalyticOn U (fun x => P x * Q x) := by
  intro j x hx
  have hEq : (fun y => (P y * Q y).coeff j) =
      fun y => ∑ p ∈ Finset.antidiagonal j, (P y).coeff p.1 * (Q y).coeff p.2 := by
    funext y
    exact Polynomial.coeff_mul (P y) (Q y) j
  rw [hEq]
  exact Finset.analyticAt_fun_sum (Finset.antidiagonal j) fun p _ =>
    (hP p.1 x hx).mul (hQ p.2 x hx)

private lemma polyAnalyticOn_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {U : Set E} (s : Finset ι) {P : ι → E → Polynomial ℂ}
    (hP : ∀ i ∈ s, PolyAnalyticOn U (P i)) :
    PolyAnalyticOn U (fun x => ∑ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using polyAnalyticOn_zero U
  | @insert a s ha ih =>
      have h1 : PolyAnalyticOn U (P a) := hP a (Finset.mem_insert_self a s)
      have h2 : PolyAnalyticOn U (fun x => ∑ i ∈ s, P i x) :=
        ih fun i hi => hP i (Finset.mem_insert_of_mem hi)
      intro j x hx
      simpa [Finset.sum_insert ha] using (polyAnalyticOn_add h1 h2) j x hx

private lemma polyAnalyticOn_formalSlowPolynomial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {a : ℕ → E → ℂ} (J : ℕ)
    (ha : ∀ i ≤ J, AnalyticOnNhd ℂ (a i) U) :
    PolyAnalyticOn U (fun x => formalSlowPolynomial (fun i => a i x) J) := by
  intro j
  by_cases hj : j ≤ J
  · have hEq : (fun x => (formalSlowPolynomial (fun i => a i x) J).coeff j) = a j := by
      funext x
      simp [formalSlowPolynomial, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range, hj]
    rw [hEq]
    exact ha j hj
  · have hEq : (fun x => (formalSlowPolynomial (fun i => a i x) J).coeff j) = fun _ => 0 := by
      funext x
      simp [formalSlowPolynomial, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range, hj]
    rw [hEq]
    exact analyticOnNhd_const

private lemma mvPolyAnalyticOn_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (U : Set E) : MvPolyAnalyticOn (n := n) U (fun _ => 0) := by
  intro m
  simpa using polyAnalyticOn_zero U

private lemma mvPolyAnalyticOn_C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {U : Set E} {P : E → Polynomial ℂ} (hP : PolyAnalyticOn U P) :
    MvPolyAnalyticOn (n := n) U (fun x => MvPolynomial.C (P x)) := by
  classical
  intro m
  by_cases hm : m = 0
  · subst hm
    simpa [MvPolynomial.coeff_C] using hP
  · have hEq : (fun x => (MvPolynomial.C (P x) : MvPolynomial (Fin n) (Polynomial ℂ)).coeff m) =
        fun _ => 0 := by
      funext x
      simp [MvPolynomial.coeff_C, Ne.symm hm]
    rw [hEq]
    exact polyAnalyticOn_zero U

private lemma mvPolyAnalyticOn_X {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (U : Set E) (i : Fin n) :
    MvPolyAnalyticOn (n := n) U (fun _ => MvPolynomial.X i) := by
  intro m j
  exact analyticOnNhd_const

private lemma mvPolyAnalyticOn_monomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {U : Set E} (m₀ : Fin n →₀ ℕ) {P : E → Polynomial ℂ}
    (hP : PolyAnalyticOn U P) :
    MvPolyAnalyticOn (n := n) U (fun x => MvPolynomial.monomial m₀ (P x)) := by
  classical
  intro m
  by_cases hm : m = m₀
  · subst hm
    simpa [MvPolynomial.coeff_monomial] using hP
  · have hEq : (fun x => (MvPolynomial.monomial m₀ (P x)).coeff m) = fun _ => 0 := by
      funext x
      simp [MvPolynomial.coeff_monomial, Ne.symm hm]
    rw [hEq]
    exact polyAnalyticOn_zero U

private lemma mvPolyAnalyticOn_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {U : Set E} {Φ Ψ : E → MvPolynomial (Fin n) (Polynomial ℂ)}
    (hΦ : MvPolyAnalyticOn U Φ) (hΨ : MvPolyAnalyticOn U Ψ) :
    MvPolyAnalyticOn U (fun x => Φ x + Ψ x) := by
  intro m
  exact polyAnalyticOn_add (hΦ m) (hΨ m)

private lemma mvPolyAnalyticOn_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {U : Set E} {Φ Ψ : E → MvPolynomial (Fin n) (Polynomial ℂ)}
    (hΦ : MvPolyAnalyticOn U Φ) (hΨ : MvPolyAnalyticOn U Ψ) :
    MvPolyAnalyticOn U (fun x => Φ x * Ψ x) := by
  classical
  intro m
  have hEq : (fun x => (Φ x * Ψ x).coeff m) =
      fun x => ∑ p ∈ Finset.antidiagonal m, (Φ x).coeff p.1 * (Ψ x).coeff p.2 := by
    funext x
    exact MvPolynomial.coeff_mul (Φ x) (Ψ x) m
  rw [hEq]
  exact polyAnalyticOn_sum (Finset.antidiagonal m) fun p _ =>
    polyAnalyticOn_mul (hΦ p.1) (hΨ p.2)

private lemma mvPolyAnalyticOn_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {U : Set E} {Φ : E → MvPolynomial (Fin n) (Polynomial ℂ)}
    (hΦ : MvPolyAnalyticOn U Φ) :
    ∀ k : ℕ, MvPolyAnalyticOn U (fun x => Φ x ^ k)
  | 0 => by
      have h1 : PolyAnalyticOn U (fun _ => (1 : Polynomial ℂ)) := by
        simpa using polyAnalyticOn_C (analyticOnNhd_const (v := (1 : ℂ)))
      simpa using mvPolyAnalyticOn_C (n := n) h1
  | k + 1 => by
      simpa only [pow_succ] using mvPolyAnalyticOn_mul (mvPolyAnalyticOn_pow hΦ k) hΦ

private lemma mvPolyAnalyticOn_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {n : ℕ} {U : Set E} (s : Finset ι)
    {Φ : ι → E → MvPolynomial (Fin n) (Polynomial ℂ)}
    (hΦ : ∀ i ∈ s, MvPolyAnalyticOn U (Φ i)) :
    MvPolyAnalyticOn U (fun x => ∑ i ∈ s, Φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using mvPolyAnalyticOn_zero U
  | @insert a s ha ih =>
      have h1 := hΦ a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi)
      intro m
      simpa [Finset.sum_insert ha] using (mvPolyAnalyticOn_add h1 h2) m

private lemma mvPolyAnalyticOn_ringFastPolynomial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} {U : Set E} (N : ℕ)
    {c : (Fin n → ℕ) → E → Polynomial ℂ}
    (hc : ∀ ν, additiveFastDegree ν ≤ N → PolyAnalyticOn U (c ν)) :
    MvPolyAnalyticOn U (fun x => ringFastPolynomial N (fun ν => c ν x)) := by
  let S_fin : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  dsimp [ringFastPolynomial]
  refine mvPolyAnalyticOn_sum S_fin fun μ hμ => ?_
  have hdeg : additiveFastDegree (fun i => (μ i).val) ≤ N := by
    simpa [S_fin, additiveFastDegree] using hμ
  exact mvPolyAnalyticOn_monomial _ (hc _ hdeg)

private theorem analyticOnNhd_residualFormalComposition (S : AdditiveBSpec)
    {U : Set (AdditiveBSlowArguments S)}
    (hU_sub : U ⊆ formalRoom S S.profileRadius S.stateRadius S.parameterRadius)
    {c : AdditiveBFormalArray S} (μ : AdditiveFastIndex S) (j : ℕ)
    (hc : ∀ ν, additiveFastDegree ν ≤ additiveFastDegree μ → ∀ i ≤ j,
      AnalyticOnNhd ℂ (c true ν i) U) :
    AnalyticOnNhd ℂ (residualFormalComposition S c μ j) U := by
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  let T : AdditiveBSlowArguments S → MvPolynomial (Fin n) (Polynomial ℂ) :=
    fun x => ringFastPolynomial N (fun ν => formalSlowPolynomial (fun i => c true ν i x) j)
  have hT : MvPolyAnalyticOn U T :=
    mvPolyAnalyticOn_ringFastPolynomial N fun ν hν =>
      polyAnalyticOn_formalSlowPolynomial j (hc ν hν)
  let S_fin : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  have hComp : MvPolyAnalyticOn U (fun x =>
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T x)
        (ringFastPolynomial N (fun α => Polynomial.C (residualFormalTaylor S x α)))) := by
    have hEq : (fun x => MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T x)
        (ringFastPolynomial N (fun α => Polynomial.C (residualFormalTaylor S x α)))) =
        fun x => ∑ v ∈ S_fin,
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val))
            (Polynomial.C (residualFormalTaylor S x (fun i => (v i).val))) *
          (T x) ^ (v (Fin.last n)).val := by
      funext x
      change (MvPolynomial.eval₂Hom MvPolynomial.C _
        (∑ v ∈ S_fin, MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
          (Polynomial.C (residualFormalTaylor S x (fun i => (v i).val))))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact eval₂Hom_fastLast_monomial_ring (T x)
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (Polynomial.C (residualFormalTaylor S x (fun i => (v i).val)))
    rw [hEq]
    refine mvPolyAnalyticOn_sum S_fin fun v _ => ?_
    have hTaylor : AnalyticOnNhd ℂ
        (fun x => residualFormalTaylor S x (fun i => (v i).val)) U :=
      (analyticOnNhd_residualFormalTaylor_of_room S (fun i => (v i).val)).mono hU_sub
    exact mvPolyAnalyticOn_mul
      (mvPolyAnalyticOn_monomial _ (polyAnalyticOn_C hTaylor))
      (mvPolyAnalyticOn_pow hT _)
  exact hComp m j

private theorem analyticOnNhd_residualFormalDrift (S : AdditiveBSpec)
    {U : Set (AdditiveBSlowArguments S)} (hU : IsOpen U)
    {c : AdditiveBFormalArray S} (μ : AdditiveFastIndex S) (j : ℕ)
    (hc_true : ∀ ν, additiveFastDegree ν ≤ additiveFastDegree μ → ∀ i ≤ j,
      AnalyticOnNhd ℂ (c true ν i) U)
    (hc_false : ∀ ν, additiveFastDegree ν ≤ additiveFastDegree μ → ∀ i ≤ j,
      AnalyticOnNhd ℂ (c false ν i) U) :
    AnalyticOnNhd ℂ (residualFormalDrift S c μ j) U := by
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  have h1 : MvPolyAnalyticOn U (fun x =>
      ringFastPolynomial N
        (fun ν => formalSlowPolynomial (fun i => formalStateDeriv S (c true ν i) x) j)) :=
    mvPolyAnalyticOn_ringFastPolynomial N fun ν hν =>
      polyAnalyticOn_formalSlowPolynomial j fun i hi =>
        analyticOnNhd_formalStateDeriv S hU (hc_true ν hν i hi)
  have h2 : MvPolyAnalyticOn U (fun x =>
      ringFastPolynomial N
        (fun ν => formalSlowPolynomial (fun i => c false ν i x) j)) :=
    mvPolyAnalyticOn_ringFastPolynomial N fun ν hν =>
      polyAnalyticOn_formalSlowPolynomial j (hc_false ν hν)
  exact (mvPolyAnalyticOn_mul h1 h2) m j

private theorem analyticOnNhd_inv_imbalance_clock (S : AdditiveBSpec)
    {rProf rState rParam : ℝ} (hrProf : rProf ≤ 1 / 2)
    (μ : AdditiveFastIndex S) (himb : additiveImbalance S μ ≠ 0) :
    AnalyticOnNhd ℂ
      (fun x : AdditiveBSlowArguments S =>
        (((additiveImbalance S μ : ℂ) *
          (1 + formalProfiles S x (Fin.last S.slow.count))))⁻¹)
      (formalRoom S rProf rState rParam) := by
  intro x ⟨hprof, _, _⟩
  have hcoord : AnalyticAt ℂ
      (fun y : AdditiveBSlowArguments S => formalProfiles S y (Fin.last S.slow.count)) x :=
    (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin ((S.slow.count + 1) + (1 + S.ordinaryDimension)) => ℂ)
      (Fin.castAdd (1 + S.ordinaryDimension) (Fin.last S.slow.count))).analyticAt x
  have hdenom : AnalyticAt ℂ
      (fun y : AdditiveBSlowArguments S =>
        (additiveImbalance S μ : ℂ) * (1 + formalProfiles S y (Fin.last S.slow.count))) x :=
    analyticAt_const.mul (analyticAt_const.add hcoord)
  have hne : (additiveImbalance S μ : ℂ) *
      (1 + formalProfiles S x (Fin.last S.slow.count)) ≠ 0 := by
    refine mul_ne_zero (Int.cast_ne_zero.mpr himb) ?_
    intro h0
    have hZ : formalProfiles S x (Fin.last S.slow.count) = -1 := by
      linear_combination h0
    have hnorm1 : ‖formalProfiles S x (Fin.last S.slow.count)‖ = 1 := by
      rw [hZ, norm_neg, norm_one]
    have hnorm_lt : ‖formalProfiles S x (Fin.last S.slow.count)‖ < 1 / 2 :=
      lt_of_le_of_lt (norm_le_pi_norm (formalProfiles S x) (Fin.last S.slow.count))
        (lt_of_lt_of_le hprof hrProf)
    linarith
  exact hdenom.inv hne

private theorem analyticOnNhd_residualFormalCoeffs_of_room (S : AdditiveBSpec) :
    ∀ (j : ℕ) (kind : Bool) (μ : AdditiveFastIndex S),
      AnalyticOnNhd ℂ (residualFormalCoeffs S kind μ j)
        (formalRoom S (min S.profileRadius (1 / 2)) S.stateRadius S.parameterRadius) := by
  classical
  let U := formalRoom S (min S.profileRadius (1 / 2)) S.stateRadius S.parameterRadius
  have hU_open : IsOpen U := isOpen_formalRoom S _ _ _
  have hU_sub : U ⊆ formalRoom S S.profileRadius S.stateRadius S.parameterRadius :=
    formalRoom_mono (min_le_left _ _) le_rfl le_rfl
  intro j
  refine Nat.strong_induction_on j fun j ih_j => ?_
  suffices hdeg : ∀ (D : ℕ) (kind : Bool) (μ : AdditiveFastIndex S),
      additiveFastDegree μ = D →
      AnalyticOnNhd ℂ (residualFormalCoeffs S kind μ j) U by
    intro kind μ
    exact hdeg (additiveFastDegree μ) kind μ rfl
  intro D
  refine Nat.strong_induction_on D fun D ih_D kind μ hD => ?_
  have hc_prev : ∀ (k : Bool) (ν : AdditiveFastIndex S),
      ν < μ → ∀ i ≤ j, AnalyticOnNhd ℂ (residualFormalCoeffs S k ν i) U := by
    intro k ν hν i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ih_j i hlt k ν
    · have hν_deg : additiveFastDegree ν < D := by
        rw [← hD]
        exact Finset.sum_lt_sum (fun m _ => hν.le m)
          (Function.ne_iff.mp hν.ne |> fun ⟨m, hm⟩ =>
            ⟨m, Finset.mem_univ m, lt_of_le_of_ne (hν.le m) hm⟩)
      exact ih_D (additiveFastDegree ν) hν_deg k ν rfl
  let c_low : AdditiveBFormalArray S :=
    fun k ν i x => if ν < μ then residualFormalCoeffs S k ν i x else 0
  have hc_low_anal : ∀ (k : Bool) (ν : AdditiveFastIndex S) (i : ℕ), i ≤ j →
      AnalyticOnNhd ℂ (c_low k ν i) U := by
    intro k ν i hi
    by_cases hν : ν < μ
    · have hEq : c_low k ν i = residualFormalCoeffs S k ν i := by
        funext x; dsimp [c_low]; simp [hν]
      rw [hEq]
      exact hc_prev k ν hν i hi
    · have hEq : c_low k ν i = fun _ => 0 := by
        funext x; dsimp [c_low]; simp [hν]
      rw [hEq]
      exact analyticOnNhd_const
  have hc_low_zero : ∀ k i x, c_low k 0 i x = 0 := by
    intro k i x
    dsimp [c_low]
    split_ifs
    · exact residualFormalCoeffs_zero S k i x
    · rfl
  have hcomp_eq : ∀ x ∈ U,
      residualFormalComposition S (residualFormalCoeffs S) μ j x =
        residualFormalComposition S c_low μ j x := by
    intro x hx
    dsimp [residualFormalComposition]
    apply congrArg (fun P : Polynomial ℂ => P.coeff j)
    refine ringCompositionCoefficient_congr_lt _ _ _ μ ?_ ?_ ?_ ?_
    · intro α hα
      rw [residualFormalTaylor_pure_of_room S x (hU_sub hx) α hα, Polynomial.C_0]
    · simp [formalSlowPolynomial, residualFormalCoeffs_zero]
    · simp [formalSlowPolynomial, hc_low_zero]
    · intro ν hν
      dsimp only [formalSlowPolynomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [c_low]
      simp [hν]
  have hdrift_eq : ∀ x ∈ U,
      residualFormalDrift S (residualFormalCoeffs S) μ j x =
        residualFormalDrift S c_low μ j x := by
    intro x _
    dsimp [residualFormalDrift]
    apply congrArg (fun P : Polynomial ℂ => P.coeff j)
    refine ringConvolutionCoefficient_congr_lt _ _ _ _ μ ?_ ?_ ?_ ?_ ?_ ?_
    · have hd0 : ∀ i, formalStateDeriv S (residualFormalCoeffs S true 0 i) x = 0 := by
        intro i
        have hfun : (fun u => residualFormalCoeffs S true 0 i (additiveBSlowState S x u)) =
            fun _ => 0 := funext fun u => residualFormalCoeffs_zero S true i _
        simp [formalStateDeriv, hfun]
      simp [formalSlowPolynomial, hd0]
    · have hd0 : ∀ i, formalStateDeriv S (c_low true 0 i) x = 0 := by
        intro i
        have hfun : (fun u => c_low true 0 i (additiveBSlowState S x u)) =
            fun _ => 0 := funext fun u => hc_low_zero true i _
        simp [formalStateDeriv, hfun]
      simp [formalSlowPolynomial, hd0]
    · simp [formalSlowPolynomial, residualFormalCoeffs_zero]
    · simp [formalSlowPolynomial, hc_low_zero]
    · intro ν hν
      dsimp only [formalSlowPolynomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfun : residualFormalCoeffs S true ν i = c_low true ν i := by
        funext y; dsimp [c_low]; simp [hν]
      rw [hfun]
    · intro ν hν
      dsimp only [formalSlowPolynomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [c_low]
      simp [hν]
  have hcomp_anal : AnalyticOnNhd ℂ
      (residualFormalComposition S (residualFormalCoeffs S) μ j) U := by
    have h1 := analyticOnNhd_residualFormalComposition S hU_sub (c := c_low) μ j
      (fun ν _ i hi => hc_low_anal true ν i hi)
    exact AnalyticOnNhd.congr hU_open h1 fun x hx => (hcomp_eq x hx).symm
  have hdrift_anal : AnalyticOnNhd ℂ
      (residualFormalDrift S (residualFormalCoeffs S) μ j) U := by
    have h1 := analyticOnNhd_residualFormalDrift S hU_open (c := c_low) μ j
      (fun ν _ i hi => hc_low_anal true ν i hi)
      (fun ν _ i hi => hc_low_anal false ν i hi)
    exact AnalyticOnNhd.congr hU_open h1 fun x hx => (hdrift_eq x hx).symm
  have heuler_anal : AnalyticOnNhd ℂ
      (fun x => if j = 0 then (0 : ℂ) else
        formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
          (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
            residualFormalCoeffs S true μ (j - 1) x) U := by
    by_cases hj : j = 0
    · subst hj
      simpa using analyticOnNhd_const (v := (0 : ℂ))
    · simp only [hj, ↓reduceIte]
      have hprev : AnalyticOnNhd ℂ (residualFormalCoeffs S true μ (j - 1)) U :=
        ih_j (j - 1) (by omega) true μ
      have hE : AnalyticOnNhd ℂ (formalEuler S (residualFormalCoeffs S true μ (j - 1))) U :=
        analyticOnNhd_formalEuler S hU_open hprev
      intro x hx
      exact (hE x hx).sub (analyticAt_const.mul (hprev x hx))
  have hnext_anal : AnalyticOnNhd ℂ
      (residualFormalNext S (residualFormalCoeffs S) kind μ j) U := by
    cases kind
    · change AnalyticOnNhd ℂ
        (fun x => if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualFormalComposition S (residualFormalCoeffs S) μ j x else 0) U
      by_cases hcond : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
      · simp only [hcond, and_self, ↓reduceIte]
        exact hcomp_anal
      · simp only [hcond, ↓reduceIte]
        exact analyticOnNhd_const
    · change AnalyticOnNhd ℂ
        (fun x => if additiveImbalance S μ = 0 then 0 else
          (residualFormalComposition S (residualFormalCoeffs S) μ j x -
            residualFormalDrift S (residualFormalCoeffs S) μ j x -
            (if j = 0 then 0 else
              formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
                (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                  residualFormalCoeffs S true μ (j - 1) x)) /
            ((additiveImbalance S μ : ℂ) *
              (1 + formalProfiles S x (Fin.last S.slow.count)))) U
      by_cases himb : additiveImbalance S μ = 0
      · simp only [himb, ↓reduceIte]
        exact analyticOnNhd_const
      · simp only [himb, ↓reduceIte]
        have hinv := analyticOnNhd_inv_imbalance_clock S
          (rProf := min S.profileRadius (1 / 2))
          (rState := S.stateRadius) (rParam := S.parameterRadius)
          (min_le_right S.profileRadius (1 / 2)) μ himb
        intro x hx
        have hnum : AnalyticAt ℂ
            (fun y => residualFormalComposition S (residualFormalCoeffs S) μ j y -
              residualFormalDrift S (residualFormalCoeffs S) μ j y -
              (if j = 0 then (0 : ℂ) else
                formalEuler S (residualFormalCoeffs S true μ (j - 1)) y -
                  (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                    residualFormalCoeffs S true μ (j - 1) y)) x :=
          ((hcomp_anal x hx).sub (hdrift_anal x hx)).sub (heuler_anal x hx)
        have hmul := hnum.mul (hinv x hx)
        refine hmul.congr ?_
        filter_upwards with y
        simp only [Pi.mul_apply, div_eq_mul_inv]
  exact AnalyticOnNhd.congr hU_open hnext_anal fun x hx =>
    (residualFormalCoeffs_eq_next_of_room S kind μ j x (hU_sub hx)).symm

/-! ### Cauchy bounds for `formalStateDeriv`, `formalEuler`, and `additiveBFormalEntry` -/

private def sumSlowWeight (S : AdditiveBSpec) : ℝ :=
  ∑ i : Fin (S.slow.count + 1), ‖(additiveSlowWeight S.slow i : ℂ)‖

private lemma sumSlowWeight_nonneg (S : AdditiveBSpec) : 0 ≤ sumSlowWeight S :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem norm_formalStateDeriv_le_of_room (S : AdditiveBSpec)
    {rProf rState rParam δ B : ℝ} (hδ : 0 < δ)
    {f : AdditiveBSlowArguments S → ℂ}
    (hf : AnalyticOnNhd ℂ f (formalRoom S rProf (rState + δ) rParam))
    (hB : ∀ y ∈ formalRoom S rProf (rState + δ) rParam, ‖f y‖ ≤ B)
    {x : AdditiveBSlowArguments S} (hx : x ∈ formalRoom S rProf rState rParam) :
    ‖formalStateDeriv S f x‖ ≤ B / δ := by
  rcases hx with ⟨hxP, hxS, hxA⟩
  let v : AdditiveBSlowArguments S := Pi.single (stateCoordIndex S) (1 : ℂ)
  let L : ℂ → AdditiveBSlowArguments S := fun ζ => x + ζ • v
  let g : ℂ → ℂ := fun ζ => f (L ζ)
  have hL_eq : ∀ ζ : ℂ, L ζ = additiveBSlowState S x (formalState S x + ζ) := by
    intro ζ
    rw [additiveBSlowState_eq_add_smul, add_sub_cancel_left]
  have hL_mem : ∀ ζ ∈ Metric.closedBall (0 : ℂ) δ,
      L ζ ∈ formalRoom S rProf (rState + δ) rParam := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    rw [hL_eq ζ]
    refine ⟨?_, ?_, ?_⟩
    · simpa [formalProfiles_additiveBSlowState] using hxP
    · rw [formalState_additiveBSlowState]
      have htri : ‖formalState S x + ζ - (S.stateCenter : ℂ)‖ ≤
          ‖formalState S x - (S.stateCenter : ℂ)‖ + ‖ζ‖ := by
        have : formalState S x + ζ - (S.stateCenter : ℂ) =
            (formalState S x - (S.stateCenter : ℂ)) + ζ := by ring
        rw [this]
        exact norm_add_le _ _
      linarith
    · simpa [formalParams_additiveBSlowState] using hxA
  have hL_anal : ∀ ζ : ℂ, AnalyticAt ℂ L ζ := fun ζ =>
    have hsmul : AnalyticAt ℂ (fun ζ : ℂ => ζ • v) ζ :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v).analyticAt ζ
    analyticAt_const.add hsmul
  have hg_anal : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) δ) := by
    intro ζ hζ
    exact AnalyticAt.comp (g := f) (f := L) (hf (L ζ) (hL_mem ζ hζ)) (hL_anal ζ)
  have hg_bound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) δ, ‖g ζ‖ ≤ B :=
    fun ζ hζ => hB (L ζ) (hL_mem ζ hζ)
  have hderiv := norm_deriv_le_of_closedBall hg_anal hδ Subset.rfl hg_bound
  have hx_mem : x ∈ formalRoom S rProf (rState + δ) rParam :=
    formalRoom_mono le_rfl (by linarith) le_rfl ⟨hxP, hxS, hxA⟩
  have hId1 : deriv g 0 = fderiv ℂ f x v := by
    simpa [g, L] using deriv_affine_comp_jet ((hf x hx_mem).differentiableAt)
  have hId2 : formalStateDeriv S f x = fderiv ℂ f x v :=
    formalStateDeriv_eq_fderiv S ((hf x hx_mem).differentiableAt)
  rw [hId2, ← hId1]
  exact hderiv

private theorem norm_formalEuler_le_of_room (S : AdditiveBSpec)
    {rProf rProf' rState rParam δ B : ℝ} (hδ : 0 < δ) (hrProf' : 0 ≤ rProf')
    (hstep : rProf' + δ ≤ rProf)
    {f : AdditiveBSlowArguments S → ℂ}
    (hf : AnalyticOnNhd ℂ f (formalRoom S rProf rState rParam))
    (hB : ∀ y ∈ formalRoom S rProf rState rParam, ‖f y‖ ≤ B)
    {x : AdditiveBSlowArguments S} (hx : x ∈ formalRoom S rProf' rState rParam) :
    ‖formalEuler S f x‖ ≤
      sumSlowWeight S * rProf' * (B / δ) := by
  rcases hx with ⟨hxP, hxS, hxA⟩
  have hx_mem : x ∈ formalRoom S rProf rState rParam :=
    formalRoom_mono (by linarith) le_rfl le_rfl ⟨hxP, hxS, hxA⟩
  have hB_nonneg : 0 ≤ B := (norm_nonneg (f x)).trans (hB x hx_mem)
  have hdir_bound : ∀ i : Fin (S.slow.count + 1),
      ‖fderiv ℂ f x (Pi.single (Fin.castAdd (1 + S.ordinaryDimension) i) (1 : ℂ))‖ ≤ B / δ := by
    intro i
    let k := Fin.castAdd (1 + S.ordinaryDimension) i
    let v : AdditiveBSlowArguments S := Pi.single k (1 : ℂ)
    let L : ℂ → AdditiveBSlowArguments S := fun ζ => x + ζ • v
    let g : ℂ → ℂ := fun ζ => f (L ζ)
    have hL_mem : ∀ ζ ∈ Metric.closedBall (0 : ℂ) δ,
        L ζ ∈ formalRoom S rProf rState rParam := by
      intro ζ hζ
      rw [Metric.mem_closedBall, dist_zero_right] at hζ
      refine ⟨?_, ?_, ?_⟩
      · have hnorm_le : ‖formalProfiles S (L ζ)‖ ≤ ‖formalProfiles S x‖ + ‖ζ‖ := by
          refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
            fun i' => ?_
          change ‖(x + ζ • v) (Fin.castAdd (1 + S.ordinaryDimension) i')‖ ≤ _
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc ‖x (Fin.castAdd (1 + S.ordinaryDimension) i') +
              ζ * v (Fin.castAdd (1 + S.ordinaryDimension) i')‖
              ≤ ‖formalProfiles S x i'‖ +
                ‖ζ‖ * ‖v (Fin.castAdd (1 + S.ordinaryDimension) i')‖ := by
                rw [← norm_mul]
                exact norm_add_le _ _
            _ ≤ ‖formalProfiles S x‖ + ‖ζ‖ * 1 := by
                refine add_le_add (norm_le_pi_norm (formalProfiles S x) i') ?_
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ζ)
                by_cases hi' : Fin.castAdd (1 + S.ordinaryDimension) i' = k
                · rw [hi']; simp [v]
                · simp [v, Pi.single_eq_of_ne hi']
            _ = ‖formalProfiles S x‖ + ‖ζ‖ := by ring
        linarith
      · have hstate_eq : formalState S (L ζ) = formalState S x := by
          have hne : stateCoordIndex S ≠ k := by
            intro h
            have hval := congrArg Fin.val h
            simp only [stateCoordIndex, k, Fin.val_natAdd, Fin.val_castAdd] at hval
            have hi := i.isLt
            omega
          change (x + ζ • v) (stateCoordIndex S) = x (stateCoordIndex S)
          simp [v, Pi.single_eq_of_ne hne]
        simpa [hstate_eq] using hxS
      · have hparam_eq : formalParams S (L ζ) = formalParams S x := by
          funext j
          have hne : Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 j) ≠ k := by
            intro h
            have hval := congrArg Fin.val h
            simp only [k, Fin.val_natAdd, Fin.val_castAdd] at hval
            have hi := i.isLt
            omega
          simp [formalParams, L, v, Pi.single_eq_of_ne hne]
        simpa [hparam_eq] using hxA
    have hL_anal : ∀ ζ : ℂ, AnalyticAt ℂ L ζ := fun ζ =>
      have hsmul : AnalyticAt ℂ (fun ζ : ℂ => ζ • v) ζ :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight v).analyticAt ζ
      analyticAt_const.add hsmul
    have hg_anal : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) δ) := by
      intro ζ hζ
      exact AnalyticAt.comp (g := f) (f := L) (hf (L ζ) (hL_mem ζ hζ)) (hL_anal ζ)
    have hg_bound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) δ, ‖g ζ‖ ≤ B :=
      fun ζ hζ => hB (L ζ) (hL_mem ζ hζ)
    have hderiv := norm_deriv_le_of_closedBall hg_anal hδ Subset.rfl hg_bound
    have hId1 : deriv g 0 = fderiv ℂ f x v := by
      simpa [g, L] using deriv_affine_comp_jet ((hf x hx_mem).differentiableAt)
    rw [← hId1]
    exact hderiv
  rw [formalEuler_eq_sum_fderiv S ((hf x hx_mem).differentiableAt)]
  calc ‖∑ i : Fin (S.slow.count + 1),
      ((additiveSlowWeight S.slow i : ℂ) * formalProfiles S x i) *
        fderiv ℂ f x (Pi.single (Fin.castAdd (1 + S.ordinaryDimension) i) (1 : ℂ))‖
      ≤ ∑ i : Fin (S.slow.count + 1),
          ‖((additiveSlowWeight S.slow i : ℂ) * formalProfiles S x i) *
            fderiv ℂ f x (Pi.single (Fin.castAdd (1 + S.ordinaryDimension) i) (1 : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin (S.slow.count + 1),
          ‖(additiveSlowWeight S.slow i : ℂ)‖ * (rProf' * (B / δ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hprof_le : ‖formalProfiles S x i‖ ≤ rProf' :=
          (norm_le_pi_norm (formalProfiles S x) i).trans hxP.le
        exact mul_le_mul hprof_le (hdir_bound i) (norm_nonneg _) hrProf'
    _ = sumSlowWeight S * rProf' * (B / δ) := by
        rw [← Finset.sum_mul, ← mul_assoc]
        rfl

private theorem analyticOnNhd_deriv_private {U : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (deriv f) U :=
  show AnalyticOnNhd ℂ (fun z => fderiv ℂ f z 1) U from
    (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_analyticOnNhd hf.fderiv

private theorem analyticOnNhd_iteratedDeriv_private {U : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k f) U
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
      rw [iteratedDeriv_succ]
      exact analyticOnNhd_deriv_private (analyticOnNhd_iteratedDeriv_private hf k)

private theorem norm_iteratedDeriv_le_of_closedBall {U : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {z₀ : ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hball : Metric.closedBall z₀ δ ⊆ U)
    (hM : ∀ z ∈ Metric.closedBall z₀ δ, ‖f z‖ ≤ M) (d : ℕ) :
    ‖iteratedDeriv d f z₀‖ ≤ M * ((d : ℝ) / δ) ^ d := by
  cases d with
  | zero =>
      have hcenter : z₀ ∈ Metric.closedBall z₀ δ := Metric.mem_closedBall_self hδ.le
      simpa [iteratedDeriv_zero] using hM z₀ hcenter
  | succ n =>
      let nr : ℝ := (n + 1 : ℕ)
      let ε : ℝ := δ / nr
      have hnr : 0 < nr := by dsimp [nr]; positivity
      have hε : 0 < ε := div_pos hδ hnr
      have hbound : ∀ k : ℕ, k ≤ n + 1 → ∀ z : ℂ,
          dist z z₀ ≤ δ - (k : ℝ) * ε →
          ‖iteratedDeriv k f z‖ ≤ M * (nr / δ) ^ k := by
        intro k
        induction k with
        | zero =>
            intro _ z hz
            have hz' : dist z z₀ ≤ δ := by simpa using hz
            simpa [iteratedDeriv_zero] using hM z (Metric.mem_closedBall.mpr hz')
        | succ k ih =>
            intro hk z hz
            have hk_le : k ≤ n + 1 := Nat.le_of_succ_le hk
            have hz' : dist z z₀ ≤ δ - ((k : ℝ) + 1) * ε := by
              simpa [Nat.cast_add, Nat.cast_one] using hz
            have hmove : ∀ w ∈ Metric.closedBall z ε,
                dist w z₀ ≤ δ - (k : ℝ) * ε := by
              intro w hw
              rw [Metric.mem_closedBall] at hw
              calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
                _ ≤ ε + (δ - ((k : ℝ) + 1) * ε) := add_le_add hw hz'
                _ = δ - (k : ℝ) * ε := by ring
            have hsub_U : Metric.closedBall z ε ⊆ U := by
              intro w hw
              apply hball
              rw [Metric.mem_closedBall]
              have hk_nonneg : 0 ≤ (k : ℝ) * ε := mul_nonneg (Nat.cast_nonneg k) hε.le
              linarith [hmove w hw]
            have hanal_k : AnalyticOnNhd ℂ (iteratedDeriv k f) U :=
              analyticOnNhd_iteratedDeriv_private hf k
            have hbound_k : ∀ w ∈ Metric.closedBall z ε,
                ‖iteratedDeriv k f w‖ ≤ M * (nr / δ) ^ k :=
              fun w hw => ih hk_le w (hmove w hw)
            have hderiv := norm_deriv_le_of_closedBall hanal_k hε hsub_U hbound_k
            have hrecip : ε⁻¹ = nr / δ := by
              dsimp [ε]
              field_simp [hδ.ne', hnr.ne']
            rw [iteratedDeriv_succ]
            calc ‖deriv (iteratedDeriv k f) z‖ ≤ (M * (nr / δ) ^ k) / ε := hderiv
              _ = M * (nr / δ) ^ (k + 1) := by
                rw [div_eq_mul_inv, hrecip, pow_succ]
                ring
      have hprod : ((n + 1 : ℕ) : ℝ) * ε = δ := mul_div_cancel₀ δ hnr.ne'
      have hcenter : dist z₀ z₀ ≤ δ - ((n + 1 : ℕ) : ℝ) * ε := by
        rw [dist_self, hprod, sub_self]
      exact hbound (n + 1) le_rfl z₀ hcenter

private theorem norm_additiveBFormalEntry_le_of_room (S : AdditiveBSpec)
    {rProf rState rParam δ B : ℝ} (hδ : 0 < δ)
    {c : AdditiveBFormalArray S} {kind : Bool} {μ : AdditiveFastIndex S} {j : ℕ} (d : ℕ)
    (hf : AnalyticOnNhd ℂ (c kind μ j) (formalRoom S rProf (rState + δ) rParam))
    (hB : ∀ y ∈ formalRoom S rProf (rState + δ) rParam, ‖c kind μ j y‖ ≤ B)
    {x : AdditiveBSlowArguments S} (hx : x ∈ formalRoom S rProf rState rParam) :
    ‖additiveBFormalEntry c ⟨kind, μ, d⟩ j x‖ ≤ B * ((d : ℝ) / δ) ^ d := by
  rcases hx with ⟨hxP, hxS, hxA⟩
  let u₀ : ℂ := formalState S x
  let L : ℂ → AdditiveBSlowArguments S := fun u => additiveBSlowState S x u
  let g : ℂ → ℂ := fun u => c kind μ j (L u)
  have hL_anal : ∀ u : ℂ, AnalyticAt ℂ L u := by
    intro u
    have hEq : L = fun u => x + (u - u₀) • Pi.single (stateCoordIndex S) (1 : ℂ) := by
      funext u'
      exact additiveBSlowState_eq_add_smul S x u'
    rw [hEq]
    let v : AdditiveBSlowArguments S := Pi.single (stateCoordIndex S) (1 : ℂ)
    have hsmul : AnalyticAt ℂ (fun w : ℂ => w • v) (u - u₀) :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v).analyticAt (u - u₀)
    have hsub : AnalyticAt ℂ (fun u' : ℂ => u' - u₀) u :=
      analyticAt_id.sub analyticAt_const
    exact analyticAt_const.add (AnalyticAt.comp (g := fun w : ℂ => w • v) hsmul hsub)
  have hL_mem : ∀ u ∈ Metric.closedBall u₀ δ,
      L u ∈ formalRoom S rProf (rState + δ) rParam := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    refine ⟨?_, ?_, ?_⟩
    · simpa [L, formalProfiles_additiveBSlowState] using hxP
    · dsimp [L]
      rw [formalState_additiveBSlowState]
      have htri : ‖u - (S.stateCenter : ℂ)‖ ≤ ‖u - u₀‖ + ‖u₀ - (S.stateCenter : ℂ)‖ := by
        have : u - (S.stateCenter : ℂ) = (u - u₀) + (u₀ - (S.stateCenter : ℂ)) := by ring
        rw [this]
        exact norm_add_le _ _
      linarith
    · simpa [L, formalParams_additiveBSlowState] using hxA
  have hg_anal : AnalyticOnNhd ℂ g (Metric.closedBall u₀ δ) := by
    intro u hu
    exact AnalyticAt.comp (g := c kind μ j) (f := L) (hf (L u) (hL_mem u hu)) (hL_anal u)
  have hg_bound : ∀ u ∈ Metric.closedBall u₀ δ, ‖g u‖ ≤ B :=
    fun u hu => hB (L u) (hL_mem u hu)
  exact norm_iteratedDeriv_le_of_closedBall hg_anal hδ Subset.rfl hg_bound d

/-! ## Section 4: Factored Majorant Recursion and Absorbed $\theta$-Sum Inequality -/

private def leftDeg (S : AdditiveBSpec) (μ : AdditiveFastIndex S) : ℕ :=
  ∑ i : Fin S.left.count, μ (Fin.castAdd S.right.count i)

private def rightDeg (S : AdditiveBSpec) (μ : AdditiveFastIndex S) : ℕ :=
  ∑ j : Fin S.right.count, μ (Fin.natAdd S.left.count j)

private def minSideDeg (S : AdditiveBSpec) (μ : AdditiveFastIndex S) : ℕ :=
  min (leftDeg S μ) (rightDeg S μ)

private def maxChargeWeight (S : AdditiveBSpec) : ℕ :=
  (∑ i : Fin S.left.count, S.left.weight i) + (∑ j : Fin S.right.count, S.right.weight j)

private def sumFastPower (S : AdditiveBSpec) : ℝ :=
  (∑ i : Fin S.left.count, |(S.leftPower i : ℝ)|) +
    (∑ j : Fin S.right.count, |(S.rightPower j : ℝ)|)

private lemma sumFastPower_nonneg (S : AdditiveBSpec) : 0 ≤ sumFastPower S :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma fastDegree_eq_left_add_right (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    additiveFastDegree μ = leftDeg S μ + rightDeg S μ := by
  simpa [additiveFastDegree, leftDeg, rightDeg] using
    (Fin.sum_univ_add (fun k => μ k))

private lemma leftDeg_add (S : AdditiveBSpec) (ν₁ ν₂ : AdditiveFastIndex S) :
    leftDeg S (ν₁ + ν₂) = leftDeg S ν₁ + leftDeg S ν₂ := by
  simp [leftDeg, Pi.add_apply, Finset.sum_add_distrib]

private lemma rightDeg_add (S : AdditiveBSpec) (ν₁ ν₂ : AdditiveFastIndex S) :
    rightDeg S (ν₁ + ν₂) = rightDeg S ν₁ + rightDeg S ν₂ := by
  simp [rightDeg, Pi.add_apply, Finset.sum_add_distrib]

private lemma leftDeg_mono (S : AdditiveBSpec) {ν μ : AdditiveFastIndex S} (h : ν ≤ μ) :
    leftDeg S ν ≤ leftDeg S μ :=
  Finset.sum_le_sum fun i _ => h (Fin.castAdd S.right.count i)

private lemma rightDeg_mono (S : AdditiveBSpec) {ν μ : AdditiveFastIndex S} (h : ν ≤ μ) :
    rightDeg S ν ≤ rightDeg S μ :=
  Finset.sum_le_sum fun j _ => h (Fin.natAdd S.left.count j)

private lemma minSideDeg_mono (S : AdditiveBSpec) {ν μ : AdditiveFastIndex S} (h : ν ≤ μ) :
    minSideDeg S ν ≤ minSideDeg S μ :=
  min_le_min (leftDeg_mono S h) (rightDeg_mono S h)

private lemma leftDeg_le_charge (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    leftDeg S μ ≤ additiveLeftCharge S μ := by
  dsimp [leftDeg, additiveLeftCharge]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw : 1 ≤ S.left.weight i := S.left.positive i
  nlinarith

private lemma rightDeg_le_charge (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    rightDeg S μ ≤ additiveRightCharge S μ := by
  dsimp [rightDeg, additiveRightCharge]
  refine Finset.sum_le_sum fun j _ => ?_
  have hw : 1 ≤ S.right.weight j := S.right.positive j
  nlinarith

private lemma charge_le_maxChargeWeight_mul_leftDeg (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    additiveLeftCharge S μ ≤ maxChargeWeight S * leftDeg S μ := by
  dsimp [additiveLeftCharge, leftDeg]
  calc ∑ i : Fin S.left.count, S.left.weight i * μ (Fin.castAdd S.right.count i)
      ≤ ∑ i : Fin S.left.count, maxChargeWeight S * μ (Fin.castAdd S.right.count i) := by
        refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
        have h1 : S.left.weight i ≤ ∑ i' : Fin S.left.count, S.left.weight i' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        dsimp [maxChargeWeight]
        omega
    _ = maxChargeWeight S * ∑ i : Fin S.left.count, μ (Fin.castAdd S.right.count i) := by
        rw [← Finset.mul_sum]

private lemma charge_le_maxChargeWeight_mul_rightDeg (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    additiveRightCharge S μ ≤ maxChargeWeight S * rightDeg S μ := by
  dsimp [additiveRightCharge, rightDeg]
  calc ∑ j : Fin S.right.count, S.right.weight j * μ (Fin.natAdd S.left.count j)
      ≤ ∑ j : Fin S.right.count, maxChargeWeight S * μ (Fin.natAdd S.left.count j) := by
        refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
        have h1 : S.right.weight j ≤ ∑ j' : Fin S.right.count, S.right.weight j' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        dsimp [maxChargeWeight]
        omega
    _ = maxChargeWeight S * ∑ j : Fin S.right.count, μ (Fin.natAdd S.left.count j) := by
        rw [← Finset.mul_sum]

private lemma pos_deg_of_balanced_pos_charge (S : AdditiveBSpec) {ν : AdditiveFastIndex S}
    (himb : additiveImbalance S ν = 0) (hpos : 0 < additiveLeftCharge S ν) :
    1 ≤ leftDeg S ν ∧ 1 ≤ rightDeg S ν := by
  have hrc : additiveRightCharge S ν = additiveLeftCharge S ν := by
    dsimp [additiveImbalance] at himb
    omega
  constructor
  · by_contra h0
    have hdeg0 : leftDeg S ν = 0 := by omega
    have hch := charge_le_maxChargeWeight_mul_leftDeg S ν
    rw [hdeg0, mul_zero] at hch
    omega
  · by_contra h0
    have hdeg0 : rightDeg S ν = 0 := by omega
    have hch := charge_le_maxChargeWeight_mul_rightDeg S ν
    rw [hdeg0, mul_zero, hrc] at hch
    omega

private lemma minSideDeg_drift_step (S : AdditiveBSpec) {ν₁ ν₂ : AdditiveFastIndex S}
    (himb : additiveImbalance S ν₂ = 0) (hpos : 0 < additiveLeftCharge S ν₂) :
    minSideDeg S ν₁ + 1 ≤ minSideDeg S (ν₁ + ν₂) := by
  obtain ⟨hL, hR⟩ := pos_deg_of_balanced_pos_charge S himb hpos
  dsimp [minSideDeg]
  rw [leftDeg_add, rightDeg_add]
  omega

private lemma abs_additiveFastPower_le (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    |(additiveFastPower S μ : ℝ)| ≤ sumFastPower S * (additiveFastDegree μ : ℝ) := by
  have hcast : (additiveFastPower S μ : ℝ) =
      (∑ i : Fin S.left.count, (S.leftPower i : ℝ) * (μ (Fin.castAdd S.right.count i) : ℝ)) +
      (∑ j : Fin S.right.count, (S.rightPower j : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ)) := by
    simp [additiveFastPower]
  rw [hcast]
  have hL : |∑ i : Fin S.left.count, (S.leftPower i : ℝ) * (μ (Fin.castAdd S.right.count i) : ℝ)| ≤
      (∑ i : Fin S.left.count, |(S.leftPower i : ℝ)|) * (additiveFastDegree μ : ℝ) := by
    calc |∑ i : Fin S.left.count, (S.leftPower i : ℝ) * (μ (Fin.castAdd S.right.count i) : ℝ)|
        ≤ ∑ i : Fin S.left.count, |(S.leftPower i : ℝ) * (μ (Fin.castAdd S.right.count i) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin S.left.count, |(S.leftPower i : ℝ)| * (additiveFastDegree μ : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hpos : |(μ (Fin.castAdd S.right.count i) : ℝ)| =
              (μ (Fin.castAdd S.right.count i) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, hpos]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hi_le : μ (Fin.castAdd S.right.count i) ≤ additiveFastDegree μ :=
            Finset.single_le_sum (fun m _ => Nat.zero_le (μ m))
              (Finset.mem_univ (Fin.castAdd S.right.count i))
          exact_mod_cast hi_le
      _ = (∑ i : Fin S.left.count, |(S.leftPower i : ℝ)|) * (additiveFastDegree μ : ℝ) := by
          rw [← Finset.sum_mul]
  have hR : |∑ j : Fin S.right.count, (S.rightPower j : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ)| ≤
      (∑ j : Fin S.right.count, |(S.rightPower j : ℝ)|) * (additiveFastDegree μ : ℝ) := by
    calc |∑ j : Fin S.right.count, (S.rightPower j : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ)|
        ≤ ∑ j : Fin S.right.count, |(S.rightPower j : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin S.right.count, |(S.rightPower j : ℝ)| * (additiveFastDegree μ : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hpos : |(μ (Fin.natAdd S.left.count j) : ℝ)| =
              (μ (Fin.natAdd S.left.count j) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, hpos]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hj_le : μ (Fin.natAdd S.left.count j) ≤ additiveFastDegree μ :=
            Finset.single_le_sum (fun m _ => Nat.zero_le (μ m))
              (Finset.mem_univ (Fin.natAdd S.left.count j))
          exact_mod_cast hj_le
      _ = (∑ j : Fin S.right.count, |(S.rightPower j : ℝ)|) * (additiveFastDegree μ : ℝ) := by
          rw [← Finset.sum_mul]
  calc |(∑ i : Fin S.left.count, (S.leftPower i : ℝ) * (μ (Fin.castAdd S.right.count i) : ℝ)) +
        (∑ j : Fin S.right.count, (S.rightPower j : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ))|
      ≤ |∑ i : Fin S.left.count, (S.leftPower i : ℝ) * (μ (Fin.castAdd S.right.count i) : ℝ)| +
        |∑ j : Fin S.right.count, (S.rightPower j : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ)| :=
        abs_add_le _ _
    _ ≤ (∑ i : Fin S.left.count, |(S.leftPower i : ℝ)|) * (additiveFastDegree μ : ℝ) +
        (∑ j : Fin S.right.count, |(S.rightPower j : ℝ)|) * (additiveFastDegree μ : ℝ) :=
        add_le_add hL hR
    _ = sumFastPower S * (additiveFastDegree μ : ℝ) := by
        dsimp [sumFastPower]; ring

private lemma fastDegree_le_imbalance_of_minSideDeg (S : AdditiveBSpec) {K : ℕ}
    {μ : AdditiveFastIndex S} (hK : minSideDeg S μ ≤ K) (himb : additiveImbalance S μ ≠ 0) :
    (additiveFastDegree μ : ℝ) ≤
      2 * (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) * |(additiveImbalance S μ : ℝ)| := by
  have himb_one : (1 : ℝ) ≤ |(additiveImbalance S μ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |additiveImbalance S μ| := Int.one_le_abs himb
    exact_mod_cast h1
  have hdeg_split : (additiveFastDegree μ : ℝ) = (leftDeg S μ : ℝ) + (rightDeg S μ : ℝ) := by
    exact_mod_cast fastDegree_eq_left_add_right S μ
  have hLa : (leftDeg S μ : ℝ) ≤ (additiveLeftCharge S μ : ℝ) := by
    exact_mod_cast leftDeg_le_charge S μ
  have hRb : (rightDeg S μ : ℝ) ≤ (additiveRightCharge S μ : ℝ) := by
    exact_mod_cast rightDeg_le_charge S μ
  have haL : (additiveLeftCharge S μ : ℝ) ≤ (maxChargeWeight S : ℝ) * (leftDeg S μ : ℝ) := by
    exact_mod_cast charge_le_maxChargeWeight_mul_leftDeg S μ
  have hbR : (additiveRightCharge S μ : ℝ) ≤ (maxChargeWeight S : ℝ) * (rightDeg S μ : ℝ) := by
    exact_mod_cast charge_le_maxChargeWeight_mul_rightDeg S μ
  have hba_abs : (additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ) ≤
      |(additiveImbalance S μ : ℝ)| := by
    dsimp [additiveImbalance]
    exact_mod_cast le_abs_self ((additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ))
  have hab_abs : (additiveLeftCharge S μ : ℝ) - (additiveRightCharge S μ : ℝ) ≤
      |(additiveImbalance S μ : ℝ)| := by
    dsimp [additiveImbalance]
    have hneg : (additiveLeftCharge S μ : ℝ) - (additiveRightCharge S μ : ℝ) =
        -((additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ)) := by ring
    exact_mod_cast hneg ▸ neg_le_abs _
  have hw0 : (0 : ℝ) ≤ (maxChargeWeight S : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hM_ge : (maxChargeWeight S + 1 : ℝ) * (K : ℝ) ≤
      (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hM_one : (1 : ℝ) ≤ (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) := by
    nlinarith
  have hM_imb : (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) + |(additiveImbalance S μ : ℝ)| ≤
      2 * (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) * |(additiveImbalance S μ : ℝ)| := by
    nlinarith
  have hmin : leftDeg S μ ≤ K ∨ rightDeg S μ ≤ K := by
    dsimp [minSideDeg] at hK
    omega
  rw [hdeg_split]
  rcases hmin with hLK | hRK
  · have hLk : (leftDeg S μ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hLK
    have ha_k : (additiveLeftCharge S μ : ℝ) ≤ (maxChargeWeight S : ℝ) * (K : ℝ) :=
      haL.trans (mul_le_mul_of_nonneg_left hLk hw0)
    have hLa_sum : (leftDeg S μ : ℝ) + (additiveLeftCharge S μ : ℝ) ≤
        (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) := by
      calc (leftDeg S μ : ℝ) + (additiveLeftCharge S μ : ℝ)
          ≤ (K : ℝ) + (maxChargeWeight S : ℝ) * (K : ℝ) := add_le_add hLk ha_k
        _ = (maxChargeWeight S + 1 : ℝ) * (K : ℝ) := by ring
        _ ≤ (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) := hM_ge
    linarith
  · have hRk : (rightDeg S μ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hRK
    have hb_k : (additiveRightCharge S μ : ℝ) ≤ (maxChargeWeight S : ℝ) * (K : ℝ) :=
      hbR.trans (mul_le_mul_of_nonneg_left hRk hw0)
    have hRb_sum : (rightDeg S μ : ℝ) + (additiveRightCharge S μ : ℝ) ≤
        (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) := by
      calc (rightDeg S μ : ℝ) + (additiveRightCharge S μ : ℝ)
          ≤ (K : ℝ) + (maxChargeWeight S : ℝ) * (K : ℝ) := add_le_add hRk hb_k
        _ = (maxChargeWeight S + 1 : ℝ) * (K : ℝ) := by ring
        _ ≤ (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) := hM_ge
    linarith

private lemma fastPower_le_imbalance_of_minSideDeg (S : AdditiveBSpec) {K : ℕ}
    {μ : AdditiveFastIndex S} (hK : minSideDeg S μ ≤ K) (himb : additiveImbalance S μ ≠ 0) :
    |(additiveFastPower S μ : ℝ)| ≤
      2 * sumFastPower S * (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) *
        |(additiveImbalance S μ : ℝ)| := by
  calc |(additiveFastPower S μ : ℝ)|
      ≤ sumFastPower S * (additiveFastDegree μ : ℝ) := abs_additiveFastPower_le S μ
    _ ≤ sumFastPower S *
        (2 * (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) * |(additiveImbalance S μ : ℝ)|) :=
      mul_le_mul_of_nonneg_left
        (fastDegree_le_imbalance_of_minSideDeg S hK himb) (sumFastPower_nonneg S)
    _ = 2 * sumFastPower S * (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) *
        |(additiveImbalance S μ : ℝ)| := by ring

/-! ### Weighted polynomial majorization (`PolyWeightedLe` and `MvPolyWeightedLe`) -/

private def realSlowPolynomial (b : ℕ → ℝ) (j : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (j + 1), Polynomial.C (b i) * Polynomial.X ^ i

private lemma realSlowPolynomial_coeff (b : ℕ → ℝ) (J i : ℕ) :
    (realSlowPolynomial b J).coeff i = if i ≤ J then b i else 0 := by
  by_cases hi : i ≤ J
  · simp [realSlowPolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Finset.sum_ite_eq, Finset.mem_range, hi]
  · simp [realSlowPolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Finset.sum_ite_eq, Finset.mem_range, hi]

private lemma formalSlowPolynomial_coeff (c : ℕ → ℂ) (J i : ℕ) :
    (formalSlowPolynomial c J).coeff i = if i ≤ J then c i else 0 := by
  by_cases hi : i ≤ J
  · simp [formalSlowPolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Finset.sum_ite_eq, Finset.mem_range, hi]
  · simp [formalSlowPolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Finset.sum_ite_eq, Finset.mem_range, hi]

private def PolyWeightedLe (A : ℝ) (J : ℕ) (P : Polynomial ℂ) (P' : Polynomial ℝ) : Prop :=
  (∀ i, 0 ≤ P'.coeff i) ∧ (∀ i ≤ J, ‖P.coeff i‖ ≤ A ^ i * P'.coeff i)

private def MvPolyWeightedLe (A : ℝ) (J : ℕ) {n : ℕ}
    (Φ : MvPolynomial (Fin n) (Polynomial ℂ))
    (Φ' : MvPolynomial (Fin n) (Polynomial ℝ)) : Prop :=
  ∀ m, PolyWeightedLe A J (Φ.coeff m) (Φ'.coeff m)

private lemma polyWeightedLe_zero (A : ℝ) (J : ℕ) :
    PolyWeightedLe A J 0 0 :=
  ⟨fun _ => le_rfl, fun _ _ => by simp⟩

private lemma polyWeightedLe_C (A : ℝ) (J : ℕ) {c : ℂ} {c' : ℝ}
    (hc0 : 0 ≤ c') (hc : ‖c‖ ≤ c') :
    PolyWeightedLe A J (Polynomial.C c) (Polynomial.C c') := by
  refine ⟨fun i => ?_, fun i _ => ?_⟩
  · by_cases hi : i = 0
    · subst hi; simpa using hc0
    · simp [Polynomial.coeff_C_of_ne_zero hi]
  · by_cases hi : i = 0
    · subst hi; simpa using hc
    · simp [Polynomial.coeff_C_of_ne_zero hi]

private lemma polyWeightedLe_add {A : ℝ} {J : ℕ} {P Q : Polynomial ℂ} {P' Q' : Polynomial ℝ}
    (hP : PolyWeightedLe A J P P') (hQ : PolyWeightedLe A J Q Q') :
    PolyWeightedLe A J (P + Q) (P' + Q') := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_add]
    exact add_nonneg (hP.1 i) (hQ.1 i)
  · rw [Polynomial.coeff_add, Polynomial.coeff_add, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hP.2 i hi) (hQ.2 i hi))

private lemma polyWeightedLe_mul {A : ℝ} (hA : 0 ≤ A) {J : ℕ}
    {P Q : Polynomial ℂ} {P' Q' : Polynomial ℝ}
    (hP : PolyWeightedLe A J P P') (hQ : PolyWeightedLe A J Q Q') :
    PolyWeightedLe A J (P * Q) (P' * Q') := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hP.1 p.1) (hQ.1 p.2)
  · rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hp_eq : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
    have hp1 : p.1 ≤ J := by omega
    have hp2 : p.2 ≤ J := by omega
    rw [norm_mul, ← hp_eq, pow_add]
    calc ‖P.coeff p.1‖ * ‖Q.coeff p.2‖
        ≤ (A ^ p.1 * P'.coeff p.1) * (A ^ p.2 * Q'.coeff p.2) :=
          mul_le_mul (hP.2 p.1 hp1) (hQ.2 p.2 hp2) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hA _) (hP.1 p.1))
      _ = A ^ p.1 * A ^ p.2 * (P'.coeff p.1 * Q'.coeff p.2) := by ring

private lemma polyWeightedLe_sum {ι : Type*} {A : ℝ} {J : ℕ} (s : Finset ι)
    {P : ι → Polynomial ℂ} {P' : ι → Polynomial ℝ}
    (h : ∀ k ∈ s, PolyWeightedLe A J (P k) (P' k)) :
    PolyWeightedLe A J (∑ k ∈ s, P k) (∑ k ∈ s, P' k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyWeightedLe_zero A J
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact polyWeightedLe_add (h a (Finset.mem_insert_self a s))
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma polyWeightedLe_formalSlowPolynomial {A : ℝ} {J j : ℕ} (_hj : j ≤ J)
    {c : ℕ → ℂ} {b : ℕ → ℝ} (hb0 : ∀ i ≤ j, 0 ≤ b i)
    (hcb : ∀ i ≤ j, ‖c i‖ ≤ A ^ i * b i) :
    PolyWeightedLe A J (formalSlowPolynomial c j) (realSlowPolynomial b j) := by
  refine ⟨fun i => ?_, fun i _ => ?_⟩
  · rw [realSlowPolynomial_coeff]
    split_ifs with hi
    · exact hb0 i hi
    · exact le_rfl
  · rw [formalSlowPolynomial_coeff, realSlowPolynomial_coeff]
    split_ifs with hi
    · exact hcb i hi
    · simp

private lemma mvPolyWeightedLe_zero (A : ℝ) (J : ℕ) {n : ℕ} :
    MvPolyWeightedLe A J (0 : MvPolynomial (Fin n) (Polynomial ℂ)) 0 :=
  fun _ => polyWeightedLe_zero A J

private lemma mvPolyWeightedLe_C {A : ℝ} {J : ℕ} {n : ℕ}
    {P : Polynomial ℂ} {P' : Polynomial ℝ} (hP : PolyWeightedLe A J P P') :
    MvPolyWeightedLe (n := n) A J (MvPolynomial.C P) (MvPolynomial.C P') := by
  classical
  intro m
  by_cases hm : m = 0
  · subst hm
    simpa [MvPolynomial.coeff_C] using hP
  · simpa [MvPolynomial.coeff_C, Ne.symm hm] using polyWeightedLe_zero A J

private lemma mvPolyWeightedLe_monomial {A : ℝ} {J : ℕ} {n : ℕ} (m₀ : Fin n →₀ ℕ)
    {P : Polynomial ℂ} {P' : Polynomial ℝ} (hP : PolyWeightedLe A J P P') :
    MvPolyWeightedLe A J (MvPolynomial.monomial m₀ P) (MvPolynomial.monomial m₀ P') := by
  classical
  intro m
  by_cases hm : m = m₀
  · subst hm
    simpa [MvPolynomial.coeff_monomial] using hP
  · simpa [MvPolynomial.coeff_monomial, Ne.symm hm] using polyWeightedLe_zero A J

private lemma mvPolyWeightedLe_add {A : ℝ} {J : ℕ} {n : ℕ}
    {Φ Ψ : MvPolynomial (Fin n) (Polynomial ℂ)}
    {Φ' Ψ' : MvPolynomial (Fin n) (Polynomial ℝ)}
    (hΦ : MvPolyWeightedLe A J Φ Φ') (hΨ : MvPolyWeightedLe A J Ψ Ψ') :
    MvPolyWeightedLe A J (Φ + Ψ) (Φ' + Ψ') :=
  fun m => polyWeightedLe_add (hΦ m) (hΨ m)

private lemma mvPolyWeightedLe_mul {A : ℝ} (hA : 0 ≤ A) {J : ℕ} {n : ℕ}
    {Φ Ψ : MvPolynomial (Fin n) (Polynomial ℂ)}
    {Φ' Ψ' : MvPolynomial (Fin n) (Polynomial ℝ)}
    (hΦ : MvPolyWeightedLe A J Φ Φ') (hΨ : MvPolyWeightedLe A J Ψ Ψ') :
    MvPolyWeightedLe A J (Φ * Ψ) (Φ' * Ψ') := by
  classical
  intro m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  exact polyWeightedLe_sum (Finset.antidiagonal m) fun p _ =>
    polyWeightedLe_mul hA (hΦ p.1) (hΨ p.2)

private lemma mvPolyWeightedLe_pow {A : ℝ} (hA : 0 ≤ A) {J : ℕ} {n : ℕ}
    {Φ : MvPolynomial (Fin n) (Polynomial ℂ)}
    {Φ' : MvPolynomial (Fin n) (Polynomial ℝ)}
    (hΦ : MvPolyWeightedLe A J Φ Φ') :
    ∀ k : ℕ, MvPolyWeightedLe A J (Φ ^ k) (Φ' ^ k)
  | 0 => by
      rw [pow_zero, pow_zero, ← MvPolynomial.C_1, ← Polynomial.C_1]
      exact mvPolyWeightedLe_C (n := n) (polyWeightedLe_C A J zero_le_one (by simp))
  | k + 1 => by
      simpa only [pow_succ] using mvPolyWeightedLe_mul hA (mvPolyWeightedLe_pow hA hΦ k) hΦ

private lemma mvPolyWeightedLe_sum {ι : Type*} {A : ℝ} {J : ℕ} {n : ℕ} (s : Finset ι)
    {Φ : ι → MvPolynomial (Fin n) (Polynomial ℂ)}
    {Φ' : ι → MvPolynomial (Fin n) (Polynomial ℝ)}
    (h : ∀ k ∈ s, MvPolyWeightedLe A J (Φ k) (Φ' k)) :
    MvPolyWeightedLe A J (∑ k ∈ s, Φ k) (∑ k ∈ s, Φ' k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyWeightedLe_zero A J
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact mvPolyWeightedLe_add (h a (Finset.mem_insert_self a s))
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma mvPolyWeightedLe_ringFastPolynomial {A : ℝ} {J : ℕ} {n : ℕ} (N : ℕ)
    {c : (Fin n → ℕ) → Polynomial ℂ} {b : (Fin n → ℕ) → Polynomial ℝ}
    (h : ∀ ν, additiveFastDegree ν ≤ N → PolyWeightedLe A J (c ν) (b ν)) :
    MvPolyWeightedLe A J (ringFastPolynomial N c) (ringFastPolynomial N b) := by
  let S_fin : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  dsimp [ringFastPolynomial]
  refine mvPolyWeightedLe_sum S_fin fun μ hμ => ?_
  have hdeg : additiveFastDegree (fun i => (μ i).val) ≤ N := by
    simpa [S_fin, additiveFastDegree] using hμ
  exact mvPolyWeightedLe_monomial _ (h _ hdeg)

/-! ### Definition and unfolding of the $J$-independent majorant array `formalMajorantCoeffs` -/

private def formalCompMajorant (S : AdditiveBSpec) (b : AdditiveFastIndex S → ℕ → ℝ)
    (μ : AdditiveFastIndex S) (j : ℕ) : ℝ :=
  (ringCompositionCoefficient (fun α => Polynomial.C (residualFieldMajorant S α))
    (fun ν => realSlowPolynomial (b ν) j) μ).coeff j

private def formalDriftMajorant (S : AdditiveBSpec) (b bc : AdditiveFastIndex S → ℕ → ℝ)
    (μ : AdditiveFastIndex S) (j : ℕ) : ℝ :=
  (ringConvolutionCoefficient (fun ν => realSlowPolynomial (b ν) j)
    (fun ν => realSlowPolynomial (bc ν) j) μ).coeff j

private def stateCauchyFactor (S : AdditiveBSpec) (K : ℕ) : ℝ :=
  4 * (K + 1 : ℝ) / S.stateRadius

private def slowEulerFactor (S : AdditiveBSpec) (K : ℕ) : ℝ :=
  2 * (4 * sumSlowWeight S + 1 +
    2 * sumFastPower S * (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ))

private lemma stateCauchyFactor_pos (S : AdditiveBSpec) (K : ℕ) :
    0 < stateCauchyFactor S K := by
  have hr := S.stateRadius_positive
  dsimp [stateCauchyFactor]
  positivity

private lemma slowEulerFactor_pos (S : AdditiveBSpec) (K : ℕ) :
    0 < slowEulerFactor S K := by
  have hw := sumSlowWeight_nonneg S
  have hp := sumFastPower_nonneg S
  dsimp [slowEulerFactor]
  positivity

private def formalMajorantNext (S : AdditiveBSpec) (K : ℕ)
    (b : Bool → AdditiveFastIndex S → ℕ → ℝ) (kind : Bool)
    (μ : AdditiveFastIndex S) (j : ℕ) : ℝ :=
  if kind then
    (if additiveImbalance S μ = 0 then 0 else
      (2 / |(additiveImbalance S μ : ℝ)|) *
        (formalCompMajorant S (b true) μ j +
          stateCauchyFactor S K * formalDriftMajorant S (b true) (b false) μ j) +
      (if j = 0 then 0 else slowEulerFactor S K * b true μ (j - 1)))
  else
    (if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
      formalCompMajorant S (b true) μ j else 0)

private def formalMajorantStep (S : AdditiveBSpec) (K j N : ℕ)
    (b : Bool → AdditiveFastIndex S → ℕ → ℝ) :
    Bool → AdditiveFastIndex S → ℕ → ℝ :=
  fun kind μ i => if i = j ∧ additiveFastDegree μ = N then formalMajorantNext S K b kind μ j
    else b kind μ i

private def formalMajorantInner (S : AdditiveBSpec) (K j : ℕ)
    (b : Bool → AdditiveFastIndex S → ℕ → ℝ) :
    ℕ → Bool → AdditiveFastIndex S → ℕ → ℝ
  | 0 => b
  | N + 1 => formalMajorantStep S K j N (formalMajorantInner S K j b N)

private def formalMajorantOuter (S : AdditiveBSpec) (K : ℕ) :
    ℕ → Bool → AdditiveFastIndex S → ℕ → ℝ
  | 0 => 0
  | j + 1 => fun kind μ i =>
      formalMajorantInner S K j (formalMajorantOuter S K j)
        (additiveFastDegree μ + 1) kind μ i

private def formalMajorantCoeffs (S : AdditiveBSpec) (K : ℕ) :
    Bool → AdditiveFastIndex S → ℕ → ℝ :=
  fun kind μ j => formalMajorantOuter S K (j + 1) kind μ j

private lemma formalMajorantInner_ne_order (S : AdditiveBSpec) (K j : ℕ)
    (b : Bool → AdditiveFastIndex S → ℕ → ℝ) :
    ∀ N kind μ i, i ≠ j → formalMajorantInner S K j b N kind μ i = b kind μ i
  | 0, _, _, _, _ => rfl
  | N + 1, kind, μ, i, hi => by
      simp [formalMajorantInner, formalMajorantStep, hi,
        formalMajorantInner_ne_order S K j b N kind μ i hi]

private lemma formalMajorantInner_gt_deg (S : AdditiveBSpec) (K j : ℕ)
    (b : Bool → AdditiveFastIndex S → ℕ → ℝ) :
    ∀ N kind μ i, N ≤ additiveFastDegree μ →
      formalMajorantInner S K j b N kind μ i = b kind μ i
  | 0, _, _, _, _ => rfl
  | N + 1, kind, μ, i, hN => by
      have hne : additiveFastDegree μ ≠ N := by omega
      simp [formalMajorantInner, formalMajorantStep, hne,
        formalMajorantInner_gt_deg S K j b N kind μ i (by omega)]

private lemma formalMajorantInner_le_deg (S : AdditiveBSpec) (K j : ℕ)
    (b : Bool → AdditiveFastIndex S → ℕ → ℝ) :
    ∀ N kind μ, additiveFastDegree μ < N →
      formalMajorantInner S K j b N kind μ j =
        formalMajorantNext S K (formalMajorantInner S K j b (additiveFastDegree μ)) kind μ j
  | 0, _, _, h => by omega
  | N + 1, kind, μ, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · have hne : additiveFastDegree μ ≠ N := by omega
        simp [formalMajorantInner, formalMajorantStep, hne,
          formalMajorantInner_le_deg S K j b N kind μ hlt]
      · simp [formalMajorantInner, formalMajorantStep, heq]

private lemma formalMajorantOuter_gt_order (S : AdditiveBSpec) (K : ℕ) :
    ∀ J kind μ i, J ≤ i → formalMajorantOuter S K J kind μ i = 0
  | 0, _, _, _, _ => rfl
  | J + 1, kind, μ, i, hJ => by
      have hne : i ≠ J := by omega
      simp [formalMajorantOuter, formalMajorantInner_ne_order _ _ _ _ _ _ _ _ hne,
        formalMajorantOuter_gt_order S K J kind μ i (by omega)]

private lemma formalMajorantOuter_le_order (S : AdditiveBSpec) (K : ℕ) :
    ∀ J kind μ i, i < J →
      formalMajorantOuter S K J kind μ i = formalMajorantCoeffs S K kind μ i
  | 0, _, _, _, h => by omega
  | J + 1, kind, μ, i, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · have hne : i ≠ J := by omega
        simp [formalMajorantOuter, formalMajorantInner_ne_order _ _ _ _ _ _ _ _ hne,
          formalMajorantOuter_le_order S K J kind μ i hlt]
      · rfl

private lemma formalMajorantInner_outer_eq (S : AdditiveBSpec) (K j N : ℕ)
    (kind : Bool) (μ : AdditiveFastIndex S) (i : ℕ)
    (h : i < j ∨ (i = j ∧ additiveFastDegree μ < N)) :
    formalMajorantInner S K j (formalMajorantOuter S K j) N kind μ i =
      formalMajorantCoeffs S K kind μ i := by
  rcases h with hlt | ⟨rfl, hdeg⟩
  · rw [formalMajorantInner_ne_order _ _ _ _ _ _ _ _ (ne_of_lt hlt)]
    exact formalMajorantOuter_le_order S K j kind μ i hlt
  · rw [formalMajorantInner_le_deg S K i (formalMajorantOuter S K i) N kind μ hdeg]
    dsimp [formalMajorantCoeffs, formalMajorantOuter]
    rw [formalMajorantInner_le_deg S K i (formalMajorantOuter S K i)
      (additiveFastDegree μ + 1) kind μ (Nat.lt_succ_self _)]

private lemma formalMajorantCoeffs_support_private (S : AdditiveBSpec) (K : ℕ)
    (kind : Bool) (μ : AdditiveFastIndex S) (j : ℕ) :
    (kind = true → additiveImbalance S μ = 0 → formalMajorantCoeffs S K kind μ j = 0) ∧
    (kind = false → ¬(additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ) →
      formalMajorantCoeffs S K kind μ j = 0) := by
  dsimp [formalMajorantCoeffs, formalMajorantOuter]
  rw [formalMajorantInner_le_deg S K j (formalMajorantOuter S K j)
    (additiveFastDegree μ + 1) kind μ (Nat.lt_succ_self _)]
  constructor
  · rintro rfl himb
    simp [formalMajorantNext, himb]
  · rintro rfl hcond
    simp [formalMajorantNext, hcond]

private lemma formalMajorantCoeffs_zero (S : AdditiveBSpec) (K : ℕ)
    (kind : Bool) (j : ℕ) :
    formalMajorantCoeffs S K kind 0 j = 0 := by
  have himb0 : additiveImbalance S 0 = 0 := by
    simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
  have hch0 : additiveLeftCharge S 0 = 0 := by
    simp [additiveLeftCharge]
  cases kind
  · exact (formalMajorantCoeffs_support_private S K false 0 j).2 rfl (by omega)
  · exact (formalMajorantCoeffs_support_private S K true 0 j).1 rfl himb0

private lemma formalMajorantInner_outer_zero (S : AdditiveBSpec) (K j N : ℕ)
    (kind : Bool) (i : ℕ) :
    formalMajorantInner S K j (formalMajorantOuter S K j) N kind 0 i = 0 := by
  by_cases hi : i = j
  · subst hi
    cases N with
    | zero => exact formalMajorantOuter_gt_order S K i kind 0 i le_rfl
    | succ m =>
        have hdeg : additiveFastDegree (0 : AdditiveFastIndex S) < m + 1 := by
          simp [additiveFastDegree]
        rw [formalMajorantInner_outer_eq S K i (m + 1) kind 0 i (Or.inr ⟨rfl, hdeg⟩)]
        exact formalMajorantCoeffs_zero S K kind i
  · rw [formalMajorantInner_ne_order _ _ _ _ _ _ _ _ hi]
    by_cases hlt : i < j
    · rw [formalMajorantOuter_le_order S K j kind 0 i hlt]
      exact formalMajorantCoeffs_zero S K kind i
    · exact formalMajorantOuter_gt_order S K j kind 0 i (by omega)

private lemma residualFieldMajorant_zero_of_pure (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ)
    (hα : ∀ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i) = 0) :
    residualFieldMajorant S α = 0 := by
  simp [residualFieldMajorant, hα]

private theorem formalMajorantCoeffs_eq_next (S : AdditiveBSpec) (K : ℕ)
    (kind : Bool) (μ : AdditiveFastIndex S) (j : ℕ) :
    formalMajorantCoeffs S K kind μ j =
      formalMajorantNext S K (formalMajorantCoeffs S K) kind μ j := by
  let c₀ := formalMajorantInner S K j (formalMajorantOuter S K j) (additiveFastDegree μ)
  have hunfold : formalMajorantCoeffs S K kind μ j =
      formalMajorantNext S K c₀ kind μ j := by
    dsimp [formalMajorantCoeffs, formalMajorantOuter]
    exact formalMajorantInner_le_deg S K j (formalMajorantOuter S K j)
      (additiveFastDegree μ + 1) kind μ (Nat.lt_succ_self _)
  rw [hunfold]
  have hcomp : formalCompMajorant S (c₀ true) μ j =
      formalCompMajorant S (formalMajorantCoeffs S K true) μ j := by
    dsimp [formalCompMajorant]
    apply congrArg (fun P : Polynomial ℝ => P.coeff j)
    refine ringCompositionCoefficient_congr_lt _ _ _ μ ?_ ?_ ?_ ?_
    · intro α hα
      rw [residualFieldMajorant_zero_of_pure S α hα, Polynomial.C_0]
    · simp [realSlowPolynomial, c₀, formalMajorantInner_outer_zero]
    · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
    · intro ν hν
      dsimp only [realSlowPolynomial]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdeg : additiveFastDegree ν < additiveFastDegree μ :=
        Finset.sum_lt_sum (fun k _ => hν.le k)
          (Function.ne_iff.mp hν.ne |> fun ⟨k, hk⟩ =>
            ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hν.le k) hk⟩)
      have hcond : i < j ∨ (i = j ∧ additiveFastDegree ν < additiveFastDegree μ) := by
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact Or.inl hlt
        · exact Or.inr ⟨rfl, hdeg⟩
      dsimp only [c₀]
      rw [formalMajorantInner_outer_eq S K j (additiveFastDegree μ) true ν i hcond]
  have hdrift : formalDriftMajorant S (c₀ true) (c₀ false) μ j =
      formalDriftMajorant S (formalMajorantCoeffs S K true)
        (formalMajorantCoeffs S K false) μ j := by
    dsimp [formalDriftMajorant]
    apply congrArg (fun P : Polynomial ℝ => P.coeff j)
    refine ringConvolutionCoefficient_congr_lt _ _ _ _ μ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [realSlowPolynomial, c₀, formalMajorantInner_outer_zero]
    · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
    · simp [realSlowPolynomial, c₀, formalMajorantInner_outer_zero]
    · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
    · intro ν hν
      dsimp only [realSlowPolynomial]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdeg : additiveFastDegree ν < additiveFastDegree μ :=
        Finset.sum_lt_sum (fun k _ => hν.le k)
          (Function.ne_iff.mp hν.ne |> fun ⟨k, hk⟩ =>
            ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hν.le k) hk⟩)
      have hcond : i < j ∨ (i = j ∧ additiveFastDegree ν < additiveFastDegree μ) := by
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact Or.inl hlt
        · exact Or.inr ⟨rfl, hdeg⟩
      dsimp only [c₀]
      rw [formalMajorantInner_outer_eq S K j (additiveFastDegree μ) true ν i hcond]
    · intro ν hν
      dsimp only [realSlowPolynomial]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdeg : additiveFastDegree ν < additiveFastDegree μ :=
        Finset.sum_lt_sum (fun k _ => hν.le k)
          (Function.ne_iff.mp hν.ne |> fun ⟨k, hk⟩ =>
            ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hν.le k) hk⟩)
      have hcond : i < j ∨ (i = j ∧ additiveFastDegree ν < additiveFastDegree μ) := by
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact Or.inl hlt
        · exact Or.inr ⟨rfl, hdeg⟩
      dsimp only [c₀]
      rw [formalMajorantInner_outer_eq S K j (additiveFastDegree μ) false ν i hcond]
  have heuler : (if j = 0 then 0 else slowEulerFactor S K * c₀ true μ (j - 1)) =
      (if j = 0 then 0 else slowEulerFactor S K * formalMajorantCoeffs S K true μ (j - 1)) := by
    split_ifs with hj
    · rfl
    · have hlt : j - 1 < j := Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos
      dsimp only [c₀]
      rw [formalMajorantInner_outer_eq S K j (additiveFastDegree μ) true μ (j - 1) (Or.inl hlt)]
  dsimp [formalMajorantNext]
  rw [hcomp, hdrift, heuler]

/-! ### Cauchy majorization theorem: `‖residualFormalCoeffs‖ ≤ (J + 1) ^ j * formalMajorantCoeffs` -/

private def ρ_prof (S : AdditiveBSpec) (j J : ℕ) : ℝ :=
  min S.profileRadius (1 / 2) * (1 / 2 + ((J + 1 : ℝ) - (j : ℝ)) / (4 * (J + 1 : ℝ)))

private def δ_prof (S : AdditiveBSpec) (J : ℕ) : ℝ :=
  min S.profileRadius (1 / 2) / (4 * (J + 1 : ℝ))

private def R_state (S : AdditiveBSpec) (K k : ℕ) : ℝ :=
  S.stateRadius / 4 + (S.stateRadius / 4) * ((K + 1 : ℝ) - (k : ℝ)) / (K + 1 : ℝ)

private def δ_state (S : AdditiveBSpec) (K : ℕ) : ℝ :=
  S.stateRadius / (4 * (K + 1 : ℝ))

private lemma δ_prof_pos (S : AdditiveBSpec) (J : ℕ) : 0 < δ_prof S J := by
  have hp := S.profileRadius_positive
  dsimp [δ_prof]
  positivity

private lemma δ_state_pos (S : AdditiveBSpec) (K : ℕ) : 0 < δ_state S K := by
  have hs := S.stateRadius_positive
  dsimp [δ_state]
  positivity

private lemma ρ_prof_bounds (S : AdditiveBSpec) {j J : ℕ} (hj : j ≤ J) :
    min S.profileRadius (1 / 2) / 2 ≤ ρ_prof S j J ∧
    ρ_prof S j J ≤ min S.profileRadius (1 / 2) := by
  have hp : 0 < min S.profileRadius (1 / 2) := lt_min S.profileRadius_positive (by norm_num)
  have hj' : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj
  have hJ : (0 : ℝ) < (J + 1 : ℝ) := by positivity
  constructor
  · dsimp [ρ_prof]
    have hfrac : 0 ≤ ((J + 1 : ℝ) - (j : ℝ)) / (4 * (J + 1 : ℝ)) := by
      refine div_nonneg ?_ (by positivity)
      linarith
    nlinarith
  · dsimp [ρ_prof]
    have hfrac : ((J + 1 : ℝ) - (j : ℝ)) / (4 * (J + 1 : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    nlinarith

private lemma ρ_prof_anti (S : AdditiveBSpec) (J : ℕ) {i j : ℕ} (hij : i ≤ j) :
    ρ_prof S j J ≤ ρ_prof S i J := by
  have hp : 0 ≤ min S.profileRadius (1 / 2) := (lt_min S.profileRadius_positive (by norm_num)).le
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  dsimp [ρ_prof]
  refine mul_le_mul_of_nonneg_left ?_ hp
  have h1 : (J + 1 : ℝ) - (j : ℝ) ≤ (J + 1 : ℝ) - (i : ℝ) := by linarith
  linarith [div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * (J + 1 : ℝ))]

private lemma ρ_prof_step (S : AdditiveBSpec) (J : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ρ_prof S j J + δ_prof S J = ρ_prof S (j - 1) J := by
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj, Nat.cast_one]
  dsimp [ρ_prof, δ_prof]
  rw [hcast]
  ring

private lemma R_state_bounds (S : AdditiveBSpec) {K k : ℕ} (hk : k ≤ K) :
    S.stateRadius / 4 ≤ R_state S K k ∧ R_state S K k ≤ S.stateRadius / 2 := by
  have hs := S.stateRadius_positive
  have hk' : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
  constructor
  · dsimp [R_state]
    have hfrac : 0 ≤ (S.stateRadius / 4) * ((K + 1 : ℝ) - (k : ℝ)) / (K + 1 : ℝ) := by
      refine div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    linarith
  · dsimp [R_state]
    have hfrac : (S.stateRadius / 4) * ((K + 1 : ℝ) - (k : ℝ)) / (K + 1 : ℝ) ≤
        S.stateRadius / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

private lemma R_state_anti (S : AdditiveBSpec) (K : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    R_state S K k₂ ≤ R_state S K k₁ := by
  have hs := S.stateRadius_positive
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  dsimp [R_state]
  have h1 : (S.stateRadius / 4) * ((K + 1 : ℝ) - (k₂ : ℝ)) ≤
      (S.stateRadius / 4) * ((K + 1 : ℝ) - (k₁ : ℝ)) := by nlinarith
  linarith [div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (K + 1 : ℝ))]

private lemma R_state_step (S : AdditiveBSpec) (K : ℕ) {k₁ k₂ : ℕ} (hk : k₁ + 1 ≤ k₂) :
    R_state S K k₂ + δ_state S K ≤ R_state S K k₁ := by
  have hs := S.stateRadius_positive
  have hk' : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk
  have hK1 : (K + 1 : ℝ) ≠ 0 := by positivity
  dsimp [R_state, δ_state]
  have hEq : S.stateRadius / 4 + (S.stateRadius / 4) * ((K + 1 : ℝ) - (k₂ : ℝ)) / (K + 1 : ℝ) +
      S.stateRadius / (4 * (K + 1 : ℝ)) =
      S.stateRadius / 4 + (S.stateRadius / 4) * ((K + 1 : ℝ) - ((k₂ : ℝ) - 1)) / (K + 1 : ℝ) := by
    field_simp [hK1]
    ring
  rw [hEq]
  have h1 : (S.stateRadius / 4) * ((K + 1 : ℝ) - ((k₂ : ℝ) - 1)) ≤
      (S.stateRadius / 4) * ((K + 1 : ℝ) - (k₁ : ℝ)) := by nlinarith
  linarith [div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (K + 1 : ℝ))]

private theorem norm_residualFormalComposition_le_formalCompMajorant (S : AdditiveBSpec)
    {A : ℝ} (hA : 0 ≤ A) {J j : ℕ} (hj : j ≤ J)
    {c : AdditiveBFormalArray S} {b : AdditiveFastIndex S → ℕ → ℝ}
    (μ : AdditiveFastIndex S) {x : AdditiveBSlowArguments S}
    (hx_half : x ∈ formalRoom S S.profileRadius (S.stateRadius / 2) S.parameterRadius)
    (hb0 : ∀ ν i, i ≤ j → 0 ≤ b ν i)
    (hcb : ∀ ν, additiveFastDegree ν ≤ additiveFastDegree μ → ∀ i ≤ j,
      ‖c true ν i x‖ ≤ A ^ i * b ν i) :
    0 ≤ formalCompMajorant S b μ j ∧
    ‖residualFormalComposition S c μ j x‖ ≤ A ^ j * formalCompMajorant S b μ j := by
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  let T : MvPolynomial (Fin n) (Polynomial ℂ) :=
    ringFastPolynomial N (fun ν => formalSlowPolynomial (fun i => c true ν i x) j)
  let T' : MvPolynomial (Fin n) (Polynomial ℝ) :=
    ringFastPolynomial N (fun ν => realSlowPolynomial (b ν) j)
  have hT : MvPolyWeightedLe A J T T' :=
    mvPolyWeightedLe_ringFastPolynomial N fun ν hν =>
      polyWeightedLe_formalSlowPolynomial hj (hb0 ν) (hcb ν hν)
  let S_fin : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  have hEqC : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)
      (ringFastPolynomial N (fun α => Polynomial.C (residualFormalTaylor S x α))) =
      ∑ v ∈ S_fin,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val))
          (Polynomial.C (residualFormalTaylor S x (fun i => (v i).val))) *
        T ^ (v (Fin.last n)).val := by
    change (MvPolynomial.eval₂Hom MvPolynomial.C _
      (∑ v ∈ S_fin, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (Polynomial.C (residualFormalTaylor S x (fun i => (v i).val))))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact eval₂Hom_fastLast_monomial_ring T
      (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
      (Polynomial.C (residualFormalTaylor S x (fun i => (v i).val)))
  have hEqR : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T')
      (ringFastPolynomial N (fun α => Polynomial.C (residualFieldMajorant S α))) =
      ∑ v ∈ S_fin,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val))
          (Polynomial.C (residualFieldMajorant S (fun i => (v i).val))) *
        T' ^ (v (Fin.last n)).val := by
    change (MvPolynomial.eval₂Hom MvPolynomial.C _
      (∑ v ∈ S_fin, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (Polynomial.C (residualFieldMajorant S (fun i => (v i).val))))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact eval₂Hom_fastLast_monomial_ring T'
      (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
      (Polynomial.C (residualFieldMajorant S (fun i => (v i).val)))
  have hComp : MvPolyWeightedLe A J
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)
        (ringFastPolynomial N (fun α => Polynomial.C (residualFormalTaylor S x α))))
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T')
        (ringFastPolynomial N (fun α => Polynomial.C (residualFieldMajorant S α)))) := by
    rw [hEqC, hEqR]
    refine mvPolyWeightedLe_sum S_fin fun v _ => ?_
    let α := fun i => (v i).val
    have hF : PolyWeightedLe A J (Polynomial.C (residualFormalTaylor S x α))
        (Polynomial.C (residualFieldMajorant S α)) :=
      polyWeightedLe_C A J (residualFieldMajorant_nonneg S α)
        (norm_residualFormalTaylor_le_of_room S x hx_half α)
    exact mvPolyWeightedLe_mul hA
      (mvPolyWeightedLe_monomial _ hF)
      (mvPolyWeightedLe_pow hA hT _)
  exact ⟨(hComp m).1 j, (hComp m).2 j hj⟩

private theorem norm_residualFormalDrift_le_formalDriftMajorant (S : AdditiveBSpec)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {J j : ℕ} (hj : j ≤ J)
    {d : AdditiveFastIndex S → ℕ → ℂ} {cf : AdditiveFastIndex S → ℕ → ℂ}
    {b bc : AdditiveFastIndex S → ℕ → ℝ} (μ : AdditiveFastIndex S)
    (hb0 : ∀ ν i, i ≤ j → 0 ≤ b ν i)
    (hbc0 : ∀ ν i, i ≤ j → 0 ≤ bc ν i)
    (hd : ∀ ν, additiveFastDegree ν ≤ additiveFastDegree μ → ∀ i ≤ j,
      ‖d ν i‖ ≤ A ^ i * (C * b ν i))
    (hcf : ∀ ν, additiveFastDegree ν ≤ additiveFastDegree μ → ∀ i ≤ j,
      ‖cf ν i‖ ≤ A ^ i * bc ν i) :
    0 ≤ formalDriftMajorant S b bc μ j ∧
    ‖(ringConvolutionCoefficient (fun ν => formalSlowPolynomial (d ν) j)
        (fun ν => formalSlowPolynomial (cf ν) j) μ).coeff j‖ ≤
      A ^ j * (C * formalDriftMajorant S b bc μ j) := by
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  have h1 : MvPolyWeightedLe A J
      (ringFastPolynomial N (fun ν => formalSlowPolynomial (d ν) j))
      (ringFastPolynomial N (fun ν => realSlowPolynomial (fun i => C * b ν i) j)) :=
    mvPolyWeightedLe_ringFastPolynomial N fun ν hν =>
      polyWeightedLe_formalSlowPolynomial hj
        (fun i hi => mul_nonneg hC (hb0 ν i hi)) (hd ν hν)
  have h2 : MvPolyWeightedLe A J
      (ringFastPolynomial N (fun ν => formalSlowPolynomial (cf ν) j))
      (ringFastPolynomial N (fun ν => realSlowPolynomial (bc ν) j)) :=
    mvPolyWeightedLe_ringFastPolynomial N fun ν hν =>
      polyWeightedLe_formalSlowPolynomial hj (hbc0 ν) (hcf ν hν)
  have hmul := mvPolyWeightedLe_mul hA h1 h2 m
  have hscale_slow : ∀ ν, realSlowPolynomial (fun i => C * b ν i) j =
      Polynomial.C C * realSlowPolynomial (b ν) j := by
    intro ν
    dsimp [realSlowPolynomial]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.C_mul, mul_assoc]
  have hscale_fast : ringFastPolynomial N (fun ν => realSlowPolynomial (fun i => C * b ν i) j) =
      MvPolynomial.C (Polynomial.C C) *
        ringFastPolynomial N (fun ν => realSlowPolynomial (b ν) j) := by
    dsimp [ringFastPolynomial]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hscale_slow, MvPolynomial.C_mul_monomial]
  have hcoeff_scale :
      ((ringFastPolynomial N (fun ν => realSlowPolynomial (fun i => C * b ν i) j) *
        ringFastPolynomial N (fun ν => realSlowPolynomial (bc ν) j)).coeff m).coeff j =
      C * formalDriftMajorant S b bc μ j := by
    rw [hscale_fast, mul_assoc, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    rfl
  have hnonneg : 0 ≤ formalDriftMajorant S b bc μ j := by
    have h1' : MvPolyWeightedLe 1 J
        (ringFastPolynomial N (fun _ => formalSlowPolynomial (fun _ => 0) j))
        (ringFastPolynomial N (fun ν => realSlowPolynomial (b ν) j)) :=
      mvPolyWeightedLe_ringFastPolynomial N fun ν _ =>
        polyWeightedLe_formalSlowPolynomial hj (hb0 ν)
          (fun i hi => by simp [hb0 ν i hi])
    have h2' : MvPolyWeightedLe 1 J
        (ringFastPolynomial N (fun _ => formalSlowPolynomial (fun _ => 0) j))
        (ringFastPolynomial N (fun ν => realSlowPolynomial (bc ν) j)) :=
      mvPolyWeightedLe_ringFastPolynomial N fun ν _ =>
        polyWeightedLe_formalSlowPolynomial hj (hbc0 ν)
          (fun i hi => by simp [hbc0 ν i hi])
    exact (mvPolyWeightedLe_mul zero_le_one h1' h2' m).1 j
  refine ⟨hnonneg, ?_⟩
  have hbound := hmul.2 j hj
  rw [hcoeff_scale] at hbound
  exact hbound

private theorem formalMajorantCoeffs_nonneg (S : AdditiveBSpec) (K : ℕ) :
    ∀ (j : ℕ) (kind : Bool) (μ : AdditiveFastIndex S),
      0 ≤ formalMajorantCoeffs S K kind μ j := by
  classical
  intro j
  refine Nat.strong_induction_on j fun j ih_j => ?_
  suffices hdeg : ∀ (D : ℕ) (kind : Bool) (μ : AdditiveFastIndex S),
      additiveFastDegree μ = D → 0 ≤ formalMajorantCoeffs S K kind μ j by
    intro kind μ
    exact hdeg (additiveFastDegree μ) kind μ rfl
  intro D
  refine Nat.strong_induction_on D fun D ih_D kind μ hD => ?_
  have hb_prev : ∀ (k : Bool) (ν : AdditiveFastIndex S),
      ν < μ → ∀ i ≤ j, 0 ≤ formalMajorantCoeffs S K k ν i := by
    intro k ν hν i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ih_j i hlt k ν
    · have hν_deg : additiveFastDegree ν < D := by
        rw [← hD]
        exact Finset.sum_lt_sum (fun m _ => hν.le m)
          (Function.ne_iff.mp hν.ne |> fun ⟨m, hm⟩ =>
            ⟨m, Finset.mem_univ m, lt_of_le_of_ne (hν.le m) hm⟩)
      exact ih_D (additiveFastDegree ν) hν_deg k ν rfl
  let b_low : Bool → AdditiveFastIndex S → ℕ → ℝ :=
    fun k ν i => if ν < μ then formalMajorantCoeffs S K k ν i else 0
  have hb_low0 : ∀ k ν i, i ≤ j → 0 ≤ b_low k ν i := by
    intro k ν i hi
    dsimp [b_low]
    split_ifs with hν
    · exact hb_prev k ν hν i hi
    · exact le_rfl
  have hb_low_zero : ∀ k i, b_low k 0 i = 0 := by
    intro k i
    dsimp [b_low]
    split_ifs
    · exact formalMajorantCoeffs_zero S K k i
    · rfl
  have hcomp_eq : formalCompMajorant S (formalMajorantCoeffs S K true) μ j =
      formalCompMajorant S (b_low true) μ j := by
    dsimp [formalCompMajorant]
    apply congrArg (fun P : Polynomial ℝ => P.coeff j)
    refine ringCompositionCoefficient_congr_lt _ _ _ μ ?_ ?_ ?_ ?_
    · intro α hα
      rw [residualFieldMajorant_zero_of_pure S α hα, Polynomial.C_0]
    · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
    · simp [realSlowPolynomial, hb_low_zero]
    · intro ν hν
      dsimp only [realSlowPolynomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b_low]; simp [hν]
  have hdrift_eq : formalDriftMajorant S (formalMajorantCoeffs S K true)
      (formalMajorantCoeffs S K false) μ j =
      formalDriftMajorant S (b_low true) (b_low false) μ j := by
    dsimp [formalDriftMajorant]
    apply congrArg (fun P : Polynomial ℝ => P.coeff j)
    refine ringConvolutionCoefficient_congr_lt _ _ _ _ μ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
    · simp [realSlowPolynomial, hb_low_zero]
    · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
    · simp [realSlowPolynomial, hb_low_zero]
    · intro ν hν
      dsimp only [realSlowPolynomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b_low]; simp [hν]
    · intro ν hν
      dsimp only [realSlowPolynomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b_low]; simp [hν]
  have hcomp0 : 0 ≤ formalCompMajorant S (formalMajorantCoeffs S K true) μ j := by
    rw [hcomp_eq]
    let n := S.left.count + S.right.count
    let N := additiveFastDegree μ
    let m := Finsupp.equivFunOnFinite.symm μ
    let T0 : MvPolynomial (Fin n) (Polynomial ℂ) :=
      ringFastPolynomial N (fun _ => formalSlowPolynomial (fun _ => 0) j)
    let T' : MvPolynomial (Fin n) (Polynomial ℝ) :=
      ringFastPolynomial N (fun ν => realSlowPolynomial (b_low true ν) j)
    have hT : MvPolyWeightedLe 1 j T0 T' :=
      mvPolyWeightedLe_ringFastPolynomial N fun ν _ =>
        polyWeightedLe_formalSlowPolynomial le_rfl (hb_low0 true ν)
          (fun i hi => by simp [hb_low0 true ν i hi])
    let S_fin : Finset (Fin (n + 1) → Fin (N + 1)) :=
      (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
        (fun v => (∑ i, (v i).val) ≤ N)
    have hEqR : MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T')
        (ringFastPolynomial N (fun α => Polynomial.C (residualFieldMajorant S α))) =
        ∑ v ∈ S_fin,
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val))
            (Polynomial.C (residualFieldMajorant S (fun i => (v i).val))) *
          T' ^ (v (Fin.last n)).val := by
      change (MvPolynomial.eval₂Hom MvPolynomial.C _
        (∑ v ∈ S_fin, MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
          (Polynomial.C (residualFieldMajorant S (fun i => (v i).val))))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact eval₂Hom_fastLast_monomial_ring T'
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (Polynomial.C (residualFieldMajorant S (fun i => (v i).val)))
    have hComp : MvPolyWeightedLe 1 j
        (∑ v ∈ S_fin,
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val))
            (0 : Polynomial ℂ) *
          T0 ^ (v (Fin.last n)).val)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T')
          (ringFastPolynomial N (fun α => Polynomial.C (residualFieldMajorant S α)))) := by
      rw [hEqR]
      refine mvPolyWeightedLe_sum S_fin fun v _ => ?_
      let α := fun i => (v i).val
      have hF : PolyWeightedLe 1 j (Polynomial.C 0) (Polynomial.C (residualFieldMajorant S α)) :=
        polyWeightedLe_C 1 j (residualFieldMajorant_nonneg S α)
          (by simpa using residualFieldMajorant_nonneg S α)
      rw [Polynomial.C_0] at hF
      exact mvPolyWeightedLe_mul zero_le_one
        (mvPolyWeightedLe_monomial _ hF) (mvPolyWeightedLe_pow zero_le_one hT _)
    exact (hComp m).1 j
  have hdrift0 : 0 ≤ formalDriftMajorant S (formalMajorantCoeffs S K true)
      (formalMajorantCoeffs S K false) μ j := by
    rw [hdrift_eq]
    exact (norm_residualFormalDrift_le_formalDriftMajorant S zero_le_one zero_le_one le_rfl
      (d := fun _ _ => 0) (cf := fun _ _ => 0) μ (hb_low0 true) (hb_low0 false)
      (fun ν _ i hi => by simp [hb_low0 true ν i hi])
      (fun ν _ i hi => by simp [hb_low0 false ν i hi])).1
  rw [formalMajorantCoeffs_eq_next]
  cases kind
  · dsimp [formalMajorantNext]
    split_ifs
    · exact hcomp0
    · exact le_rfl
  · dsimp [formalMajorantNext]
    split_ifs with himb hj0
    · exact le_rfl
    · rw [add_zero]
      exact mul_nonneg (div_nonneg zero_le_two (abs_nonneg _))
        (add_nonneg hcomp0 (mul_nonneg (stateCauchyFactor_pos S K).le hdrift0))
    · exact add_nonneg
        (mul_nonneg (div_nonneg zero_le_two (abs_nonneg _))
          (add_nonneg hcomp0 (mul_nonneg (stateCauchyFactor_pos S K).le hdrift0)))
        (mul_nonneg (slowEulerFactor_pos S K).le (ih_j (j - 1) (by omega) true μ))

private theorem norm_residualFormalCoeffs_le_formalMajorant (S : AdditiveBSpec) (K J : ℕ) :
    ∀ (j : ℕ), j ≤ J → ∀ (kind : Bool) (μ : AdditiveFastIndex S),
      minSideDeg S μ ≤ K →
      ∀ x ∈ formalRoom S (ρ_prof S j J) (R_state S K (minSideDeg S μ)) S.parameterRadius,
        ‖residualFormalCoeffs S kind μ j x‖ ≤
          ((J + 1 : ℝ) ^ j) * formalMajorantCoeffs S K kind μ j := by
  classical
  let A : ℝ := (J + 1 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  intro j
  refine Nat.strong_induction_on j fun j ih_j hjJ => ?_
  suffices hdeg : ∀ (D : ℕ) (kind : Bool) (μ : AdditiveFastIndex S),
      additiveFastDegree μ = D → minSideDeg S μ ≤ K →
      ∀ x ∈ formalRoom S (ρ_prof S j J) (R_state S K (minSideDeg S μ)) S.parameterRadius,
        ‖residualFormalCoeffs S kind μ j x‖ ≤
          A ^ j * formalMajorantCoeffs S K kind μ j by
    intro kind μ hμK x hx
    exact hdeg (additiveFastDegree μ) kind μ rfl hμK x hx
  intro D
  refine Nat.strong_induction_on D fun D ih_D kind μ hD hμK x hx => ?_
  have hρ_le := (ρ_prof_bounds S hjJ).2
  have hR_le := (R_state_bounds S hμK).2
  have hx_half : x ∈ formalRoom S S.profileRadius (S.stateRadius / 2) S.parameterRadius :=
    formalRoom_mono (hρ_le.trans (min_le_left _ _)) hR_le le_rfl hx
  have hx_full : x ∈ formalRoom S S.profileRadius S.stateRadius S.parameterRadius :=
    formalRoom_mono le_rfl (by linarith [S.stateRadius_positive]) le_rfl hx_half
  have hc_prev : ∀ (k : Bool) (ν : AdditiveFastIndex S),
      ν < μ → ∀ i ≤ j, ∀ y ∈ formalRoom S (ρ_prof S i J) (R_state S K (minSideDeg S ν)) S.parameterRadius,
        ‖residualFormalCoeffs S k ν i y‖ ≤ A ^ i * formalMajorantCoeffs S K k ν i := by
    intro k ν hν i hi y hy
    have hνK : minSideDeg S ν ≤ K := (minSideDeg_mono S hν.le).trans hμK
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ih_j i hlt (hlt.le.trans hjJ) k ν hνK y hy
    · have hν_deg : additiveFastDegree ν < D := by
        rw [← hD]
        exact Finset.sum_lt_sum (fun m _ => hν.le m)
          (Function.ne_iff.mp hν.ne |> fun ⟨m, hm⟩ =>
            ⟨m, Finset.mem_univ m, lt_of_le_of_ne (hν.le m) hm⟩)
      exact ih_D (additiveFastDegree ν) hν_deg k ν rfl hνK y hy
  let c_low : AdditiveBFormalArray S :=
    fun k ν i y => if ν < μ then residualFormalCoeffs S k ν i y else 0
  let b_low : Bool → AdditiveFastIndex S → ℕ → ℝ :=
    fun k ν i => if ν < μ then formalMajorantCoeffs S K k ν i else 0
  have hb_low0 : ∀ k ν i, i ≤ j → 0 ≤ b_low k ν i := by
    intro k ν i _
    dsimp [b_low]
    split_ifs
    · exact formalMajorantCoeffs_nonneg S K i k ν
    · exact le_rfl
  have hc_low_zero : ∀ k i y, c_low k 0 i y = 0 := by
    intro k i y; dsimp [c_low]; split_ifs
    · exact residualFormalCoeffs_zero S k i y
    · rfl
  have hb_low_zero : ∀ k i, b_low k 0 i = 0 := by
    intro k i; dsimp [b_low]; split_ifs
    · exact formalMajorantCoeffs_zero S K k i
    · rfl
  -- (1) Composition bound at x
  have hcomp_c_eq : residualFormalComposition S (residualFormalCoeffs S) μ j x =
      residualFormalComposition S c_low μ j x := by
    dsimp [residualFormalComposition]
    apply congrArg (fun P : Polynomial ℂ => P.coeff j)
    refine ringCompositionCoefficient_congr_lt _ _ _ μ ?_ ?_ ?_ ?_
    · intro α hα
      rw [residualFormalTaylor_pure_of_room S x hx_full α hα, Polynomial.C_0]
    · simp [formalSlowPolynomial, residualFormalCoeffs_zero]
    · simp [formalSlowPolynomial, hc_low_zero]
    · intro ν hν
      dsimp only [formalSlowPolynomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [c_low]; simp [hν]
  have hcomp_b_eq : formalCompMajorant S (formalMajorantCoeffs S K true) μ j =
      formalCompMajorant S (b_low true) μ j := by
    dsimp [formalCompMajorant]
    apply congrArg (fun P : Polynomial ℝ => P.coeff j)
    refine ringCompositionCoefficient_congr_lt _ _ _ μ ?_ ?_ ?_ ?_
    · intro α hα
      rw [residualFieldMajorant_zero_of_pure S α hα, Polynomial.C_0]
    · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
    · simp [realSlowPolynomial, hb_low_zero]
    · intro ν hν
      dsimp only [realSlowPolynomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b_low]; simp [hν]
  have hcomp_bound : ‖residualFormalComposition S (residualFormalCoeffs S) μ j x‖ ≤
      A ^ j * formalCompMajorant S (formalMajorantCoeffs S K true) μ j := by
    rw [hcomp_c_eq, hcomp_b_eq]
    refine (norm_residualFormalComposition_le_formalCompMajorant S hA hjJ μ hx_half
      (hb_low0 true) fun ν _ i hi => ?_).2
    dsimp [c_low, b_low]
    split_ifs with hν
    · have hx_ν : x ∈ formalRoom S (ρ_prof S i J) (R_state S K (minSideDeg S ν)) S.parameterRadius :=
        formalRoom_mono (ρ_prof_anti S J hi) (R_state_anti S K (minSideDeg_mono S hν.le)) le_rfl hx
      exact hc_prev true ν hν i hi x hx_ν
    · simp
  -- (2) Drift bound at x
  let d_low : AdditiveFastIndex S → ℕ → ℂ := fun ν i =>
    if ν < μ ∧ minSideDeg S ν + 1 ≤ minSideDeg S μ then
      formalStateDeriv S (residualFormalCoeffs S true ν i) x
    else 0
  let cf_low : AdditiveFastIndex S → ℕ → ℂ := fun ν i => c_low false ν i x
  have hdrift_c_eq : residualFormalDrift S (residualFormalCoeffs S) μ j x =
      (ringConvolutionCoefficient (fun ν => formalSlowPolynomial (d_low ν) j)
        (fun ν => formalSlowPolynomial (cf_low ν) j) μ).coeff j := by
    dsimp [residualFormalDrift, ringConvolutionCoefficient]
    apply congrArg (fun P : Polynomial ℂ => P.coeff j)
    let N := additiveFastDegree μ
    let m := Finsupp.equivFunOnFinite.symm μ
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    let ν₁ : AdditiveFastIndex S := Finsupp.equivFunOnFinite p.1
    let ν₂ : AdditiveFastIndex S := Finsupp.equivFunOnFinite p.2
    have hp_sum : ν₁ + ν₂ = μ := by
      funext k
      have h := congrArg (fun f : Fin (S.left.count + S.right.count) →₀ ℕ => f k)
        (Finset.mem_antidiagonal.mp hp)
      simpa [ν₁, ν₂, m] using h
    have hdeg1 : additiveFastDegree ν₁ ≤ N := by
      dsimp [N]
      rw [← hp_sum]
      exact Finset.sum_le_sum fun k _ => Nat.le_add_right _ _
    have hdeg2 : additiveFastDegree ν₂ ≤ N := by
      dsimp [N]
      rw [← hp_sum]
      exact Finset.sum_le_sum fun k _ => Nat.le_add_left _ _
    have hp1 : p.1 = Finsupp.equivFunOnFinite.symm ν₁ := by simp [ν₁]
    have hp2 : p.2 = Finsupp.equivFunOnFinite.symm ν₂ := by simp [ν₂]
    rw [hp1, hp2,
      ringFastPolynomial_coeff_of_degree_le _ _ _ hdeg1,
      ringFastPolynomial_coeff_of_degree_le _ _ _ hdeg2,
      ringFastPolynomial_coeff_of_degree_le _ _ _ hdeg1,
      ringFastPolynomial_coeff_of_degree_le _ _ _ hdeg2]
    by_cases hν₂0 : ν₂ = 0
    · have hcf1 : formalSlowPolynomial (fun i => residualFormalCoeffs S false ν₂ i x) j = 0 := by
        rw [hν₂0]; simp [formalSlowPolynomial, residualFormalCoeffs_zero]
      have hcf2 : formalSlowPolynomial (cf_low ν₂) j = 0 := by
        rw [hν₂0]; simp [formalSlowPolynomial, cf_low, hc_low_zero]
      rw [hcf1, hcf2, mul_zero, mul_zero]
    · by_cases hν₁0 : ν₁ = 0
      · have hd1 : formalSlowPolynomial
            (fun i => formalStateDeriv S (residualFormalCoeffs S true ν₁ i) x) j = 0 := by
          rw [hν₁0]
          have hd0 : ∀ i, formalStateDeriv S (residualFormalCoeffs S true 0 i) x = 0 := by
            intro i
            have hfun : (fun u => residualFormalCoeffs S true 0 i (additiveBSlowState S x u)) =
                fun _ => 0 := funext fun u => residualFormalCoeffs_zero S true i _
            simp [formalStateDeriv, hfun]
          simp [formalSlowPolynomial, hd0]
        have hd2 : formalSlowPolynomial (d_low ν₁) j = 0 := by
          rw [hν₁0]
          have hd0 : ∀ i, d_low 0 i = 0 := by
            intro i
            dsimp [d_low]
            split_ifs
            · have hfun : (fun u => residualFormalCoeffs S true 0 i (additiveBSlowState S x u)) =
                  fun _ => 0 := funext fun u => residualFormalCoeffs_zero S true i _
              simp [formalStateDeriv, hfun]
            · rfl
          simp [formalSlowPolynomial, hd0]
        rw [hd1, hd2, zero_mul, zero_mul]
      · have hν₁_lt : ν₁ < μ := by
          rw [← hp_sum]
          refine lt_of_le_of_ne (fun k => Nat.le_add_right _ _) ?_
          intro hEq
          apply hν₂0
          funext k
          have hk := congrFun hEq k
          simp only [Pi.add_apply, Pi.zero_apply] at hk ⊢
          omega
        have hν₂_lt : ν₂ < μ := by
          rw [← hp_sum]
          refine lt_of_le_of_ne (fun k => Nat.le_add_left _ _) ?_
          intro hEq
          apply hν₁0
          funext k
          have hk := congrFun hEq k
          simp only [Pi.add_apply, Pi.zero_apply] at hk ⊢
          omega
        have hcf_eq : formalSlowPolynomial (fun i => residualFormalCoeffs S false ν₂ i x) j =
            formalSlowPolynomial (cf_low ν₂) j := by
          dsimp [formalSlowPolynomial, cf_low, c_low]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [hν₂_lt]
        rw [hcf_eq]
        by_cases hbal : additiveImbalance S ν₂ = 0 ∧ 0 < additiveLeftCharge S ν₂
        · have hstep : minSideDeg S ν₁ + 1 ≤ minSideDeg S μ := by
            rw [← hp_sum]
            exact minSideDeg_drift_step S hbal.1 hbal.2
          have hd_eq : formalSlowPolynomial
              (fun i => formalStateDeriv S (residualFormalCoeffs S true ν₁ i) x) j =
              formalSlowPolynomial (d_low ν₁) j := by
            dsimp [formalSlowPolynomial, d_low]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [hν₁_lt, hstep]
          rw [hd_eq]
        · have hcf_zero : formalSlowPolynomial (cf_low ν₂) j = 0 := by
            have h0 : ∀ i, cf_low ν₂ i = 0 := by
              intro i
              dsimp [cf_low, c_low]
              simp only [hν₂_lt, ↓reduceIte]
              exact (residualFormalCoeffs_support_private S).2 ν₂ i x (by omega)
            simp [formalSlowPolynomial, h0]
          rw [hcf_zero, mul_zero, mul_zero]
  have hdrift_b_eq : formalDriftMajorant S (formalMajorantCoeffs S K true)
      (formalMajorantCoeffs S K false) μ j =
      formalDriftMajorant S (b_low true) (b_low false) μ j := by
    dsimp [formalDriftMajorant]
    apply congrArg (fun P : Polynomial ℝ => P.coeff j)
    refine ringConvolutionCoefficient_congr_lt _ _ _ _ μ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
    · simp [realSlowPolynomial, hb_low_zero]
    · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
    · simp [realSlowPolynomial, hb_low_zero]
    · intro ν hν
      dsimp only [realSlowPolynomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b_low]; simp [hν]
    · intro ν hν
      dsimp only [realSlowPolynomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b_low]; simp [hν]
  have hdrift_bound : ‖residualFormalDrift S (residualFormalCoeffs S) μ j x‖ ≤
      A ^ j * (stateCauchyFactor S K *
        formalDriftMajorant S (formalMajorantCoeffs S K true)
          (formalMajorantCoeffs S K false) μ j) := by
    rw [hdrift_c_eq, hdrift_b_eq]
    refine (norm_residualFormalDrift_le_formalDriftMajorant S hA
      (stateCauchyFactor_pos S K).le hjJ μ (hb_low0 true) (hb_low0 false) ?_ ?_).2
    · intro ν _ i hi
      dsimp [d_low, b_low]
      split_ifs with hcond hν
      · rcases hcond with ⟨hν_lt, hstep⟩
        have hδS := δ_state_pos S K
        have hroom_sub : formalRoom S (ρ_prof S i J)
            (R_state S K (minSideDeg S μ) + δ_state S K) S.parameterRadius ⊆
            formalRoom S (ρ_prof S i J) (R_state S K (minSideDeg S ν)) S.parameterRadius :=
          formalRoom_mono le_rfl (R_state_step S K hstep) le_rfl
        have hνK : minSideDeg S ν ≤ K := (Nat.le_of_succ_le hstep).trans hμK
        have hroom_anal : AnalyticOnNhd ℂ (residualFormalCoeffs S true ν i)
            (formalRoom S (ρ_prof S i J)
              (R_state S K (minSideDeg S μ) + δ_state S K) S.parameterRadius) := by
          refine (analyticOnNhd_residualFormalCoeffs_of_room S i true ν).mono ?_
          refine hroom_sub.trans (formalRoom_mono (ρ_prof_bounds S (hi.trans hjJ)).2 ?_ le_rfl)
          exact (R_state_bounds S hνK).2.trans (by linarith [S.stateRadius_positive])
        have hx_room : x ∈ formalRoom S (ρ_prof S i J)
            (R_state S K (minSideDeg S μ)) S.parameterRadius :=
          formalRoom_mono (ρ_prof_anti S J hi) le_rfl le_rfl hx
        have hB : ∀ y ∈ formalRoom S (ρ_prof S i J)
            (R_state S K (minSideDeg S μ) + δ_state S K) S.parameterRadius,
            ‖residualFormalCoeffs S true ν i y‖ ≤ A ^ i * formalMajorantCoeffs S K true ν i :=
          fun y hy => hc_prev true ν hν_lt i hi y (hroom_sub hy)
        have hderiv := norm_formalStateDeriv_le_of_room S hδS hroom_anal hB hx_room
        have hdiv : (A ^ i * formalMajorantCoeffs S K true ν i) / δ_state S K =
            A ^ i * (stateCauchyFactor S K * formalMajorantCoeffs S K true ν i) := by
          dsimp [δ_state, stateCauchyFactor]
          have hs := S.stateRadius_positive
          field_simp [hs.ne']
        exact hderiv.trans_eq hdiv
      · exact (hν hcond.1).elim
      · have h0 := formalMajorantCoeffs_nonneg S K i true ν
        have hsc := (stateCauchyFactor_pos S K).le
        simp only [norm_zero]
        positivity
      · simp
    · intro ν _ i hi
      dsimp [cf_low, c_low, b_low]
      split_ifs with hν
      · have hx_ν : x ∈ formalRoom S (ρ_prof S i J)
            (R_state S K (minSideDeg S ν)) S.parameterRadius :=
          formalRoom_mono (ρ_prof_anti S J hi) (R_state_anti S K (minSideDeg_mono S hν.le)) le_rfl hx
        exact hc_prev false ν hν i hi x hx_ν
      · simp
  -- (3) Combine in residualFormalCoeffs_eq_next_of_room
  rw [residualFormalCoeffs_eq_next_of_room S kind μ j x hx_full,
    formalMajorantCoeffs_eq_next S K kind μ j]
  cases kind
  · dsimp [residualFormalNext, formalMajorantNext]
    split_ifs
    · exact hcomp_bound
    · simp
  · dsimp [residualFormalNext, formalMajorantNext]
    by_cases himb : additiveImbalance S μ = 0
    · simp [himb]
    · simp only [himb, ↓reduceIte]
      have himb_pos : 0 < |(additiveImbalance S μ : ℝ)| :=
        abs_pos.mpr (Int.cast_ne_zero.mpr himb)
      have hclock_ge : 1 / 2 ≤ ‖1 + formalProfiles S x (Fin.last S.slow.count)‖ := by
        have hZ : ‖formalProfiles S x (Fin.last S.slow.count)‖ ≤ 1 / 2 := by
          calc ‖formalProfiles S x (Fin.last S.slow.count)‖
              ≤ ‖formalProfiles S x‖ := norm_le_pi_norm _ _
            _ ≤ ρ_prof S j J := hx.1.le
            _ ≤ min S.profileRadius (1 / 2) := hρ_le
            _ ≤ 1 / 2 := min_le_right _ _
        have htri : (1 : ℝ) ≤ ‖1 + formalProfiles S x (Fin.last S.slow.count)‖ +
            ‖formalProfiles S x (Fin.last S.slow.count)‖ := by
          simpa using norm_sub_le (1 + formalProfiles S x (Fin.last S.slow.count))
            (formalProfiles S x (Fin.last S.slow.count))
        linarith
      have hdenom_ge : |(additiveImbalance S μ : ℝ)| / 2 ≤
          ‖(additiveImbalance S μ : ℂ) * (1 + formalProfiles S x (Fin.last S.slow.count))‖ := by
        rw [norm_mul, Complex.norm_intCast, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by norm_num; exact hclock_ge) himb_pos.le
      have hdiv_le : ∀ M : ℝ, 0 ≤ M →
          M / ‖(additiveImbalance S μ : ℂ) *
            (1 + formalProfiles S x (Fin.last S.slow.count))‖ ≤
          (2 / |(additiveImbalance S μ : ℝ)|) * M := by
        intro M hM
        calc M / ‖(additiveImbalance S μ : ℂ) *
              (1 + formalProfiles S x (Fin.last S.slow.count))‖
            ≤ M / (|(additiveImbalance S μ : ℝ)| / 2) :=
              div_le_div_of_nonneg_left hM (by positivity) hdenom_ge
          _ = (2 / |(additiveImbalance S μ : ℝ)|) * M := by ring
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte, sub_zero, add_zero, pow_zero, one_mul] at *
        have hnum_le : ‖residualFormalComposition S (residualFormalCoeffs S) μ 0 x -
            residualFormalDrift S (residualFormalCoeffs S) μ 0 x‖ ≤
            formalCompMajorant S (formalMajorantCoeffs S K true) μ 0 +
              stateCauchyFactor S K * formalDriftMajorant S (formalMajorantCoeffs S K true)
                (formalMajorantCoeffs S K false) μ 0 :=
          (norm_sub_le _ _).trans (add_le_add hcomp_bound hdrift_bound)
        rw [norm_div]
        exact (hdiv_le _ (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hnum_le (by positivity))
      · simp only [hj0, ↓reduceIte]
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hprev_anal : AnalyticOnNhd ℂ (residualFormalCoeffs S true μ (j - 1))
            (formalRoom S (ρ_prof S (j - 1) J)
              (R_state S K (minSideDeg S μ)) S.parameterRadius) := by
          refine (analyticOnNhd_residualFormalCoeffs_of_room S (j - 1) true μ).mono ?_
          exact formalRoom_mono (ρ_prof_bounds S (by omega)).2
            ((R_state_bounds S hμK).2.trans (by linarith [S.stateRadius_positive])) le_rfl
        have hprev_B : ∀ y ∈ formalRoom S (ρ_prof S (j - 1) J)
            (R_state S K (minSideDeg S μ)) S.parameterRadius,
            ‖residualFormalCoeffs S true μ (j - 1) y‖ ≤
              A ^ (j - 1) * formalMajorantCoeffs S K true μ (j - 1) :=
          ih_j (j - 1) (by omega) (by omega) true μ hμK
        have hρ_nonneg : 0 ≤ ρ_prof S j J :=
          le_trans (div_nonneg (le_min S.profileRadius_positive.le (by norm_num)) zero_le_two)
            (ρ_prof_bounds S hjJ).1
        have hE_bound := norm_formalEuler_le_of_room S (δ_prof_pos S J)
          hρ_nonneg (ρ_prof_step S J hj1).le hprev_anal hprev_B hx
        have hE_simp : sumSlowWeight S * ρ_prof S j J *
            ((A ^ (j - 1) * formalMajorantCoeffs S K true μ (j - 1)) / δ_prof S J) ≤
            4 * sumSlowWeight S * (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) := by
          have h1 : ρ_prof S j J ≤ 4 * A * δ_prof S J := by
            dsimp [δ_prof, A]
            have : 4 * (J + 1 : ℝ) * (min S.profileRadius (1 / 2) / (4 * (J + 1 : ℝ))) =
                min S.profileRadius (1 / 2) := by
              field_simp
            rw [this]
            exact hρ_le
          have h2 : sumSlowWeight S * ρ_prof S j J *
              ((A ^ (j - 1) * formalMajorantCoeffs S K true μ (j - 1)) / δ_prof S J) ≤
              sumSlowWeight S * (4 * A * δ_prof S J) *
                ((A ^ (j - 1) * formalMajorantCoeffs S K true μ (j - 1)) / δ_prof S J) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (sumSlowWeight_nonneg S)) ?_
            exact div_nonneg (mul_nonneg (pow_nonneg hA _)
              (formalMajorantCoeffs_nonneg S K (j - 1) true μ)) (δ_prof_pos S J).le
          have h3 : sumSlowWeight S * (4 * A * δ_prof S J) *
              ((A ^ (j - 1) * formalMajorantCoeffs S K true μ (j - 1)) / δ_prof S J) =
              4 * sumSlowWeight S * (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) := by
            have hδ_ne := (δ_prof_pos S J).ne'
            have hApow : A * A ^ (j - 1) = A ^ j := by
              conv_rhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
            field_simp [hδ_ne]
            rw [mul_assoc (sumSlowWeight S) A (A ^ (j - 1)), hApow]
            ring
          exact h2.trans_eq h3
        have hpow_term : ‖(((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
            residualFormalCoeffs S true μ (j - 1) x‖ ≤
            (1 + |(additiveFastPower S μ : ℝ)|) *
              (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) := by
          rw [norm_mul]
          have hcoeff_norm : ‖(((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ))‖ ≤
              (1 + |(additiveFastPower S μ : ℝ)|) * A := by
            have htri : ‖(((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ))‖ ≤
                ((j - 1 : ℕ) : ℝ) + |(additiveFastPower S μ : ℝ)| := by
              calc ‖(((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ))‖
                  ≤ ‖((j - 1 : ℕ) : ℂ)‖ + ‖(additiveFastPower S μ : ℂ)‖ := norm_sub_le _ _
                _ = ((j - 1 : ℕ) : ℝ) + |(additiveFastPower S μ : ℝ)| := by
                    rw [Complex.norm_natCast, ← Complex.ofReal_ratCast, Complex.norm_real,
                      Real.norm_eq_abs]
            have hjA : ((j - 1 : ℕ) : ℝ) ≤ A := by
              dsimp [A]
              have : j - 1 ≤ J + 1 := by omega
              exact_mod_cast this
            have h1A : (1 : ℝ) ≤ A := by
              dsimp [A]
              have : 1 ≤ J + 1 := by omega
              exact_mod_cast this
            calc ‖(((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ))‖
                ≤ ((j - 1 : ℕ) : ℝ) + |(additiveFastPower S μ : ℝ)| * 1 := by linarith
              _ ≤ A + |(additiveFastPower S μ : ℝ)| * A :=
                  add_le_add hjA (mul_le_mul_of_nonneg_left h1A (abs_nonneg _))
              _ = (1 + |(additiveFastPower S μ : ℝ)|) * A := by ring
          have hx_prev : x ∈ formalRoom S (ρ_prof S (j - 1) J)
              (R_state S K (minSideDeg S μ)) S.parameterRadius :=
            formalRoom_mono (ρ_prof_anti S J (by omega)) le_rfl le_rfl hx
          have hprev_x := hprev_B x hx_prev
          have hApow : A * A ^ (j - 1) = A ^ j := by
            conv_rhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
          calc ‖(((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ))‖ *
                ‖residualFormalCoeffs S true μ (j - 1) x‖
              ≤ ((1 + |(additiveFastPower S μ : ℝ)|) * A) *
                (A ^ (j - 1) * formalMajorantCoeffs S K true μ (j - 1)) :=
                mul_le_mul hcoeff_norm hprev_x (norm_nonneg _) (by positivity)
            _ = (1 + |(additiveFastPower S μ : ℝ)|) *
                ((A * A ^ (j - 1)) * formalMajorantCoeffs S K true μ (j - 1)) := by ring
            _ = (1 + |(additiveFastPower S μ : ℝ)|) *
                (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) := by rw [hApow]
        have heuler_div : (2 / |(additiveImbalance S μ : ℝ)|) *
            ‖formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
              (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                residualFormalCoeffs S true μ (j - 1) x‖ ≤
            slowEulerFactor S K * (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) := by
          have himb_one : (1 : ℝ) ≤ |(additiveImbalance S μ : ℝ)| := by
            exact_mod_cast Int.one_le_abs himb
          have hdiv_imbalance : (1 : ℝ) / |(additiveImbalance S μ : ℝ)| ≤ 1 :=
            div_le_one_of_le₀ himb_one himb_pos.le
          have hpow_div : |(additiveFastPower S μ : ℝ)| / |(additiveImbalance S μ : ℝ)| ≤
              2 * sumFastPower S * (maxChargeWeight S + 1 : ℝ) * (K + 1 : ℝ) := by
            rw [div_le_iff₀ himb_pos]
            exact fastPower_le_imbalance_of_minSideDeg S hμK himb
          have hfactor_le : (2 / |(additiveImbalance S μ : ℝ)|) *
              (4 * sumSlowWeight S + 1 + |(additiveFastPower S μ : ℝ)|) ≤
              slowEulerFactor S K := by
            have hsplit : (2 / |(additiveImbalance S μ : ℝ)|) *
                (4 * sumSlowWeight S + 1 + |(additiveFastPower S μ : ℝ)|) =
                2 * ((4 * sumSlowWeight S + 1) * (1 / |(additiveImbalance S μ : ℝ)|) +
                  |(additiveFastPower S μ : ℝ)| / |(additiveImbalance S μ : ℝ)|) := by ring
            rw [hsplit]
            dsimp [slowEulerFactor]
            have hw := sumSlowWeight_nonneg S
            have h1 : (4 * sumSlowWeight S + 1) * (1 / |(additiveImbalance S μ : ℝ)|) ≤
                (4 * sumSlowWeight S + 1) * 1 :=
              mul_le_mul_of_nonneg_left hdiv_imbalance (by positivity)
            linarith
          have hsum_norm : ‖formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
              (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                residualFormalCoeffs S true μ (j - 1) x‖ ≤
              (4 * sumSlowWeight S + 1 + |(additiveFastPower S μ : ℝ)|) *
                (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) := by
            calc ‖formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
                  (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                    residualFormalCoeffs S true μ (j - 1) x‖
                ≤ ‖formalEuler S (residualFormalCoeffs S true μ (j - 1)) x‖ +
                  ‖(((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                    residualFormalCoeffs S true μ (j - 1) x‖ := norm_sub_le _ _
              _ ≤ 4 * sumSlowWeight S * (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) +
                  (1 + |(additiveFastPower S μ : ℝ)|) *
                    (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) :=
                  add_le_add (hE_bound.trans hE_simp) hpow_term
              _ = (4 * sumSlowWeight S + 1 + |(additiveFastPower S μ : ℝ)|) *
                  (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) := by ring
          calc (2 / |(additiveImbalance S μ : ℝ)|) *
                ‖formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
                  (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                    residualFormalCoeffs S true μ (j - 1) x‖
              ≤ (2 / |(additiveImbalance S μ : ℝ)|) *
                ((4 * sumSlowWeight S + 1 + |(additiveFastPower S μ : ℝ)|) *
                  (A ^ j * formalMajorantCoeffs S K true μ (j - 1))) :=
                mul_le_mul_of_nonneg_left hsum_norm (by positivity)
            _ = ((2 / |(additiveImbalance S μ : ℝ)|) *
                (4 * sumSlowWeight S + 1 + |(additiveFastPower S μ : ℝ)|)) *
                (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) := by ring
            _ ≤ slowEulerFactor S K * (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) :=
                mul_le_mul_of_nonneg_right hfactor_le
                  (mul_nonneg (pow_nonneg hA _)
                    (formalMajorantCoeffs_nonneg S K (j - 1) true μ))
        rw [norm_div]
        calc ‖residualFormalComposition S (residualFormalCoeffs S) μ j x -
              residualFormalDrift S (residualFormalCoeffs S) μ j x -
              (formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
                (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                  residualFormalCoeffs S true μ (j - 1) x)‖ /
              ‖(additiveImbalance S μ : ℂ) * (1 + formalProfiles S x (Fin.last S.slow.count))‖
            ≤ (2 / |(additiveImbalance S μ : ℝ)|) *
              ‖residualFormalComposition S (residualFormalCoeffs S) μ j x -
                residualFormalDrift S (residualFormalCoeffs S) μ j x -
                (formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
                  (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                    residualFormalCoeffs S true μ (j - 1) x)‖ :=
              hdiv_le _ (norm_nonneg _)
          _ ≤ (2 / |(additiveImbalance S μ : ℝ)|) *
              (‖residualFormalComposition S (residualFormalCoeffs S) μ j x‖ +
                ‖residualFormalDrift S (residualFormalCoeffs S) μ j x‖) +
              (2 / |(additiveImbalance S μ : ℝ)|) *
              ‖formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
                (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                  residualFormalCoeffs S true μ (j - 1) x‖ := by
              have htri1 := norm_sub_le
                (residualFormalComposition S (residualFormalCoeffs S) μ j x -
                  residualFormalDrift S (residualFormalCoeffs S) μ j x)
                (formalEuler S (residualFormalCoeffs S true μ (j - 1)) x -
                  (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) *
                    residualFormalCoeffs S true μ (j - 1) x)
              have htri2 := norm_sub_le
                (residualFormalComposition S (residualFormalCoeffs S) μ j x)
                (residualFormalDrift S (residualFormalCoeffs S) μ j x)
              have hpos2 : 0 ≤ 2 / |(additiveImbalance S μ : ℝ)| := by positivity
              nlinarith
          _ ≤ (2 / |(additiveImbalance S μ : ℝ)|) *
              (A ^ j * formalCompMajorant S (formalMajorantCoeffs S K true) μ j +
                A ^ j * (stateCauchyFactor S K *
                  formalDriftMajorant S (formalMajorantCoeffs S K true)
                    (formalMajorantCoeffs S K false) μ j)) +
              slowEulerFactor S K * (A ^ j * formalMajorantCoeffs S K true μ (j - 1)) := by
              refine add_le_add (mul_le_mul_of_nonneg_left
                (add_le_add hcomp_bound hdrift_bound) (by positivity)) heuler_div
          _ = A ^ j * ((2 / |(additiveImbalance S μ : ℝ)|) *
                (formalCompMajorant S (formalMajorantCoeffs S K true) μ j +
                  stateCauchyFactor S K *
                    formalDriftMajorant S (formalMajorantCoeffs S K true)
                      (formalMajorantCoeffs S K false) μ j) +
                slowEulerFactor S K * formalMajorantCoeffs S K true μ (j - 1)) := by ring

/-! ### Truncated polynomial evaluation `evalTrunc` and the absorbed $\theta$-sum inequality -/

private def evalTrunc (J : ℕ) (θ : ℝ) (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), P.coeff j * θ ^ j

private def PolyNonneg (P : Polynomial ℝ) : Prop :=
  ∀ j, 0 ≤ P.coeff j

private def MvPolyEvalTruncLe (J : ℕ) (θ : ℝ) {n : ℕ}
    (Φ : MvPolynomial (Fin n) (Polynomial ℝ))
    (Ψ : MvPolynomial (Fin n) ℝ) : Prop :=
  (∀ m, PolyNonneg (Φ.coeff m)) ∧
  (∀ m, 0 ≤ Ψ.coeff m) ∧
  (∀ m, evalTrunc J θ (Φ.coeff m) ≤ Ψ.coeff m)

private lemma evalTrunc_zero (J : ℕ) (θ : ℝ) : evalTrunc J θ 0 = 0 := by
  simp [evalTrunc]

private lemma evalTrunc_C (J : ℕ) (θ c : ℝ) : evalTrunc J θ (Polynomial.C c) = c := by
  dsimp [evalTrunc]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [Polynomial.coeff_C_of_ne_zero hj]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ J))).elim

private lemma evalTrunc_add (J : ℕ) (θ : ℝ) (P Q : Polynomial ℝ) :
    evalTrunc J θ (P + Q) = evalTrunc J θ P + evalTrunc J θ Q := by
  simp [evalTrunc, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

private lemma evalTrunc_nonneg {J : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) {P : Polynomial ℝ}
    (hP : PolyNonneg P) : 0 ≤ evalTrunc J θ P :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hP j) (pow_nonneg hθ j)

private lemma evalTrunc_mul_le {J : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) {P Q : Polynomial ℝ}
    (hP : PolyNonneg P) (hQ : PolyNonneg Q) :
    evalTrunc J θ (P * Q) ≤ evalTrunc J θ P * evalTrunc J θ Q := by
  dsimp [evalTrunc]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have h1 : ∀ j ∈ Finset.range (J + 1),
      (P * Q).coeff j * θ ^ j =
        ∑ p ∈ Finset.antidiagonal j, (P.coeff p.1 * θ ^ p.1) * (Q.coeff p.2 * θ ^ p.2) := by
    intro j _
    rw [Polynomial.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
  · rw [← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
      mul_nonneg (mul_nonneg (hP p.1) (pow_nonneg hθ p.1))
        (mul_nonneg (hQ p.2) (pow_nonneg hθ p.2))
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨j, hj, hpj⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun p hpi hpj =>
      hij ((Finset.mem_antidiagonal.mp hpi).symm.trans (Finset.mem_antidiagonal.mp hpj))

private lemma evalTrunc_realSlowPolynomial (J : ℕ) (θ : ℝ) (b : ℕ → ℝ) :
    evalTrunc J θ (realSlowPolynomial b J) =
      ∑ j ∈ Finset.range (J + 1), b j * θ ^ j := by
  dsimp [evalTrunc]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [realSlowPolynomial_coeff, hjJ, ↓reduceIte]

private lemma mvPolyEvalTruncLe_zero (J : ℕ) (θ : ℝ) {n : ℕ} :
    MvPolyEvalTruncLe J θ (0 : MvPolynomial (Fin n) (Polynomial ℝ)) 0 :=
  ⟨fun _ _ => le_rfl, fun _ => le_rfl, fun _ => by simp [evalTrunc_zero]⟩

private lemma mvPolyEvalTruncLe_C {J : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ}
    {P : Polynomial ℝ} {c : ℝ} (hP : PolyNonneg P) (hc : evalTrunc J θ P ≤ c) :
    MvPolyEvalTruncLe (n := n) J θ (MvPolynomial.C P) (MvPolynomial.C c) := by
  classical
  refine ⟨fun m j => ?_, fun m => ?_, fun m => ?_⟩
  · by_cases hm : m = 0
    · subst hm; simpa [MvPolynomial.coeff_C] using hP j
    · simp [MvPolynomial.coeff_C, Ne.symm hm]
  · by_cases hm : m = 0
    · subst hm; simpa [MvPolynomial.coeff_C] using (evalTrunc_nonneg hθ hP).trans hc
    · simp [MvPolynomial.coeff_C, Ne.symm hm]
  · by_cases hm : m = 0
    · subst hm; simpa [MvPolynomial.coeff_C] using hc
    · simp [MvPolynomial.coeff_C, Ne.symm hm, evalTrunc_zero]

private lemma mvPolyEvalTruncLe_monomial {J : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ}
    (m₀ : Fin n →₀ ℕ) {P : Polynomial ℝ} {c : ℝ}
    (hP : PolyNonneg P) (hc : evalTrunc J θ P ≤ c) :
    MvPolyEvalTruncLe J θ (MvPolynomial.monomial m₀ P) (MvPolynomial.monomial m₀ c) := by
  classical
  refine ⟨fun m j => ?_, fun m => ?_, fun m => ?_⟩
  · by_cases hm : m = m₀
    · subst hm; simpa [MvPolynomial.coeff_monomial] using hP j
    · simp [MvPolynomial.coeff_monomial, Ne.symm hm]
  · by_cases hm : m = m₀
    · subst hm; simpa [MvPolynomial.coeff_monomial] using (evalTrunc_nonneg hθ hP).trans hc
    · simp [MvPolynomial.coeff_monomial, Ne.symm hm]
  · by_cases hm : m = m₀
    · subst hm; simpa [MvPolynomial.coeff_monomial] using hc
    · simp [MvPolynomial.coeff_monomial, Ne.symm hm, evalTrunc_zero]

private lemma mvPolyEvalTruncLe_add {J : ℕ} {θ : ℝ} {n : ℕ}
    {Φ₁ Φ₂ : MvPolynomial (Fin n) (Polynomial ℝ)}
    {Ψ₁ Ψ₂ : MvPolynomial (Fin n) ℝ}
    (h1 : MvPolyEvalTruncLe J θ Φ₁ Ψ₁) (h2 : MvPolyEvalTruncLe J θ Φ₂ Ψ₂) :
    MvPolyEvalTruncLe J θ (Φ₁ + Φ₂) (Ψ₁ + Ψ₂) := by
  refine ⟨fun m j => ?_, fun m => ?_, fun m => ?_⟩
  · change 0 ≤ (Φ₁.coeff m + Φ₂.coeff m).coeff j
    rw [Polynomial.coeff_add]
    exact add_nonneg (h1.1 m j) (h2.1 m j)
  · change 0 ≤ Ψ₁.coeff m + Ψ₂.coeff m
    exact add_nonneg (h1.2.1 m) (h2.2.1 m)
  · change evalTrunc J θ (Φ₁.coeff m + Φ₂.coeff m) ≤ Ψ₁.coeff m + Ψ₂.coeff m
    rw [evalTrunc_add]
    exact add_le_add (h1.2.2 m) (h2.2.2 m)

private lemma mvPolyEvalTruncLe_mul {J : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ}
    {Φ₁ Φ₂ : MvPolynomial (Fin n) (Polynomial ℝ)}
    {Ψ₁ Ψ₂ : MvPolynomial (Fin n) ℝ}
    (h1 : MvPolyEvalTruncLe J θ Φ₁ Ψ₁) (h2 : MvPolyEvalTruncLe J θ Φ₂ Ψ₂) :
    MvPolyEvalTruncLe J θ (Φ₁ * Φ₂) (Ψ₁ * Ψ₂) := by
  classical
  refine ⟨fun m j => ?_, fun m => ?_, fun m => ?_⟩
  · rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_nonneg fun p _ => ?_
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (h1.1 p.1 q.1) (h2.1 p.2 q.2)
  · rw [MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (h1.2.1 p.1) (h2.2.1 p.2)
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    have hsum : evalTrunc J θ (∑ p ∈ Finset.antidiagonal m, Φ₁.coeff p.1 * Φ₂.coeff p.2) =
        ∑ p ∈ Finset.antidiagonal m, evalTrunc J θ (Φ₁.coeff p.1 * Φ₂.coeff p.2) := by
      dsimp [evalTrunc]
      simp_rw [Polynomial.finsetSum_coeff, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum]
    refine Finset.sum_le_sum fun p _ => ?_
    calc evalTrunc J θ (Φ₁.coeff p.1 * Φ₂.coeff p.2)
        ≤ evalTrunc J θ (Φ₁.coeff p.1) * evalTrunc J θ (Φ₂.coeff p.2) :=
          evalTrunc_mul_le hθ (h1.1 p.1) (h2.1 p.2)
      _ ≤ Ψ₁.coeff p.1 * Ψ₂.coeff p.2 :=
          mul_le_mul (h1.2.2 p.1) (h2.2.2 p.2)
            (evalTrunc_nonneg hθ (h2.1 p.2)) (h1.2.1 p.1)

private lemma mvPolyEvalTruncLe_pow {J : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ}
    {Φ : MvPolynomial (Fin n) (Polynomial ℝ)} {Ψ : MvPolynomial (Fin n) ℝ}
    (h : MvPolyEvalTruncLe J θ Φ Ψ) :
    ∀ k : ℕ, MvPolyEvalTruncLe J θ (Φ ^ k) (Ψ ^ k)
  | 0 => by
      rw [pow_zero, pow_zero, ← MvPolynomial.C_1]
      have h1 : PolyNonneg (1 : Polynomial ℝ) := by
        intro j
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Polynomial.coeff_one, hj]
      exact mvPolyEvalTruncLe_C (n := n) hθ h1 (by rw [← Polynomial.C_1, evalTrunc_C])
  | k + 1 => by
      simpa only [pow_succ] using mvPolyEvalTruncLe_mul hθ (mvPolyEvalTruncLe_pow hθ h k) h

private lemma mvPolyEvalTruncLe_sum {ι : Type*} {J : ℕ} {θ : ℝ} {n : ℕ} (s : Finset ι)
    {Φ : ι → MvPolynomial (Fin n) (Polynomial ℝ)}
    {Ψ : ι → MvPolynomial (Fin n) ℝ}
    (h : ∀ k ∈ s, MvPolyEvalTruncLe J θ (Φ k) (Ψ k)) :
    MvPolyEvalTruncLe J θ (∑ k ∈ s, Φ k) (∑ k ∈ s, Ψ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyEvalTruncLe_zero J θ
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact mvPolyEvalTruncLe_add (h a (Finset.mem_insert_self a s))
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma mvPolyEvalTruncLe_ringFastPolynomial {J : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    {n : ℕ} (N : ℕ) {P : (Fin n → ℕ) → Polynomial ℝ} {β : (Fin n → ℕ) → ℝ}
    (hP : ∀ ν, additiveFastDegree ν ≤ N → PolyNonneg (P ν))
    (hβ : ∀ ν, additiveFastDegree ν ≤ N → evalTrunc J θ (P ν) ≤ β ν) :
    MvPolyEvalTruncLe J θ (ringFastPolynomial N P) (ringFastPolynomial N β) := by
  let S_fin : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  dsimp [ringFastPolynomial]
  refine mvPolyEvalTruncLe_sum S_fin fun μ hμ => ?_
  have hdeg : additiveFastDegree (fun i => (μ i).val) ≤ N := by
    simpa [S_fin, additiveFastDegree] using hμ
  exact mvPolyEvalTruncLe_monomial hθ _ (hP _ hdeg) (hβ _ hdeg)

private def PolyTruncEq (j : ℕ) (P Q : Polynomial ℝ) : Prop :=
  ∀ k ≤ j, P.coeff k = Q.coeff k

private def MvPolyTruncEq (j : ℕ) {n : ℕ}
    (Φ Ψ : MvPolynomial (Fin n) (Polynomial ℝ)) : Prop :=
  ∀ m, PolyTruncEq j (Φ.coeff m) (Ψ.coeff m)

private lemma polyTruncEq_refl (j : ℕ) (P : Polynomial ℝ) : PolyTruncEq j P P :=
  fun _ _ => rfl

private lemma polyTruncEq_add {j : ℕ} {P₁ P₂ Q₁ Q₂ : Polynomial ℝ}
    (hP : PolyTruncEq j P₁ P₂) (hQ : PolyTruncEq j Q₁ Q₂) :
    PolyTruncEq j (P₁ + Q₁) (P₂ + Q₂) := by
  intro k hk
  rw [Polynomial.coeff_add, Polynomial.coeff_add, hP k hk, hQ k hk]

private lemma polyTruncEq_mul {j : ℕ} {P₁ P₂ Q₁ Q₂ : Polynomial ℝ}
    (hP : PolyTruncEq j P₁ P₂) (hQ : PolyTruncEq j Q₁ Q₂) :
    PolyTruncEq j (P₁ * Q₁) (P₂ * Q₂) := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
  rw [hP p.1 (by omega), hQ p.2 (by omega)]

private lemma polyTruncEq_sum {ι : Type*} {j : ℕ} (s : Finset ι)
    {P Q : ι → Polynomial ℝ} (h : ∀ i ∈ s, PolyTruncEq j (P i) (Q i)) :
    PolyTruncEq j (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyTruncEq_refl j 0
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact polyTruncEq_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma polyTruncEq_realSlowPolynomial {j J : ℕ} (hj : j ≤ J) (b : ℕ → ℝ) :
    PolyTruncEq j (realSlowPolynomial b j) (realSlowPolynomial b J) := by
  intro k hk
  have hkJ : k ≤ J := hk.trans hj
  simp only [realSlowPolynomial_coeff, hk, hkJ, ↓reduceIte]

private lemma mvPolyTruncEq_refl (j : ℕ) {n : ℕ} (Φ : MvPolynomial (Fin n) (Polynomial ℝ)) :
    MvPolyTruncEq j Φ Φ :=
  fun m => polyTruncEq_refl j (Φ.coeff m)

private lemma mvPolyTruncEq_monomial {j : ℕ} {n : ℕ} (m₀ : Fin n →₀ ℕ)
    {P Q : Polynomial ℝ} (h : PolyTruncEq j P Q) :
    MvPolyTruncEq j (MvPolynomial.monomial m₀ P) (MvPolynomial.monomial m₀ Q) := by
  classical
  intro m
  by_cases hm : m = m₀
  · subst hm; simpa [MvPolynomial.coeff_monomial] using h
  · simpa [MvPolynomial.coeff_monomial, Ne.symm hm] using polyTruncEq_refl j 0

private lemma mvPolyTruncEq_add {j : ℕ} {n : ℕ}
    {Φ₁ Φ₂ Ψ₁ Ψ₂ : MvPolynomial (Fin n) (Polynomial ℝ)}
    (hΦ : MvPolyTruncEq j Φ₁ Φ₂) (hΨ : MvPolyTruncEq j Ψ₁ Ψ₂) :
    MvPolyTruncEq j (Φ₁ + Ψ₁) (Φ₂ + Ψ₂) :=
  fun m => polyTruncEq_add (hΦ m) (hΨ m)

private lemma mvPolyTruncEq_mul {j : ℕ} {n : ℕ}
    {Φ₁ Φ₂ Ψ₁ Ψ₂ : MvPolynomial (Fin n) (Polynomial ℝ)}
    (hΦ : MvPolyTruncEq j Φ₁ Φ₂) (hΨ : MvPolyTruncEq j Ψ₁ Ψ₂) :
    MvPolyTruncEq j (Φ₁ * Ψ₁) (Φ₂ * Ψ₂) := by
  classical
  intro m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  exact polyTruncEq_sum (Finset.antidiagonal m) fun p _ =>
    polyTruncEq_mul (hΦ p.1) (hΨ p.2)

private lemma mvPolyTruncEq_pow {j : ℕ} {n : ℕ}
    {Φ₁ Φ₂ : MvPolynomial (Fin n) (Polynomial ℝ)} (h : MvPolyTruncEq j Φ₁ Φ₂) :
    ∀ k : ℕ, MvPolyTruncEq j (Φ₁ ^ k) (Φ₂ ^ k)
  | 0 => mvPolyTruncEq_refl j 1
  | k + 1 => by
      simpa only [pow_succ] using mvPolyTruncEq_mul (mvPolyTruncEq_pow h k) h

private lemma mvPolyTruncEq_sum {ι : Type*} {j : ℕ} {n : ℕ} (s : Finset ι)
    {Φ₁ Φ₂ : ι → MvPolynomial (Fin n) (Polynomial ℝ)}
    (h : ∀ i ∈ s, MvPolyTruncEq j (Φ₁ i) (Φ₂ i)) :
    MvPolyTruncEq j (∑ i ∈ s, Φ₁ i) (∑ i ∈ s, Φ₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyTruncEq_refl j 0
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact mvPolyTruncEq_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma mvPolyTruncEq_ringFastPolynomial {j : ℕ} {n : ℕ} (N : ℕ)
    {P Q : (Fin n → ℕ) → Polynomial ℝ}
    (h : ∀ ν, additiveFastDegree ν ≤ N → PolyTruncEq j (P ν) (Q ν)) :
    MvPolyTruncEq j (ringFastPolynomial N P) (ringFastPolynomial N Q) := by
  let S_fin : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  dsimp [ringFastPolynomial]
  refine mvPolyTruncEq_sum S_fin fun μ hμ => ?_
  have hdeg : additiveFastDegree (fun i => (μ i).val) ≤ N := by
    simpa [S_fin, additiveFastDegree] using hμ
  exact mvPolyTruncEq_monomial _ (h _ hdeg)

private lemma sum_formalCompMajorant_le_ringComposition (S : AdditiveBSpec)
    (J : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) {b : AdditiveFastIndex S → ℕ → ℝ}
    (hb0 : ∀ ν j, j ≤ J → 0 ≤ b ν j) (μ : AdditiveFastIndex S) :
    (∑ j ∈ Finset.range (J + 1), formalCompMajorant S b μ j * θ ^ j) ≤
      ringCompositionCoefficient (residualFieldMajorant S)
        (fun ν => ∑ j ∈ Finset.range (J + 1), b ν j * θ ^ j) μ := by
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  let TJ : MvPolynomial (Fin n) (Polynomial ℝ) :=
    ringFastPolynomial N (fun ν => realSlowPolynomial (b ν) J)
  let S_fin : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  have hterm_eq : ∀ j ∈ Finset.range (J + 1),
      formalCompMajorant S b μ j =
        (ringCompositionCoefficient (fun α => Polynomial.C (residualFieldMajorant S α))
          (fun ν => realSlowPolynomial (b ν) J) μ).coeff j := by
    intro j hj_mem
    have hj : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    let Tj : MvPolynomial (Fin n) (Polynomial ℝ) :=
      ringFastPolynomial N (fun ν => realSlowPolynomial (b ν) j)
    have hT : MvPolyTruncEq j Tj TJ :=
      mvPolyTruncEq_ringFastPolynomial N fun ν _ => polyTruncEq_realSlowPolynomial hj (b ν)
    have hEq1 : MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else Tj)
        (ringFastPolynomial N (fun α => Polynomial.C (residualFieldMajorant S α))) =
        ∑ v ∈ S_fin,
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val))
            (Polynomial.C (residualFieldMajorant S (fun i => (v i).val))) *
          Tj ^ (v (Fin.last n)).val := by
      change (MvPolynomial.eval₂Hom MvPolynomial.C _
        (∑ v ∈ S_fin, MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
          (Polynomial.C (residualFieldMajorant S (fun i => (v i).val))))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact eval₂Hom_fastLast_monomial_ring Tj
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (Polynomial.C (residualFieldMajorant S (fun i => (v i).val)))
    have hEq2 : MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else TJ)
        (ringFastPolynomial N (fun α => Polynomial.C (residualFieldMajorant S α))) =
        ∑ v ∈ S_fin,
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val))
            (Polynomial.C (residualFieldMajorant S (fun i => (v i).val))) *
          TJ ^ (v (Fin.last n)).val := by
      change (MvPolynomial.eval₂Hom MvPolynomial.C _
        (∑ v ∈ S_fin, MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
          (Polynomial.C (residualFieldMajorant S (fun i => (v i).val))))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact eval₂Hom_fastLast_monomial_ring TJ
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (Polynomial.C (residualFieldMajorant S (fun i => (v i).val)))
    have hTrunc : MvPolyTruncEq j
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else Tj)
          (ringFastPolynomial N (fun α => Polynomial.C (residualFieldMajorant S α))))
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else TJ)
          (ringFastPolynomial N (fun α => Polynomial.C (residualFieldMajorant S α)))) := by
      rw [hEq1, hEq2]
      refine mvPolyTruncEq_sum S_fin fun v _ => ?_
      exact mvPolyTruncEq_mul (mvPolyTruncEq_refl j _) (mvPolyTruncEq_pow hT _)
    exact hTrunc m j le_rfl
  have hsum_eq : (∑ j ∈ Finset.range (J + 1), formalCompMajorant S b μ j * θ ^ j) =
      evalTrunc J θ
        (ringCompositionCoefficient (fun α => Polynomial.C (residualFieldMajorant S α))
          (fun ν => realSlowPolynomial (b ν) J) μ) := by
    dsimp [evalTrunc]
    exact Finset.sum_congr rfl fun j hj => by rw [hterm_eq j hj]
  rw [hsum_eq]
  let β : AdditiveFastIndex S → ℝ :=
    fun ν => ∑ j ∈ Finset.range (J + 1), b ν j * θ ^ j
  have hTJ_eval : MvPolyEvalTruncLe J θ TJ (ringFastPolynomial N β) := by
    refine mvPolyEvalTruncLe_ringFastPolynomial hθ N (fun ν _ j => ?_) (fun ν _ => ?_)
    · rw [realSlowPolynomial_coeff]
      split_ifs with hj
      · exact hb0 ν j hj
      · exact le_rfl
    · exact (evalTrunc_realSlowPolynomial J θ (b ν)).le
  have hEqPoly : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else TJ)
      (ringFastPolynomial N (fun α => Polynomial.C (residualFieldMajorant S α))) =
      ∑ v ∈ S_fin,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val))
          (Polynomial.C (residualFieldMajorant S (fun i => (v i).val))) *
        TJ ^ (v (Fin.last n)).val := by
    change (MvPolynomial.eval₂Hom MvPolynomial.C _
      (∑ v ∈ S_fin, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (Polynomial.C (residualFieldMajorant S (fun i => (v i).val))))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact eval₂Hom_fastLast_monomial_ring TJ
      (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
      (Polynomial.C (residualFieldMajorant S (fun i => (v i).val)))
  have hEqReal : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else ringFastPolynomial N β)
      (ringFastPolynomial N (residualFieldMajorant S)) =
      ∑ v ∈ S_fin,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val))
          (residualFieldMajorant S (fun i => (v i).val)) *
        (ringFastPolynomial N β) ^ (v (Fin.last n)).val := by
    change (MvPolynomial.eval₂Hom MvPolynomial.C _
      (∑ v ∈ S_fin, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (residualFieldMajorant S (fun i => (v i).val)))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact eval₂Hom_fastLast_monomial_ring (ringFastPolynomial N β)
      (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
      (residualFieldMajorant S (fun i => (v i).val))
  have hCompEval : MvPolyEvalTruncLe J θ
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else TJ)
        (ringFastPolynomial N (fun α => Polynomial.C (residualFieldMajorant S α))))
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else ringFastPolynomial N β)
        (ringFastPolynomial N (residualFieldMajorant S))) := by
    rw [hEqPoly, hEqReal]
    refine mvPolyEvalTruncLe_sum S_fin fun v _ => ?_
    let α := fun i => (v i).val
    have hF_nonneg : PolyNonneg (Polynomial.C (residualFieldMajorant S α)) := by
      intro j
      by_cases hj : j = 0
      · subst hj; simpa using residualFieldMajorant_nonneg S α
      · simp [Polynomial.coeff_C_of_ne_zero hj]
    exact mvPolyEvalTruncLe_mul hθ
      (mvPolyEvalTruncLe_monomial hθ _ hF_nonneg (evalTrunc_C J θ _).le)
      (mvPolyEvalTruncLe_pow hθ hTJ_eval _)
  exact hCompEval.2.2 m

private lemma sum_formalDriftMajorant_le_ringConvolution (S : AdditiveBSpec)
    (J : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) {b bc : AdditiveFastIndex S → ℕ → ℝ}
    (hb0 : ∀ ν j, j ≤ J → 0 ≤ b ν j) (hbc0 : ∀ ν j, j ≤ J → 0 ≤ bc ν j)
    (μ : AdditiveFastIndex S) :
    (∑ j ∈ Finset.range (J + 1), formalDriftMajorant S b bc μ j * θ ^ j) ≤
      ringConvolutionCoefficient
        (fun ν => ∑ j ∈ Finset.range (J + 1), b ν j * θ ^ j)
        (fun ν => ∑ j ∈ Finset.range (J + 1), bc ν j * θ ^ j) μ := by
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  have hterm_eq : ∀ j ∈ Finset.range (J + 1),
      formalDriftMajorant S b bc μ j =
        (ringConvolutionCoefficient (fun ν => realSlowPolynomial (b ν) J)
          (fun ν => realSlowPolynomial (bc ν) J) μ).coeff j := by
    intro j hj_mem
    have hj : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have h1 : MvPolyTruncEq j
        (ringFastPolynomial N (fun ν => realSlowPolynomial (b ν) j))
        (ringFastPolynomial N (fun ν => realSlowPolynomial (b ν) J)) :=
      mvPolyTruncEq_ringFastPolynomial N fun ν _ => polyTruncEq_realSlowPolynomial hj (b ν)
    have h2 : MvPolyTruncEq j
        (ringFastPolynomial N (fun ν => realSlowPolynomial (bc ν) j))
        (ringFastPolynomial N (fun ν => realSlowPolynomial (bc ν) J)) :=
      mvPolyTruncEq_ringFastPolynomial N fun ν _ => polyTruncEq_realSlowPolynomial hj (bc ν)
    exact (mvPolyTruncEq_mul h1 h2) m j le_rfl
  have hsum_eq : (∑ j ∈ Finset.range (J + 1), formalDriftMajorant S b bc μ j * θ ^ j) =
      evalTrunc J θ
        (ringConvolutionCoefficient (fun ν => realSlowPolynomial (b ν) J)
          (fun ν => realSlowPolynomial (bc ν) J) μ) := by
    dsimp [evalTrunc]
    exact Finset.sum_congr rfl fun j hj => by rw [hterm_eq j hj]
  rw [hsum_eq]
  have h1 : MvPolyEvalTruncLe J θ
      (ringFastPolynomial N (fun ν => realSlowPolynomial (b ν) J))
      (ringFastPolynomial N (fun ν => ∑ j ∈ Finset.range (J + 1), b ν j * θ ^ j)) := by
    refine mvPolyEvalTruncLe_ringFastPolynomial hθ N (fun ν _ j => ?_) (fun ν _ => ?_)
    · rw [realSlowPolynomial_coeff]
      split_ifs with hj
      · exact hb0 ν j hj
      · exact le_rfl
    · exact (evalTrunc_realSlowPolynomial J θ (b ν)).le
  have h2 : MvPolyEvalTruncLe J θ
      (ringFastPolynomial N (fun ν => realSlowPolynomial (bc ν) J))
      (ringFastPolynomial N (fun ν => ∑ j ∈ Finset.range (J + 1), bc ν j * θ ^ j)) := by
    refine mvPolyEvalTruncLe_ringFastPolynomial hθ N (fun ν _ j => ?_) (fun ν _ => ?_)
    · rw [realSlowPolynomial_coeff]
      split_ifs with hj
      · exact hbc0 ν j hj
      · exact le_rfl
    · exact (evalTrunc_realSlowPolynomial J θ (bc ν)).le
  exact (mvPolyEvalTruncLe_mul hθ h1 h2).2.2 m

private def θ_formal (S : AdditiveBSpec) (K : ℕ) : ℝ :=
  1 / (2 * (slowEulerFactor S K + 1))

private lemma θ_formal_pos (S : AdditiveBSpec) (K : ℕ) : 0 < θ_formal S K := by
  have heul := slowEulerFactor_pos S K
  dsimp [θ_formal]
  positivity

private lemma θ_formal_mul_slowEulerFactor_le (S : AdditiveBSpec) (K : ℕ) :
    θ_formal S K * slowEulerFactor S K ≤ 1 / 2 := by
  have heul := slowEulerFactor_pos S K
  dsimp [θ_formal]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

private def β_formal (S : AdditiveBSpec) (K J : ℕ) (kind : Bool) (μ : AdditiveFastIndex S) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), formalMajorantCoeffs S K kind μ j * (θ_formal S K) ^ j

private lemma β_formal_nonneg (S : AdditiveBSpec) (K J : ℕ)
    (kind : Bool) (μ : AdditiveFastIndex S) :
    0 ≤ β_formal S K J kind μ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (formalMajorantCoeffs_nonneg S K j kind μ)
    (pow_nonneg (θ_formal_pos S K).le j)

private lemma β_formal_zero (S : AdditiveBSpec) (K J : ℕ) (kind : Bool) :
    β_formal S K J kind 0 = 0 := by
  simp [β_formal, formalMajorantCoeffs_zero]

private lemma β_formal_support_true (S : AdditiveBSpec) (K J : ℕ)
    (μ : AdditiveFastIndex S) (himb : additiveImbalance S μ = 0) :
    β_formal S K J true μ = 0 := by
  dsimp [β_formal]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(formalMajorantCoeffs_support_private S K true μ j).1 rfl himb, zero_mul]

private lemma β_formal_support_false (S : AdditiveBSpec) (K J : ℕ)
    (μ : AdditiveFastIndex S)
    (hcond : ¬(additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ)) :
    β_formal S K J false μ = 0 := by
  dsimp [β_formal]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(formalMajorantCoeffs_support_private S K false μ j).2 rfl hcond, zero_mul]

open Classical in
private theorem β_formal_false_le (S : AdditiveBSpec) (K J : ℕ) (μ : AdditiveFastIndex S) :
    β_formal S K J false μ ≤
      if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        ringCompositionCoefficient (residualFieldMajorant S)
          (fun ν => if ν < μ then β_formal S K J true ν else 0) μ
      else 0 := by
  by_cases hcond : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
  · simp only [hcond, and_self, ↓reduceIte]
    let b_low : AdditiveFastIndex S → ℕ → ℝ :=
      fun ν j => if ν < μ then formalMajorantCoeffs S K true ν j else 0
    have hb_low0 : ∀ ν j, j ≤ J → 0 ≤ b_low ν j := by
      intro ν j _; dsimp [b_low]; split_ifs
      · exact formalMajorantCoeffs_nonneg S K j true ν
      · exact le_rfl
    have hterm_eq : ∀ j ∈ Finset.range (J + 1),
        formalMajorantCoeffs S K false μ j = formalCompMajorant S b_low μ j := by
      intro j _
      rw [formalMajorantCoeffs_eq_next S K false μ j]
      dsimp [formalMajorantNext]
      simp only [hcond, and_self, ↓reduceIte]
      dsimp [formalCompMajorant]
      apply congrArg (fun P : Polynomial ℝ => P.coeff j)
      refine ringCompositionCoefficient_congr_lt _ _ _ μ ?_ ?_ ?_ ?_
      · intro α hα
        rw [residualFieldMajorant_zero_of_pure S α hα, Polynomial.C_0]
      · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
      · have h0 : ∀ i, b_low 0 i = 0 := by
          intro i; dsimp [b_low]; split_ifs
          · exact formalMajorantCoeffs_zero S K true i
          · rfl
        simp [realSlowPolynomial, h0]
      · intro ν hν
        dsimp only [realSlowPolynomial]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [b_low]; simp [hν]
    have hsum_eq : β_formal S K J false μ =
        ∑ j ∈ Finset.range (J + 1), formalCompMajorant S b_low μ j * (θ_formal S K) ^ j := by
      dsimp [β_formal]
      exact Finset.sum_congr rfl fun j hj => by rw [hterm_eq j hj]
    rw [hsum_eq]
    have hle := sum_formalCompMajorant_le_ringComposition S J (θ_formal_pos S K).le hb_low0 μ
    have hβ_eq : (fun ν => ∑ j ∈ Finset.range (J + 1), b_low ν j * (θ_formal S K) ^ j) =
        (fun ν => if ν < μ then β_formal S K J true ν else 0) := by
      funext ν
      dsimp [b_low, β_formal]
      split_ifs <;> simp
    rwa [hβ_eq] at hle
  · simp [hcond, β_formal_support_false S K J μ hcond]

open Classical in
private theorem β_formal_true_le (S : AdditiveBSpec) (K J : ℕ) (μ : AdditiveFastIndex S) :
    β_formal S K J true μ ≤
      if additiveImbalance S μ = 0 then 0 else
        (4 / |(additiveImbalance S μ : ℝ)|) *
          (ringCompositionCoefficient (residualFieldMajorant S)
            (fun ν => if ν < μ then β_formal S K J true ν else 0) μ +
            stateCauchyFactor S K *
              ringConvolutionCoefficient
                (fun ν => if ν < μ then β_formal S K J true ν else 0)
                (fun ν => if ν < μ then β_formal S K J false ν else 0) μ) := by
  by_cases himb : additiveImbalance S μ = 0
  · simp [himb, β_formal_support_true S K J μ himb]
  · simp only [himb, ↓reduceIte]
    let b_low : Bool → AdditiveFastIndex S → ℕ → ℝ :=
      fun k ν j => if ν < μ then formalMajorantCoeffs S K k ν j else 0
    have hb_low0 : ∀ k ν j, j ≤ J → 0 ≤ b_low k ν j := by
      intro k ν j _; dsimp [b_low]; split_ifs
      · exact formalMajorantCoeffs_nonneg S K j k ν
      · exact le_rfl
    have hb_low_zero : ∀ k i, b_low k 0 i = 0 := by
      intro k i; dsimp [b_low]; split_ifs
      · exact formalMajorantCoeffs_zero S K k i
      · rfl
    have hterm_eq : ∀ j ∈ Finset.range (J + 1),
        formalMajorantCoeffs S K true μ j =
          (2 / |(additiveImbalance S μ : ℝ)|) *
            (formalCompMajorant S (b_low true) μ j +
               stateCauchyFactor S K * formalDriftMajorant S (b_low true) (b_low false) μ j) +
          (if j = 0 then 0 else slowEulerFactor S K * formalMajorantCoeffs S K true μ (j - 1)) := by
      intro j _
      rw [formalMajorantCoeffs_eq_next S K true μ j]
      dsimp [formalMajorantNext]
      simp only [himb, ↓reduceIte]
      have hcomp_eq : formalCompMajorant S (formalMajorantCoeffs S K true) μ j =
          formalCompMajorant S (b_low true) μ j := by
        dsimp [formalCompMajorant]
        apply congrArg (fun P : Polynomial ℝ => P.coeff j)
        refine ringCompositionCoefficient_congr_lt _ _ _ μ ?_ ?_ ?_ ?_
        · intro α hα
          rw [residualFieldMajorant_zero_of_pure S α hα, Polynomial.C_0]
        · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
        · simp [realSlowPolynomial, hb_low_zero]
        · intro ν hν
          dsimp only [realSlowPolynomial]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [b_low]; simp [hν]
      have hdrift_eq : formalDriftMajorant S (formalMajorantCoeffs S K true)
          (formalMajorantCoeffs S K false) μ j =
          formalDriftMajorant S (b_low true) (b_low false) μ j := by
        dsimp [formalDriftMajorant]
        apply congrArg (fun P : Polynomial ℝ => P.coeff j)
        refine ringConvolutionCoefficient_congr_lt _ _ _ _ μ ?_ ?_ ?_ ?_ ?_ ?_
        · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
        · simp [realSlowPolynomial, hb_low_zero]
        · simp [realSlowPolynomial, formalMajorantCoeffs_zero]
        · simp [realSlowPolynomial, hb_low_zero]
        · intro ν hν
          dsimp only [realSlowPolynomial]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [b_low]; simp [hν]
        · intro ν hν
          dsimp only [realSlowPolynomial]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [b_low]; simp [hν]
      rw [hcomp_eq, hdrift_eq]
    have hsum_split : β_formal S K J true μ =
        (2 / |(additiveImbalance S μ : ℝ)|) *
          ((∑ j ∈ Finset.range (J + 1), formalCompMajorant S (b_low true) μ j * (θ_formal S K) ^ j) +
            stateCauchyFactor S K *
              (∑ j ∈ Finset.range (J + 1),
                formalDriftMajorant S (b_low true) (b_low false) μ j * (θ_formal S K) ^ j)) +
        ∑ j ∈ Finset.range (J + 1),
          (if j = 0 then 0 else slowEulerFactor S K * formalMajorantCoeffs S K true μ (j - 1)) *
            (θ_formal S K) ^ j := by
      dsimp [β_formal]
      have h1 : ∀ j ∈ Finset.range (J + 1),
          formalMajorantCoeffs S K true μ j * (θ_formal S K) ^ j =
            (2 / |(additiveImbalance S μ : ℝ)|) *
              (formalCompMajorant S (b_low true) μ j * (θ_formal S K) ^ j +
                stateCauchyFactor S K *
                  (formalDriftMajorant S (b_low true) (b_low false) μ j * (θ_formal S K) ^ j)) +
            (if j = 0 then 0 else slowEulerFactor S K * formalMajorantCoeffs S K true μ (j - 1)) *
              (θ_formal S K) ^ j := by
        intro j hj
        rw [hterm_eq j hj]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have heuler_sum : (∑ j ∈ Finset.range (J + 1),
        (if j = 0 then 0 else slowEulerFactor S K * formalMajorantCoeffs S K true μ (j - 1)) *
          (θ_formal S K) ^ j) ≤ (1 / 2) * β_formal S K J true μ := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_one_ne_zero,
        Nat.add_sub_cancel]
      have hfactor : (∑ k ∈ Finset.range J,
          slowEulerFactor S K * formalMajorantCoeffs S K true μ k * (θ_formal S K) ^ (k + 1)) =
          (θ_formal S K * slowEulerFactor S K) *
            (∑ k ∈ Finset.range J, formalMajorantCoeffs S K true μ k * (θ_formal S K) ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]
        ring
      rw [hfactor]
      have hsub_sum : (∑ k ∈ Finset.range J,
          formalMajorantCoeffs S K true μ k * (θ_formal S K) ^ k) ≤ β_formal S K J true μ := by
        dsimp [β_formal]
        rw [Finset.sum_range_succ]
        have hlast : 0 ≤ formalMajorantCoeffs S K true μ J * (θ_formal S K) ^ J :=
          mul_nonneg (formalMajorantCoeffs_nonneg S K J true μ)
            (pow_nonneg (θ_formal_pos S K).le J)
        linarith
      exact mul_le_mul (θ_formal_mul_slowEulerFactor_le S K) hsub_sum
        (Finset.sum_nonneg fun k _ => mul_nonneg (formalMajorantCoeffs_nonneg S K k true μ)
          (pow_nonneg (θ_formal_pos S K).le k))
        (by norm_num)
    have hcomp_le := sum_formalCompMajorant_le_ringComposition S J (θ_formal_pos S K).le
      (hb_low0 true) μ
    have hdrift_le := sum_formalDriftMajorant_le_ringConvolution S J (θ_formal_pos S K).le
      (hb_low0 true) (hb_low0 false) μ
    have hβ_true : (fun ν => ∑ j ∈ Finset.range (J + 1), b_low true ν j * (θ_formal S K) ^ j) =
        (fun ν => if ν < μ then β_formal S K J true ν else 0) := by
      funext ν
      dsimp [b_low, β_formal]
      split_ifs <;> simp
    have hβ_false : (fun ν => ∑ j ∈ Finset.range (J + 1), b_low false ν j * (θ_formal S K) ^ j) =
        (fun ν => if ν < μ then β_formal S K J false ν else 0) := by
      funext ν
      dsimp [b_low, β_formal]
      split_ifs <;> simp
    rw [hβ_true] at hcomp_le hdrift_le
    rw [hβ_false] at hdrift_le
    have himb_pos : 0 < |(additiveImbalance S μ : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr himb)
    have hsc_nonneg := (stateCauchyFactor_pos S K).le
    have hcomb : (2 / |(additiveImbalance S μ : ℝ)|) *
        ((∑ j ∈ Finset.range (J + 1), formalCompMajorant S (b_low true) μ j * (θ_formal S K) ^ j) +
          stateCauchyFactor S K *
            (∑ j ∈ Finset.range (J + 1),
              formalDriftMajorant S (b_low true) (b_low false) μ j * (θ_formal S K) ^ j)) ≤
        (2 / |(additiveImbalance S μ : ℝ)|) *
          (ringCompositionCoefficient (residualFieldMajorant S)
            (fun ν => if ν < μ then β_formal S K J true ν else 0) μ +
            stateCauchyFactor S K *
              ringConvolutionCoefficient
                (fun ν => if ν < μ then β_formal S K J true ν else 0)
                (fun ν => if ν < μ then β_formal S K J false ν else 0) μ) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hcomp_le (mul_le_mul_of_nonneg_left hdrift_le hsc_nonneg))
        (by positivity)
    have htwo_four : (4 / |(additiveImbalance S μ : ℝ)|) *
        (ringCompositionCoefficient (residualFieldMajorant S)
          (fun ν => if ν < μ then β_formal S K J true ν else 0) μ +
          stateCauchyFactor S K *
            ringConvolutionCoefficient
              (fun ν => if ν < μ then β_formal S K J true ν else 0)
              (fun ν => if ν < μ then β_formal S K J false ν else 0) μ) =
        2 * ((2 / |(additiveImbalance S μ : ℝ)|) *
          (ringCompositionCoefficient (residualFieldMajorant S)
            (fun ν => if ν < μ then β_formal S K J true ν else 0) μ +
            stateCauchyFactor S K *
              ringConvolutionCoefficient
                (fun ν => if ν < μ then β_formal S K J true ν else 0)
                (fun ν => if ν < μ then β_formal S K J false ν else 0) μ)) := by ring
    linarith [hsum_split, heuler_sum, hcomb, htwo_four]

/-! ## Section 5: Fixed-Side Summability of the Recursive Majorant and Gevrey Assembly -/

private def residualLeftPart {S : AdditiveBSpec} (μ : AdditiveFastIndex S) : Fin S.left.count → ℕ :=
  fun i => μ (Fin.castAdd S.right.count i)

private def residualRightPart {S : AdditiveBSpec} (μ : AdditiveFastIndex S) : Fin S.right.count → ℕ :=
  fun j => μ (Fin.natAdd S.left.count j)

private def realFastPolynomial {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
      (c (fun i => (μ i).val))

private def residualCompositionMajorant (S : AdditiveBSpec) (β : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) : ℝ :=
  let N := additiveFastDegree μ
  ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (S.left.count + S.right.count + 1) =>
      if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
      else realFastPolynomial N β)) (realFastPolynomial N (residualFieldMajorant S))).coeff
    (Finsupp.equivFunOnFinite.symm μ)

private def residualDriftMajorant (S : AdditiveBSpec) (β βc : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) : ℝ :=
  (realFastPolynomial (additiveFastDegree μ) β *
      realFastPolynomial (additiveFastDegree μ) βc).coeff (Finsupp.equivFunOnFinite.symm μ)

open Classical in
private def residualRecursiveBound (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ) :
    AdditiveFastIndex S → ℝ × ℝ :=
  (wellFounded_lt (α := AdditiveFastIndex S)).fix fun μ rec =>
    let β : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
    let βc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
    (if additiveImbalance S μ ≠ 0 then
        J μ * (residualCompositionMajorant S β μ + cauchy μ * residualDriftMajorant S β βc μ)
      else 0,
     if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        residualCompositionMajorant S β μ else 0)

private lemma additiveFastDegree_lt_of_lt {S : AdditiveBSpec} {ν μ : AdditiveFastIndex S}
    (h : ν < μ) : additiveFastDegree ν < additiveFastDegree μ := by
  rw [Pi.lt_def] at h
  exact Finset.sum_lt_sum (fun i _ => h.1 i) (let ⟨i, hi⟩ := h.2; ⟨i, Finset.mem_univ i, hi⟩)

private theorem sum_coeff_mul_le_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : ∀ a, 0 ≤ P.coeff a)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (s : Finset (Fin n →₀ ℕ)) :
    ∑ a ∈ s, P.coeff a * ∏ j, y j ^ a j ≤ MvPolynomial.eval y P := by
  have hterm : ∀ a : Fin n →₀ ℕ, 0 ≤ P.coeff a * ∏ j, y j ^ a j := by
    intro a
    refine mul_nonneg (hP a) ?_
    exact Finset.prod_nonneg fun j _ => pow_nonneg (hy j) (a j)
  have hdrop :
      ∑ a ∈ s ∩ P.support, P.coeff a * ∏ j, y j ^ a j =
        ∑ a ∈ s, P.coeff a * ∏ j, y j ^ a j := by
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro a ha hnot
    have ha0 : P.coeff a = 0 :=
      MvPolynomial.notMem_support_iff.mp fun hmem => hnot (Finset.mem_inter.mpr ⟨ha, hmem⟩)
    rw [ha0, zero_mul]
  rw [← hdrop, MvPolynomial.eval_eq']
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
  intro a _ _
  exact hterm a

private lemma geomSum_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i ≤ (1 - x)⁻¹ := by
  have hmul : (∑ i ∈ Finset.range n, x ^ i) * (1 - x) = 1 - x ^ n := geom_sum_mul_neg x n
  have hpos : 0 < 1 - x := by linarith
  have hnum : 1 - x ^ n ≤ 1 := by
    have : 0 ≤ x ^ n := pow_nonneg hx0 n
    linarith
  calc
    ∑ i ∈ Finset.range n, x ^ i
        = (∑ i ∈ Finset.range n, x ^ i) * ((1 - x) * (1 - x)⁻¹) := by
          rw [mul_inv_cancel₀ hpos.ne', mul_one]
    _ = ((∑ i ∈ Finset.range n, x ^ i) * (1 - x)) * (1 - x)⁻¹ := by rw [mul_assoc]
    _ = (1 - x ^ n) * (1 - x)⁻¹ := by rw [hmul]
    _ ≤ 1 * (1 - x)⁻¹ :=
      mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hpos.le)
    _ = (1 - x)⁻¹ := by rw [one_mul]

private lemma geomSum_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i ≤ 2 := by
  have hx1 : x < 1 := lt_of_le_of_lt hx (by norm_num)
  have hle := geomSum_le_inv hx0 hx1 n
  have hpos : 0 < 1 - x := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
    (inv_le_inv₀ hpos (by norm_num)).mpr hhalf
  have htwo : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
  exact hle.trans (hinv.trans_eq htwo)

private lemma half_of_twice_le {c r a : ℝ} (hr : 0 < r) (h : 2 * c * a ≤ r) :
    c * a / r ≤ 1 / 2 := by
  rw [div_le_iff₀ hr]
  linarith

private theorem eval_residualComposition_le (S : AdditiveBSpec) (N : ℕ) (β : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (y : Fin (S.left.count + S.right.count) → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hyc : ∀ j, 2 * residualCauchyConstant S * y j ≤ S.profileRadius) (Z : ℝ)
    (hZ : MvPolynomial.eval y (realFastPolynomial N β) ≤ Z)
    (hZc : 2 * residualCauchyConstant S * Z ≤ S.stateRadius) :
    MvPolynomial.eval y ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β)) (realFastPolynomial N (residualFieldMajorant S))) ≤
      2 * S.field.bound *
        ((∏ j, (1 - residualCauchyConstant S * y j / S.profileRadius)⁻¹) - 1) := by
  classical
  let n : ℕ := S.left.count + S.right.count
  let c : ℝ := residualCauchyConstant S
  let ρ : ℝ := S.profileRadius
  let r : ℝ := S.stateRadius
  let B : ℝ := S.field.bound
  have hρ : 0 < ρ := S.profileRadius_positive
  have hr : 0 < r := S.stateRadius_positive
  have hB : 0 < B := S.field.bound_positive
  have hc : 0 < c := by
    unfold c residualCauchyConstant
    have hexp : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hnat : (0 : ℝ) < ((S.left.count + S.right.count + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (S.left.count + S.right.count)
    positivity
  let T : MvPolynomial (Fin n) ℝ := realFastPolynomial N β
  let Z' : ℝ := MvPolynomial.eval y T
  let z : Fin (n + 1) → ℝ := fun i => if h : (i : ℕ) < n then y ⟨i, h⟩ else Z'
  let x : Fin n → ℝ := fun j => c * y j / ρ
  let w : ℝ := c * Z' / r
  have hcast (j : Fin n) : Fin.castSucc j = Fin.castAdd 1 j := by
    unfold Fin.castSucc
    rfl
  have hZ'0 : 0 ≤ Z' := by
    unfold Z' T realFastPolynomial
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_nonneg ?_
    intro μ _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
    refine mul_nonneg (hβ _) ?_
    refine Finset.prod_nonneg ?_
    intro i _
    exact pow_nonneg (hy i) _
  have hZ'Z : Z' ≤ Z := hZ
  have hx0 : ∀ j, 0 ≤ x j := fun j => div_nonneg (mul_nonneg hc.le (hy j)) hρ.le
  have hx_le : ∀ j, x j ≤ 1 / 2 := fun j => half_of_twice_le hρ (hyc j)
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg hc.le hZ'0) hr.le
  have hw_le : w ≤ 1 / 2 := by
    have hmul : c * Z' ≤ c * Z := mul_le_mul_of_nonneg_left hZ'Z hc.le
    have hdiv : c * Z' / r ≤ c * Z / r := div_le_div_of_nonneg_right hmul hr.le
    exact hdiv.trans (half_of_twice_le hr hZc)
  have hz_fast (j : Fin n) : z (Fin.castSucc j) = y j := by
    have hlt : ((Fin.castSucc j : Fin (n + 1)) : ℕ) < n := j.isLt
    simp [z, hcast]
  have hz_last : z (Fin.last n) = Z' := by
    simp [z, Fin.last]
  let formula : (Fin (n + 1) → Fin (N + 1)) → ℝ := fun μ =>
    B * (∏ j : Fin n, x j ^ (μ (Fin.castSucc j)).val) * w ^ (μ (Fin.last n)).val
  have hformula0 : ∀ μ, 0 ≤ formula μ := by
    intro μ
    unfold formula
    refine mul_nonneg (mul_nonneg hB.le ?_) (pow_nonneg hw0 _)
    exact Finset.prod_nonneg fun j _ => pow_nonneg (hx0 j) _
  have hx_mul (j : Fin n) : (c / ρ) * y j = x j := by
    unfold x
    rw [div_mul_eq_mul_div₀]
  have hw_mul : (c / r) * Z' = w := by
    unfold w
    rw [div_mul_eq_mul_div₀]
  have hpow_fast (j : Fin n) (e : ℕ) : (c / ρ) ^ e * y j ^ e = x j ^ e := by
    rw [← mul_pow, hx_mul]
  have hpow_state (k : ℕ) : (c / r) ^ k * Z' ^ k = w ^ k := by
    rw [← mul_pow, hw_mul]
  have hprod_pow (e : Fin n → ℕ) :
      (c / ρ) ^ (∑ j, e j) * ∏ j, y j ^ e j = ∏ j, x j ^ e j := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    exact hpow_fast j (e j)
  have hclosed (μ : Fin (n + 1) → Fin (N + 1)) :
      B * (c / ρ) ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) *
          (c / r) ^ (μ (Fin.last n)).val * ∏ i, z i ^ (μ i).val =
        formula μ := by
    rw [Fin.prod_univ_castSucc (fun i => z i ^ (μ i).val)]
    simp only [hz_fast, hz_last]
    have hs := hprod_pow (fun j => (μ (Fin.castSucc j)).val)
    have hk := hpow_state (μ (Fin.last n)).val
    calc
      B * (c / ρ) ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) *
            (c / r) ^ (μ (Fin.last n)).val *
            ((∏ j : Fin n, y j ^ (μ (Fin.castSucc j)).val) * Z' ^ (μ (Fin.last n)).val)
          = B * ((c / ρ) ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) *
              ∏ j : Fin n, y j ^ (μ (Fin.castSucc j)).val) *
            ((c / r) ^ (μ (Fin.last n)).val * Z' ^ (μ (Fin.last n)).val) := by ring
      _ = B * (∏ j : Fin n, x j ^ (μ (Fin.castSucc j)).val) * w ^ (μ (Fin.last n)).val := by
        rw [hs, hk]
      _ = formula μ := by simp [formula, mul_assoc]
  let fastZero : (Fin (n + 1) → Fin (N + 1)) → Prop :=
    fun μ => ∀ j : Fin n, μ (Fin.castSucc j) = 0
  have hzero_iff (μ : Fin (n + 1) → Fin (N + 1)) :
      fastZero μ ↔ ∀ j : Fin n, (μ (Fin.castAdd 1 j)).val = 0 := by
    constructor <;> intro h j
    · simpa [hcast] using congr_arg Fin.val (h j)
    · exact Fin.ext (by simpa [hcast] using h j)
  have hmon (μ : Fin (n + 1) → Fin (N + 1)) :
      MvPolynomial.eval z (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
          (residualFieldMajorant S (fun i => (μ i).val))) =
        if fastZero μ then 0 else formula μ := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    by_cases hμ : fastZero μ
    · have hcond : ∀ j : Fin n, (fun i => (μ i).val) (Fin.castAdd 1 j) = 0 :=
        (hzero_iff μ).mp hμ
      unfold residualFieldMajorant
      rw [ite_eq_left hcond, ite_eq_left hμ]
      simp
    · have hcond : ¬ ∀ j : Fin n, (fun i => (μ i).val) (Fin.castAdd 1 j) = 0 :=
        fun hall => hμ ((hzero_iff μ).mpr hall)
      unfold residualFieldMajorant
      rw [ite_eq_right hcond, ite_eq_right hμ]
      have hcl := hclosed μ
      simp_rw [hcast] at hcl
      simpa [mul_assoc] using hcl
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂]
  have hid : ((MvPolynomial.eval y).comp MvPolynomial.C) = RingHom.id ℝ := by
    ext a
    simp
  rw [hid, MvPolynomial.eval₂_id]
  have hz_eval :
      (fun i : Fin (n + 1) =>
        MvPolynomial.eval y (if h : (i : ℕ) < n then MvPolynomial.X ⟨i, h⟩ else T)) = z := by
    funext i
    by_cases h : (i : ℕ) < n
    · simp [z, h, MvPolynomial.eval_X]
    · simp [z, h, T, Z']
  rw [hz_eval]
  rw [realFastPolynomial, MvPolynomial.eval_sum]
  let deg : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  have heval :
      ∑ μ ∈ deg, MvPolynomial.eval z (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
          (residualFieldMajorant S (fun i => (μ i).val))) =
        ∑ μ ∈ deg.filter fun μ => ¬ fastZero μ, formula μ := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.sum_filter (fun μ => ¬ fastZero μ) formula).symm
    intro μ _
    rw [hmon μ, ← ite_not]
  rw [heval]
  have hsub :
      (deg.filter fun μ => ¬ fastZero μ) ⊆ Finset.univ.filter fun μ => ¬ fastZero μ := by
    intro μ hμ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
    exact hμ.2
  have hle_box :
      ∑ μ ∈ deg.filter fun μ => ¬ fastZero μ, formula μ ≤
        ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun μ _ _ => hformula0 μ
  let Sj : Fin n → ℝ := fun j => ∑ a : Fin (N + 1), x j ^ a.val
  let Sw : ℝ := ∑ a : Fin (N + 1), w ^ a.val
  have hSj_range (j : Fin n) : Sj j = ∑ i ∈ Finset.range (N + 1), x j ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => x j ^ i) (N + 1)
  have hSw_range : Sw = ∑ i ∈ Finset.range (N + 1), w ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => w ^ i) (N + 1)
  have hSj_ge (j : Fin n) : 1 ≤ Sj j := by
    rw [hSj_range, Finset.sum_range_succ']
    simp only [pow_zero]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => pow_nonneg (hx0 j) _)
  have hSj_le (j : Fin n) : Sj j ≤ (1 - x j)⁻¹ := by
    rw [hSj_range]
    exact geomSum_le_inv (hx0 j) (lt_of_le_of_lt (hx_le j) (by norm_num)) (N + 1)
  have hSw_nonneg : 0 ≤ Sw := by
    rw [hSw_range]
    exact Finset.sum_nonneg fun _ _ => pow_nonneg hw0 _
  have hSw_le : Sw ≤ 2 := by
    rw [hSw_range]
    exact geomSum_le_two hw0 hw_le (N + 1)
  have hfast_sum :
      ∑ a : Fin n → Fin (N + 1), ∏ j, x j ^ (a j).val = ∏ j, Sj j := by
    simpa [Sj, Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin (N + 1))))
        (fun j (t : Fin (N + 1)) => x j ^ t.val)).symm
  have hSw_fin : ∑ k : Fin (N + 1), w ^ k.val = Sw := by
    rw [hSw_range, ← Fin.sum_univ_eq_sum_range (fun i => w ^ i) (N + 1)]
  have hbox :
      ∑ μ : Fin (n + 1) → Fin (N + 1), formula μ = B * (∏ j, Sj j) * Sw := by
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Fin (N + 1))) formula]
    have hsnoc (p : Fin (N + 1) × (Fin n → Fin (N + 1))) :
        (Fin.snocEquiv (fun _ => Fin (N + 1))) p = Fin.snoc p.2 p.1 := by
      funext i
      rfl
    simp_rw [hsnoc, Fintype.sum_prod_type]
    have hterm :
        ∀ k : Fin (N + 1), ∀ a : Fin n → Fin (N + 1),
          formula (Fin.snoc a k) =
            B * (∏ j, x j ^ (a j).val) * w ^ k.val := by
      intro k a
      simp [formula, Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hterm]
    have hpull :
        ∑ k : Fin (N + 1), ∑ a : Fin n → Fin (N + 1),
            B * (∏ j, x j ^ (a j).val) * w ^ k.val =
          (∑ a : Fin n → Fin (N + 1), B * ∏ j, x j ^ (a j).val) *
            ∑ k : Fin (N + 1), w ^ k.val := by
      have hinner :
          ∑ k : Fin (N + 1), ∑ a : Fin n → Fin (N + 1),
              B * (∏ j, x j ^ (a j).val) * w ^ k.val =
            ∑ k : Fin (N + 1),
              (∑ a : Fin n → Fin (N + 1), B * ∏ j, x j ^ (a j).val) * w ^ k.val := by
        refine Finset.sum_congr rfl ?_
        intro k _
        simpa [mul_assoc] using
          (Finset.sum_mul (Finset.univ : Finset (Fin n → Fin (N + 1)))
            (fun a => B * ∏ j, x j ^ (a j).val) (w ^ k.val)).symm
      rw [hinner, ← Finset.mul_sum]
    rw [hpull, ← Finset.mul_sum, hfast_sum, hSw_fin]
  let e : Fin (N + 1) → Fin (n + 1) → Fin (N + 1) :=
    fun k => Fin.snoc (fun _ : Fin n => (0 : Fin (N + 1))) k
  have hzero_sum : ∑ μ ∈ Finset.univ.filter fastZero, formula μ = B * Sw := by
    have hinj : Set.InjOn e (Finset.univ : Finset (Fin (N + 1))) := by
      intro a _ b _ h
      have := congr_fun h (Fin.last n)
      simpa [e, Fin.snoc_last] using this
    have himage : Finset.univ.filter fastZero = (Finset.univ : Finset (Fin (N + 1))).image e := by
      ext μ
      constructor
      · intro hμ
        refine Finset.mem_image.2 ⟨μ (Fin.last n), Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : (i : ℕ) < n
        · dsimp [e]
          rw [← Fin.castSucc_castLT i hi, Fin.snoc_castSucc]
          exact ((Finset.mem_filter.1 hμ).2 (Fin.castLT i hi)).symm
        · rw [Fin.eq_last_of_not_lt hi]
          simp [e, Fin.snoc_last]
      · intro hμ
        rcases Finset.mem_image.1 hμ with ⟨k, _, rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        intro j
        simp [e, Fin.snoc_castSucc]
    rw [himage, Finset.sum_image hinj]
    have htermk : ∀ k : Fin (N + 1), formula (e k) = B * w ^ k.val := by
      intro k
      simp [formula, e, Fin.snoc_castSucc, Fin.snoc_last, pow_zero, Finset.prod_const_one, mul_one]
    simp_rw [htermk, ← Finset.mul_sum]
    rfl
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1)))
      fastZero formula
  have hpos_sum :
      ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ =
        B * ((∏ j, Sj j) - 1) * Sw := by
    have hsum : ∑ μ ∈ Finset.univ.filter fastZero, formula μ +
        ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ =
        ∑ μ, formula μ := hsplit
    rw [hzero_sum, hbox] at hsum
    calc
      ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ
          = ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ + B * Sw - B * Sw := by
            ring
      _ = (B * Sw + ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ) - B * Sw := by
            ring
      _ = B * (∏ j, Sj j) * Sw - B * Sw := by rw [hsum]
      _ = B * ((∏ j, Sj j) - 1) * Sw := by ring
  have hprod_le : ∏ j, Sj j ≤ ∏ j, (1 - x j)⁻¹ := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro j _
      exact (hSj_ge j).trans' zero_le_one
    · intro j _
      exact hSj_le j
  have hprod_one : (1 : ℝ) ≤ ∏ j, Sj j := by
    rw [← Finset.prod_const_one]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro j _
      exact zero_le_one
    · intro j _
      exact hSj_ge j
  have hfinal :
      B * ((∏ j, Sj j) - 1) * Sw ≤
        2 * B * ((∏ j, (1 - x j)⁻¹) - 1) := by
    have hdiff : (∏ j, Sj j) - 1 ≤ (∏ j, (1 - x j)⁻¹) - 1 := by linarith
    have hdiff0 : 0 ≤ (∏ j, Sj j) - 1 := by linarith
    have hBdiff : 0 ≤ B * ((∏ j, Sj j) - 1) := mul_nonneg hB.le hdiff0
    have hscale : B * ((∏ j, Sj j) - 1) ≤ B * ((∏ j, (1 - x j)⁻¹) - 1) :=
      mul_le_mul_of_nonneg_left hdiff hB.le
    calc
      B * ((∏ j, Sj j) - 1) * Sw
          ≤ B * ((∏ j, Sj j) - 1) * 2 :=
            mul_le_mul_of_nonneg_left hSw_le hBdiff
      _ ≤ B * ((∏ j, (1 - x j)⁻¹) - 1) * 2 :=
            mul_le_mul_of_nonneg_right hscale (by norm_num)
      _ = 2 * B * ((∏ j, (1 - x j)⁻¹) - 1) := by ring
  have hgoal :
      ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ ≤
        2 * B * ((∏ j, (1 - x j)⁻¹) - 1) := by
    rw [hpos_sum]
    exact hfinal
  exact hle_box.trans hgoal

private theorem realFastPolynomial_coeff {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ) (m : Fin n →₀ ℕ) :
    (realFastPolynomial N c).coeff m = if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · simp only [hN, ↓reduceIte]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · simp only [hN, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [S] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

private theorem realFastPolynomial_coeff_nonneg {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ)
    (hc : ∀ ν, 0 ≤ c ν) (m : Fin n →₀ ℕ) :
    0 ≤ (realFastPolynomial N c).coeff m := by
  rw [realFastPolynomial_coeff]
  split_ifs with h
  · exact hc _
  · exact le_rfl

private theorem realFastPolynomial_coeff_mono {n : ℕ} {N N' : ℕ} (hN : N ≤ N')
    (c c' : (Fin n → ℕ) → ℝ) (hc : ∀ ν, 0 ≤ c ν) (hcc' : ∀ ν, c ν ≤ c' ν)
    (m : Fin n →₀ ℕ) :
    (realFastPolynomial N c).coeff m ≤ (realFastPolynomial N' c').coeff m := by
  rw [realFastPolynomial_coeff, realFastPolynomial_coeff]
  split_ifs with h1 h2
  · exact hcc' _
  · omega
  · exact (hc (fun i => m i)).trans (hcc' (fun i => m i))
  · exact le_rfl

private theorem coeff_mul_nonneg {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m) (m : Fin n →₀ ℕ) :
    0 ≤ (P * Q).coeff m := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (hP p.1) (hQ p.2)

private theorem coeff_mul_mono {n : ℕ} (P P' Q Q' : MvPolynomial (Fin n) ℝ)
    (hP : ∀ m, 0 ≤ P.coeff m) (hP' : ∀ m, P.coeff m ≤ P'.coeff m)
    (hQ : ∀ m, 0 ≤ Q.coeff m) (hQ' : ∀ m, Q.coeff m ≤ Q'.coeff m) (m : Fin n →₀ ℕ) :
    (P * Q).coeff m ≤ (P' * Q').coeff m := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_le_sum
  intro p hp
  exact mul_le_mul (hP' p.1) (hQ' p.2) (hQ p.2) (le_trans (hP p.1) (hP' p.1))

private theorem coeff_pow_nonneg {n : ℕ} (T : MvPolynomial (Fin n) ℝ)
    (hT : ∀ m, 0 ≤ T.coeff m) (k : ℕ) (m : Fin n →₀ ℕ) :
    0 ≤ (T ^ k).coeff m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg (T ^ k) T ih hT m

private theorem coeff_pow_mono {n : ℕ} (T T' : MvPolynomial (Fin n) ℝ)
    (hT : ∀ m, 0 ≤ T.coeff m) (hTT' : ∀ m, T.coeff m ≤ T'.coeff m)
    (k : ℕ) (m : Fin n →₀ ℕ) :
    (T ^ k).coeff m ≤ (T' ^ k).coeff m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, pow_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_mono (T ^ k) (T' ^ k) T T' (fun m => coeff_pow_nonneg T hT k m) ih hT hTT' m

private theorem eval₂_last_monomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℝ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin n) : g (Fin.castSucc i) = MvPolynomial.X i := by
    dsimp [g]
    split_ifs with h
    · rfl
    · exact (h i.isLt).elim
  have hlast : g (Fin.last n) = P := by
    dsimp [g]
    split_ifs with h
    · exact (lt_irrefl n h).elim
    · rfl
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i k => g i ^ k) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f c * P ^ ν (Fin.last n) := by rw [← hmon]

private theorem eval₂_last_realFastPolynomial_coeff_mono {n : ℕ} {N N' : ℕ} (hN : N ≤ N')
    (F_coeff : (Fin (n + 1) → ℕ) → ℝ) (hF : ∀ α, 0 ≤ F_coeff α)
    (T T' : MvPolynomial (Fin n) ℝ)
    (hT : ∀ m, 0 ≤ T.coeff m) (hTT' : ∀ m, T.coeff m ≤ T'.coeff m)
    (m : Fin n →₀ ℕ) :
    ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T))
      (realFastPolynomial N F_coeff)).coeff m ≤
    ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T'))
      (realFastPolynomial N' F_coeff)).coeff m := by
  classical
  let I_N : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  let I_N' : Finset (Fin (n + 1) → Fin (N' + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N' + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N')
  let e (v : Fin (n + 1) → Fin (N + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  let e' (v : Fin (n + 1) → Fin (N' + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  let g (P : MvPolynomial (Fin n) ℝ) : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  let term (w : Fin (n + 1) → ℕ) (P : MvPolynomial (Fin n) ℝ) : ℝ :=
    let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => w (Fin.castSucc i))
    if f ≤ m then F_coeff w * (P ^ (w (Fin.last n))).coeff (m - f) else 0
  have h_eval (P : MvPolynomial (Fin n) ℝ) (K : ℕ) (IK : Finset (Fin (n + 1) → Fin (K + 1)))
      (eK : (Fin (n + 1) → Fin (K + 1)) → Fin (n + 1) →₀ ℕ)
      (heK : ∀ v, eK v = Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) :
      ((MvPolynomial.eval₂Hom MvPolynomial.C (g P))
        (∑ v ∈ IK, MvPolynomial.monomial (eK v) (F_coeff (fun i => (v i).val)))).coeff m =
      ∑ v ∈ IK, term (fun i => (v i).val) P := by
    rw [map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [heK v, eval₂_last_monomial P (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))]
    have he_coord (i : Fin (n + 1)) :
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) i = (v i).val := by
      simp [Finsupp.equivFunOnFinite]
    have he_cast (i : Fin n) :
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) (Fin.castSucc i) = (v (Fin.castSucc i)).val :=
      he_coord (Fin.castSucc i)
    have he_last :
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) (Fin.last n) = (v (Fin.last n)).val :=
      he_coord (Fin.last n)
    have hf_eq : (fun i => (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) (Fin.castSucc i)) =
        fun i => (v (Fin.castSucc i)).val := funext he_cast
    rw [hf_eq, he_last]
    rw [MvPolynomial.coeff_monomial_mul']
  let ι : (Fin (n + 1) → Fin (N + 1)) → (Fin (n + 1) → Fin (N' + 1)) :=
    fun v i => ⟨(v i).val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ (v i).isLt).trans hN)⟩
  have hι_inj : Function.Injective ι := by
    intro v₁ v₂ h
    funext i
    apply Fin.ext
    have hi := congrFun h i
    exact Fin.mk.inj_iff.mp hi
  have hι_mem : ∀ v ∈ I_N, ι v ∈ I_N' := by
    intro v hv
    simp only [I_N, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [I_N', Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum : (∑ i, ((ι v) i).val) = ∑ i, (v i).val := rfl
    rw [hsum]
    exact hv.trans hN
  have h_pointwise : ∀ v ∈ I_N, term (fun i => (v i).val) T ≤ term (fun i => ((ι v) i).val) T' := by
    intro v hv
    change term (fun i => (v i).val) T ≤ term (fun i => (v i).val) T'
    dsimp [term]
    split_ifs with hf
    · exact mul_le_mul_of_nonneg_left (coeff_pow_mono T T' hT hTT' _ _) (hF _)
    · exact le_rfl
  have h_subset : I_N.map ⟨ι, hι_inj⟩ ⊆ I_N' := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact hι_mem v hv
  have h_nonneg' : ∀ w ∈ I_N', 0 ≤ term (fun i => (w i).val) T' := by
    intro w hw
    dsimp [term]
    split_ifs with hf
    · have hT'_nonneg (m : Fin n →₀ ℕ) : 0 ≤ T'.coeff m := (hT m).trans (hTT' m)
      exact mul_nonneg (hF _) (coeff_pow_nonneg T' hT'_nonneg _ _)
    · exact le_rfl
  change ((MvPolynomial.eval₂Hom MvPolynomial.C (g T))
      (∑ v ∈ I_N, MvPolynomial.monomial (e v) (F_coeff (fun i => (v i).val)))).coeff m ≤
    ((MvPolynomial.eval₂Hom MvPolynomial.C (g T'))
      (∑ v ∈ I_N', MvPolynomial.monomial (e' v) (F_coeff (fun i => (v i).val)))).coeff m
  rw [h_eval T N I_N e (fun _ => rfl)]
  rw [h_eval T' N' I_N' e' (fun _ => rfl)]
  calc
    ∑ v ∈ I_N, term (fun i => (v i).val) T ≤
        ∑ v ∈ I_N, term (fun i => ((ι v) i).val) T' :=
      Finset.sum_le_sum h_pointwise
    _ = ∑ w ∈ I_N.map ⟨ι, hι_inj⟩, term (fun i => (w i).val) T' := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ w ∈ I_N', term (fun i => (w i).val) T' :=
      Finset.sum_le_sum_of_subset_of_nonneg h_subset (fun w hw _ => h_nonneg' w hw)

private theorem residual_majorants_mono (S : AdditiveBSpec) (β β' βc βc' : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (hββ' : ∀ ν, β ν ≤ β' ν) (hβc : ∀ ν, 0 ≤ βc ν)
    (hβcβc' : ∀ ν, βc ν ≤ βc' ν) (μ : AdditiveFastIndex S) (N : ℕ)
    (hN : additiveFastDegree μ ≤ N) :
    residualCompositionMajorant S β μ ≤
        ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β')) (realFastPolynomial N (residualFieldMajorant S))).coeff
          (Finsupp.equivFunOnFinite.symm μ) ∧
      residualDriftMajorant S β βc μ ≤
        (realFastPolynomial N β' * realFastPolynomial N βc').coeff
          (Finsupp.equivFunOnFinite.symm μ) := by
  let N₀ := additiveFastDegree μ
  have h_comp : residualCompositionMajorant S β μ ≤
      ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (S.left.count + S.right.count + 1) =>
        if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
        else realFastPolynomial N β')) (realFastPolynomial N (residualFieldMajorant S))).coeff
        (Finsupp.equivFunOnFinite.symm μ) := by
    dsimp [residualCompositionMajorant]
    exact eval₂_last_realFastPolynomial_coeff_mono hN (residualFieldMajorant S)
      (residualFieldMajorant_nonneg S)
      (realFastPolynomial N₀ β) (realFastPolynomial N β')
      (realFastPolynomial_coeff_nonneg N₀ β hβ)
      (realFastPolynomial_coeff_mono hN β β' hβ hββ')
      (Finsupp.equivFunOnFinite.symm μ)
  have h_drift : residualDriftMajorant S β βc μ ≤
      (realFastPolynomial N β' * realFastPolynomial N βc').coeff
        (Finsupp.equivFunOnFinite.symm μ) := by
    dsimp [residualDriftMajorant]
    exact coeff_mul_mono (realFastPolynomial N₀ β) (realFastPolynomial N β')
      (realFastPolynomial N₀ βc) (realFastPolynomial N βc')
      (realFastPolynomial_coeff_nonneg N₀ β hβ)
      (realFastPolynomial_coeff_mono hN β β' hβ hββ')
      (realFastPolynomial_coeff_nonneg N₀ βc hβc)
      (realFastPolynomial_coeff_mono hN βc βc' hβc hβcβc')
      (Finsupp.equivFunOnFinite.symm μ)
  exact ⟨h_comp, h_drift⟩

private theorem compPoly_coeff_nonneg (S : AdditiveBSpec) (N : ℕ) (β : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (m : Fin (S.left.count + S.right.count) →₀ ℕ) :
    0 ≤ ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β))
      (realFastPolynomial N (residualFieldMajorant S))).coeff m := by
  classical
  let n := S.left.count + S.right.count
  let I_N : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  let e (v : Fin (n + 1) → Fin (N + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  let g (P : MvPolynomial (Fin n) ℝ) : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  let term (w : Fin (n + 1) → ℕ) (P : MvPolynomial (Fin n) ℝ) : ℝ :=
    let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => w (Fin.castSucc i))
    if f ≤ m then residualFieldMajorant S w * (P ^ (w (Fin.last n))).coeff (m - f) else 0
  have h_eval (P : MvPolynomial (Fin n) ℝ) :
      ((MvPolynomial.eval₂Hom MvPolynomial.C (g P))
        (∑ v ∈ I_N, MvPolynomial.monomial (e v) (residualFieldMajorant S (fun i => (v i).val)))).coeff m =
      ∑ v ∈ I_N, term (fun i => (v i).val) P := by
    rw [map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [eval₂_last_monomial P (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))]
    have he_coord (i : Fin (n + 1)) :
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) i = (v i).val := by
      simp [Finsupp.equivFunOnFinite]
    have he_cast' : (fun i : Fin n => (Finsupp.equivFunOnFinite.symm (fun i => (v i).val) : Fin (n + 1) →₀ ℕ) (Fin.castSucc i)) =
        fun i => (v (Fin.castSucc i)).val := funext fun i => he_coord (Fin.castSucc i)
    have he_last : (Finsupp.equivFunOnFinite.symm (fun i : Fin (n + 1) => (v i).val) : Fin (n + 1) →₀ ℕ) (Fin.last n) =
        (v (Fin.last n)).val := he_coord (Fin.last n)
    rw [he_cast', he_last]
    dsimp [term]
    rw [MvPolynomial.coeff_monomial_mul']
  change 0 ≤ ((MvPolynomial.eval₂Hom MvPolynomial.C (g (realFastPolynomial N β)))
      (∑ v ∈ I_N, MvPolynomial.monomial (e v) (residualFieldMajorant S (fun i => (v i).val)))).coeff m
  rw [h_eval (realFastPolynomial N β)]
  apply Finset.sum_nonneg
  intro v hv
  dsimp [term]
  split_ifs with hf
  · refine mul_nonneg (residualFieldMajorant_nonneg S _) ?_
    refine coeff_pow_nonneg _ ?_ _ _
    intro a
    exact realFastPolynomial_coeff_nonneg N β hβ a
  · exact le_rfl

private lemma residualCompositionMajorant_nonneg (S : AdditiveBSpec) (β : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (μ : AdditiveFastIndex S) :
    0 ≤ residualCompositionMajorant S β μ :=
  compPoly_coeff_nonneg S (additiveFastDegree μ) β hβ (Finsupp.equivFunOnFinite.symm μ)

private lemma residualRecursiveBound_nonneg (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (μ : AdditiveFastIndex S) :
    0 ≤ (residualRecursiveBound S J cauchy μ).1 ∧ 0 ≤ (residualRecursiveBound S J cauchy μ).2 := by
  classical
  induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
  | h μ ih =>
    let β : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
    let βc : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
    have hβ : ∀ ν, 0 ≤ β ν := by
      intro ν
      dsimp [β]
      split_ifs with h
      · exact (ih ν h).1
      · exact le_rfl
    have hβc : ∀ ν, 0 ≤ βc ν := by
      intro ν
      dsimp [βc]
      split_ifs with h
      · exact (ih ν h).2
      · exact le_rfl
    have hcomp : 0 ≤ residualCompositionMajorant S β μ :=
      residualCompositionMajorant_nonneg S β hβ μ
    have hdrift : 0 ≤ residualDriftMajorant S β βc μ := by
      dsimp [residualDriftMajorant]
      refine coeff_mul_nonneg _ _ ?_ ?_ _
      · intro a; exact realFastPolynomial_coeff_nonneg _ β hβ a
      · intro a; exact realFastPolynomial_coeff_nonneg _ βc hβc a
    rw [residualRecursiveBound, WellFounded.fix_eq]
    dsimp only
    constructor
    · split_ifs with h
      · exact mul_nonneg (hJ μ) (add_nonneg hcomp (mul_nonneg (hc μ) hdrift))
      · exact le_rfl
    · split_ifs with h
      · exact hcomp
      · exact le_rfl

private lemma residualLeftPart_eq_zero_of_lt {S : AdditiveBSpec} {μ ν : AdditiveFastIndex S}
    (hμ : residualLeftPart μ = 0) (hν : ν < μ) :
    residualLeftPart ν = 0 := by
  ext i
  have hle : ν (Fin.castAdd S.right.count i) ≤ μ (Fin.castAdd S.right.count i) := hν.le _
  have h0 : μ (Fin.castAdd S.right.count i) = 0 := congrFun hμ i
  rw [h0] at hle
  have : residualLeftPart ν i = 0 := by
    dsimp [residualLeftPart]
    omega
  exact this

open Classical in
private lemma residualRecursiveBound_eq (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    residualRecursiveBound S J cauchy μ =
      let β : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
      let βc : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
      (if additiveImbalance S μ ≠ 0 then
          J μ * (residualCompositionMajorant S β μ + cauchy μ * residualDriftMajorant S β βc μ)
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionMajorant S β μ else 0) := by
  classical
  rw [residualRecursiveBound, WellFounded.fix_eq]
  dsimp only
  simp only [dite_eq_ite]

private lemma realFastPolynomial_zero {n : ℕ} (N : ℕ) :
    realFastPolynomial N (fun _ : Fin n → ℕ => (0 : ℝ)) = 0 := by
  dsimp [realFastPolynomial]
  simp only [MvPolynomial.monomial_zero, Finset.sum_const_zero]

private lemma residualDriftMajorant_zero (S : AdditiveBSpec) (β : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) :
    residualDriftMajorant S β (fun _ => 0) μ = 0 := by
  dsimp [residualDriftMajorant]
  rw [realFastPolynomial_zero, mul_zero]
  rfl

private lemma residualRecursiveBound_snd_of_left_zero (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) (hμ : residualLeftPart μ = 0) :
    (residualRecursiveBound S J cauchy μ).2 = 0 := by
  classical
  rw [residualRecursiveBound_eq S J cauchy μ]
  dsimp
  have hcharge : additiveLeftCharge S μ = 0 := by
    dsimp [additiveLeftCharge]
    have hcoord (i : Fin S.left.count) : μ (Fin.castAdd S.right.count i) = 0 := by
      have := congrFun hμ i
      exact this
    simp [hcoord]
  have hcond : ¬(additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ) := by
    intro h
    rw [hcharge] at h
    exact lt_irrefl 0 h.2
  simp [hcond]

open Classical in
private lemma residualRecursiveBound_pure_row_fst_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (n : Fin S.right.count → ℕ) :
    (residualRecursiveBound S J cauchy (Fin.append (0 : Fin S.left.count → ℕ) n)).1 ≤
      C₀ * residualCompositionMajorant S
        (fun ν => if ν < Fin.append (0 : Fin S.left.count → ℕ) n then (residualRecursiveBound S J cauchy ν).1 else 0)
        (Fin.append (0 : Fin S.left.count → ℕ) n) := by
  classical
  let μ : AdditiveFastIndex S := Fin.append (0 : Fin S.left.count → ℕ) n
  have hμ_left : residualLeftPart μ = 0 := by
    ext i
    dsimp [residualLeftPart, μ]
    rw [Fin.append_left]
    rfl
  let β : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
  let βc : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
  have hβc_zero : βc = fun _ => 0 := by
    funext ν
    dsimp [βc]
    split_ifs with h
    · have hν_left := residualLeftPart_eq_zero_of_lt hμ_left h
      exact residualRecursiveBound_snd_of_left_zero S J cauchy ν hν_left
    · rfl
  have hdrift_zero : residualDriftMajorant S β βc μ = 0 := by
    rw [hβc_zero]
    exact residualDriftMajorant_zero S β μ
  have hcomp_nonneg : 0 ≤ residualCompositionMajorant S β μ := by
    refine residualCompositionMajorant_nonneg S β ?_ μ
    intro ν
    dsimp [β]
    split_ifs with h
    · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
    · exact le_rfl
  rw [residualRecursiveBound_eq S J cauchy μ]
  dsimp only
  split_ifs with himbal
  · rw [hdrift_zero, mul_zero, add_zero]
    have hJ_le := hJpure μ hμ_left
    exact mul_le_mul_of_nonneg_right hJ_le hcomp_nonneg
  · exact mul_nonneg hC₀ hcomp_nonneg

private lemma eval_realFastPolynomial_eq {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ) (w : Fin n → ℝ) :
    MvPolynomial.eval w (realFastPolynomial N c) =
      ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => (∑ i, (μ i).val) ≤ N),
        c (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val := by
  dsimp [realFastPolynomial]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (w i))]
  rfl

private lemma cauchy_constant_pos (S : AdditiveBSpec) :
    0 < residualCauchyConstant S :=
  residualCauchyConstant_pos S

private lemma pure_row_phi_nonneg (S : AdditiveBSpec) (y : ℝ) (hy : 0 ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius) :
    0 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1 := by
  have hc := cauchy_constant_pos S
  have hρ := S.profileRadius_positive
  have hdiv : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hsub_pos : 0 < 1 - residualCauchyConstant S * y / S.profileRadius := by
    linarith
  have hsub_le_one : 1 - residualCauchyConstant S * y / S.profileRadius ≤ 1 := by
    have : 0 ≤ residualCauchyConstant S * y / S.profileRadius := div_nonneg (mul_nonneg hc.le hy) hρ.le
    linarith
  have hinv_ge_one : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ :=
    one_le_inv₀ hsub_pos |>.mpr hsub_le_one
  have hpow_ge_one : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count :=
    one_le_pow₀ hinv_ge_one
  linarith

private lemma pure_row_hZc (S : AdditiveBSpec) (C₀ y : ℝ) (hC₀ : 0 ≤ C₀) (hy : 0 ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    2 * residualCauchyConstant S *
      (2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)) ≤
      S.stateRadius := by
  have hc := cauchy_constant_pos S
  have hphi := pure_row_phi_nonneg S y hy hyc
  have hB := S.field.bound_positive.le
  have hsmall' : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) *
      residualCauchyConstant S ≤ S.stateRadius :=
    (le_div_iff₀ hc).mp hsmall
  have hterm_nonneg : 0 ≤ C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) *
      residualCauchyConstant S := by
    refine mul_nonneg (mul_nonneg (mul_nonneg hC₀ hB) hphi) hc.le
  calc 2 * residualCauchyConstant S *
      (2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)) =
      4 * (C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) *
        residualCauchyConstant S) := by ring
    _ ≤ 8 * (C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) *
        residualCauchyConstant S) := by linarith
    _ = 8 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) *
        residualCauchyConstant S := by ring
    _ ≤ S.stateRadius := hsmall'

private lemma prod_one_sub_pure_weights (S : AdditiveBSpec) (y : ℝ) :
    ∏ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) j) / S.profileRadius)⁻¹ =
    (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count := by
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin S.left.count,
      (1 - residualCauchyConstant S * (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.castAdd S.right.count i)) / S.profileRadius)⁻¹ = 1 := by
    have : ∀ i : Fin S.left.count, (1 - residualCauchyConstant S * (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.castAdd S.right.count i)) / S.profileRadius)⁻¹ = 1 := by
      intro i
      rw [Fin.append_left]
      dsimp
      rw [mul_zero, zero_div, sub_zero, inv_one]
    simp_rw [this, Finset.prod_const_one]
  have hright : ∏ j : Fin S.right.count,
      (1 - residualCauchyConstant S * (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.natAdd S.left.count j)) / S.profileRadius)⁻¹ =
    (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count := by
    have : ∀ j : Fin S.right.count,
        (1 - residualCauchyConstant S * (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.natAdd S.left.count j)) / S.profileRadius)⁻¹ =
        (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ := by
      intro j
      rw [Fin.append_right]
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hleft, one_mul, hright]

private lemma pure_weights_prod_eq_pow_sum (S : AdditiveBSpec) (y : ℝ) (n : Fin S.right.count → ℕ) :
    ∏ i : Fin (S.left.count + S.right.count),
      (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) i) ^ (Fin.append (0 : Fin S.left.count → ℕ) n i) =
    y ^ (∑ j, n j) := by
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin S.left.count,
      (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.castAdd S.right.count i)) ^
        (Fin.append (0 : Fin S.left.count → ℕ) n (Fin.castAdd S.right.count i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fin.append_left, Fin.append_left]
    exact pow_zero 0
  have hright : ∏ j : Fin S.right.count,
      (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.natAdd S.left.count j)) ^
        (Fin.append (0 : Fin S.left.count → ℕ) n (Fin.natAdd S.left.count j)) =
      y ^ (∑ j, n j) := by
    have : ∀ j : Fin S.right.count,
        (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.natAdd S.left.count j)) ^
          (Fin.append (0 : Fin S.left.count → ℕ) n (Fin.natAdd S.left.count j)) = y ^ n j := by
      intro j
      rw [Fin.append_right, Fin.append_right]
    simp_rw [this]
    exact Finset.prod_pow_eq_pow_sum Finset.univ n y
  rw [hleft, one_mul, hright]

private lemma summable_snd_row (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (y : ℝ) (m : Fin S.left.count → ℕ) :
    Summable (fun n : Fin S.right.count → ℕ =>
      y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).2) := by
  classical
  let K := ∑ i, S.left.weight i * m i
  let s : Finset (Fin S.right.count → ℕ) := Fintype.piFinset (fun _ => Finset.Iic K)
  refine summable_of_hasFiniteSupport ?_
  refine Set.Finite.subset (Finset.finite_toSet s) ?_
  intro n hn
  by_contra hnot
  have hns : n ∉ s := fun hmem => hnot (Finset.mem_coe.mpr hmem)
  rw [Fintype.mem_piFinset] at hns
  push Not at hns
  rcases hns with ⟨j, hj⟩
  rw [Finset.mem_Iic] at hj
  have hj_gt : K < n j := by omega
  have hpos : 0 < S.right.weight j := S.right.positive j
  have hle : n j ≤ S.right.weight j * n j := by
    have h1 : 1 ≤ S.right.weight j := hpos
    calc n j = 1 * n j := by rw [one_mul]
      _ ≤ S.right.weight j * n j := Nat.mul_le_mul_right (n j) h1
  have hsum_le : S.right.weight j * n j ≤ ∑ j', S.right.weight j' * n j' :=
    Finset.single_le_sum (f := fun j' => S.right.weight j' * n j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hright_gt : K < ∑ j', S.right.weight j' * n j' :=
    hj_gt.trans_le (hle.trans hsum_le)
  have hright_charge : additiveRightCharge S (Fin.append m n) = ∑ j', S.right.weight j' * n j' := by
    dsimp [additiveRightCharge]
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    rw [Fin.append_right]
  have hleft_charge : additiveLeftCharge S (Fin.append m n) = K := by
    dsimp [additiveLeftCharge, K]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.append_left]
  have himbal : additiveImbalance S (Fin.append m n) ≠ 0 := by
    dsimp [additiveImbalance]
    rw [hright_charge, hleft_charge]
    intro heq
    omega
  have hbound_eq := WellFounded.fix_eq (wellFounded_lt (α := AdditiveFastIndex S))
    (fun μ rec =>
      let β : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
      let βc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
      (if additiveImbalance S μ ≠ 0 then
          J μ * (residualCompositionMajorant S β μ + cauchy μ * residualDriftMajorant S β βc μ)
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionMajorant S β μ else 0))
    (Fin.append m n)
  have hsnd_zero : (residualRecursiveBound S J cauchy (Fin.append m n)).2 = 0 := by
    dsimp [residualRecursiveBound]
    rw [hbound_eq]
    dsimp
    have hcond : ¬(additiveImbalance S (Fin.append m n) = 0 ∧ 0 < additiveLeftCharge S (Fin.append m n)) := by
      intro h
      exact himbal h.1
    simp [hcond]
  apply hn
  dsimp [Function.support]
  rw [hsnd_zero, mul_zero]

private lemma additiveFastDegree_pure (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) :
    additiveFastDegree (Fin.append (0 : Fin S.left.count → ℕ) n) = ∑ j, n j := by
  dsimp [additiveFastDegree]
  rw [Fin.sum_univ_add]
  have hleft : ∑ i : Fin S.left.count, (Fin.append (0 : Fin S.left.count → ℕ) n (Fin.castAdd S.right.count i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Fin.append_left]
    rfl
  have hright : ∑ j : Fin S.right.count, (Fin.append (0 : Fin S.left.count → ℕ) n (Fin.natAdd S.left.count j)) = ∑ j, n j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.append_right]
  rw [hleft, zero_add, hright]

private lemma residualRightPart_append_zero (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) :
    residualRightPart (Fin.append (0 : Fin S.left.count → ℕ) n) = n := by
  ext j
  dsimp [residualRightPart]
  rw [Fin.append_right]

open Classical in
private lemma eval_realFastPolynomial_pure_le_Z (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (_hJ : ∀ μ, 0 ≤ J μ) (_hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (_hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (_hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S)
    (L : ℕ)
    (ih : ∀ L' < L, ∀ u : Finset (Fin S.right.count → ℕ), (∀ n ∈ u, ∑ j, n j ≤ L') →
      ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 ≤
        2 * C₀ * S.field.bound *
          ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1))
    (β : AdditiveFastIndex S → ℝ)
    (hβ : β = fun ν => if residualLeftPart ν = 0 ∧ additiveFastDegree ν < L then
      (residualRecursiveBound S J cauchy ν).1 else 0) :
    MvPolynomial.eval (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y)) (realFastPolynomial L β) ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
  let Z := 2 * C₀ * S.field.bound *
    ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)
  have hZ_nonneg : 0 ≤ Z := by
    refine mul_nonneg (mul_nonneg (by linarith) S.field.bound_positive.le) ?_
    exact pure_row_phi_nonneg S y hy.le hyc
  let w : Fin (S.left.count + S.right.count) → ℝ :=
    Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y)
  by_cases hL0 : L = 0
  · subst hL0
    have hβ0 : β = fun _ => 0 := by
      ext ν
      rw [hβ]
      dsimp
      have : ¬(additiveFastDegree ν < 0) := by omega
      simp [this]
    rw [hβ0, realFastPolynomial_zero, map_zero]
    exact hZ_nonneg
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    let L' := L - 1
    have hL' : L' < L := Nat.sub_lt hLpos (by omega)
    rw [eval_realFastPolynomial_eq]
    let s := (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (L + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ L)
    have hterm : ∀ μ ∈ s, β (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val =
        if residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) ≤ L' then
          y ^ (∑ j, (residualRightPart (fun i => (μ i).val)) j) *
            (residualRecursiveBound S J cauchy (Fin.append 0 (residualRightPart (fun i => (μ i).val)))).1
        else 0 := by
      intro μ _
      rw [hβ]
      dsimp
      have hdeg_iff : additiveFastDegree (fun i => (μ i).val) < L ↔ additiveFastDegree (fun i => (μ i).val) ≤ L' := by
        dsimp [L']
        omega
      have hcond_iff : (residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) < L) ↔
          (residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) ≤ L') := by
        rw [hdeg_iff]
      by_cases hcond : residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) ≤ L'
      · have hcond_old : residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) < L :=
          hcond_iff.mpr hcond
        rw [ite_eq_left hcond_old, ite_eq_left hcond]
        have hμ_eq : (fun i => (μ i).val) = Fin.append (0 : Fin S.left.count → ℕ) (residualRightPart (fun i => (μ i).val)) := by
          ext i
          refine Fin.addCases (fun i => ?_) (fun j => ?_) i
          · rw [Fin.append_left]
            exact congrFun hcond.1 i
          · rw [Fin.append_right]
            rfl
        have hprod : ∏ i, w i ^ (μ i).val = y ^ (∑ j, (residualRightPart (fun i => (μ i).val)) j) := by
          conv => lhs; arg 2; ext i; rw [congrFun hμ_eq i]
          exact pure_weights_prod_eq_pow_sum S y (residualRightPart (fun i => (μ i).val))
        rw [hμ_eq, hprod, residualRightPart_append_zero, mul_comm]
      · have hcond_old : ¬(residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) < L) := by
          intro h
          exact hcond (hcond_iff.mp h)
        rw [ite_eq_right hcond_old, ite_eq_right hcond, zero_mul]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter]
    let s_good := s.filter (fun μ => residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) ≤ L')
    let to_right : (Fin (S.left.count + S.right.count) → Fin (L + 1)) → (Fin S.right.count → ℕ) :=
      fun μ => residualRightPart (fun i => (μ i).val)
    let u := s_good.image to_right
    have hginj : Set.InjOn to_right (↑s_good : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) := by
      intro μ₁ h₁ μ₂ h₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      ext i
      induction i using Fin.addCases with
      | left i =>
        have h1i : (μ₁ (Fin.castAdd S.right.count i)).val = 0 := congrFun h₁.2.1 i
        have h2i : (μ₂ (Fin.castAdd S.right.count i)).val = 0 := congrFun h₂.2.1 i
        rw [h1i, h2i]
      | right j =>
        have heqj : (μ₁ (Fin.natAdd S.left.count j)).val = (μ₂ (Fin.natAdd S.left.count j)).val := congrFun heq j
        exact heqj
    have hsum_eq : (∑ μ ∈ s_good, y ^ (∑ j, to_right μ j) * (residualRecursiveBound S J cauchy (Fin.append 0 (to_right μ))).1) =
        ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 := by
      dsimp [u]
      exact (Finset.sum_image (f := fun n => y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1) hginj).symm
    change (∑ μ ∈ s_good, y ^ (∑ j, to_right μ j) * (residualRecursiveBound S J cauchy (Fin.append 0 (to_right μ))).1) ≤ Z
    rw [hsum_eq]
    refine ih L' hL' u ?_
    intro n hn
    rw [Finset.mem_image] at hn
    rcases hn with ⟨μ, hμ, rfl⟩
    rw [Finset.mem_filter] at hμ
    have hdeg := hμ.2.2
    have hleft := hμ.2.1
    have heq : (fun i => (μ i).val) = Fin.append (0 : Fin S.left.count → ℕ) (residualRightPart (fun i => (μ i).val)) := by
      ext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        have := congrFun hleft i
        exact this
      · rw [Fin.append_right]
        rfl
    have hdeg_eq : additiveFastDegree (fun i => (μ i).val) = ∑ j, (residualRightPart (fun i => (μ i).val)) j := by
      conv => lhs; rw [heq]
      exact additiveFastDegree_pure S (residualRightPart (fun i => (μ i).val))
    rw [← hdeg_eq]
    exact hdeg

open Classical in
private lemma pure_row_sum_degree_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    ∀ L : ℕ, ∀ u : Finset (Fin S.right.count → ℕ),
      (∀ n ∈ u, ∑ j, n j ≤ L) →
      ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 ≤
        2 * C₀ * S.field.bound *
          ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
  let Z := 2 * C₀ * S.field.bound *
    ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)
  let w : Fin (S.left.count + S.right.count) → ℝ :=
    Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y)
  have hw_nonneg : ∀ j, 0 ≤ w j := by
    intro j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · dsimp [w]
      rw [Fin.append_left]
      exact le_rfl
    · dsimp [w]
      rw [Fin.append_right]
      exact hy.le
  have hwc : ∀ j, 2 * residualCauchyConstant S * w j ≤ S.profileRadius := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · dsimp [w]
      rw [Fin.append_left]
      dsimp
      rw [mul_zero]
      exact S.profileRadius_positive.le
    · dsimp [w]
      rw [Fin.append_right]
      exact hyc
  have hZc : 2 * residualCauchyConstant S * Z ≤ S.stateRadius :=
    pure_row_hZc S C₀ y hC₀ hy.le hyc hsmall
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u hu
    let β : AdditiveFastIndex S → ℝ := fun ν =>
      if residualLeftPart ν = 0 ∧ additiveFastDegree ν < L then
        (residualRecursiveBound S J cauchy ν).1
      else 0
    have hβ_nonneg : ∀ ν, 0 ≤ β ν := by
      intro ν
      dsimp [β]
      split_ifs
      · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
      · rfl
    have hZ : MvPolynomial.eval w (realFastPolynomial L β) ≤ Z :=
      eval_realFastPolynomial_pure_le_Z S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall L ih β rfl
    let CompPoly := (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial L β)) (realFastPolynomial L (residualFieldMajorant S))
    have heval_comp : MvPolynomial.eval w CompPoly ≤
        2 * S.field.bound * ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
      have h := eval_residualComposition_le S L β hβ_nonneg w hw_nonneg hwc Z hZ hZc
      rw [prod_one_sub_pure_weights S y] at h
      exact h
    let f_idx : (Fin S.right.count → ℕ) → (Fin (S.left.count + S.right.count) →₀ ℕ) :=
      fun n => Finsupp.equivFunOnFinite.symm (Fin.append (0 : Fin S.left.count → ℕ) n)
    have hinj_f : Set.InjOn f_idx (↑u : Set (Fin S.right.count → ℕ)) := by
      intro n₁ _ n₂ _ heq
      have h_app : Fin.append (0 : Fin S.left.count → ℕ) n₁ = Fin.append (0 : Fin S.left.count → ℕ) n₂ := by
        have := congrArg Finsupp.equivFunOnFinite heq
        exact this
      ext j
      have := congrFun h_app (Fin.natAdd S.left.count j)
      rw [Fin.append_right, Fin.append_right] at this
      exact this
    have hterm_prod : ∀ n ∈ u, y ^ (∑ j, n j) = ∏ j, w j ^ (f_idx n j) := by
      intro n _
      dsimp [f_idx]
      exact (pure_weights_prod_eq_pow_sum S y n).symm
    have hsum_rew : (∑ n ∈ u, CompPoly.coeff (f_idx n) * y ^ (∑ j, n j)) =
        ∑ a ∈ u.image f_idx, CompPoly.coeff a * ∏ j, w j ^ a j := by
      have hcongr : (∑ n ∈ u, CompPoly.coeff (f_idx n) * y ^ (∑ j, n j)) =
          ∑ n ∈ u, CompPoly.coeff (f_idx n) * ∏ j, w j ^ (f_idx n j) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hterm_prod n hn]
      rw [hcongr]
      exact (Finset.sum_image (f := fun a => CompPoly.coeff a * ∏ j, w j ^ a j) hinj_f).symm
    have hsum_le_eval : (∑ a ∈ u.image f_idx, CompPoly.coeff a * ∏ j, w j ^ a j) ≤
        MvPolynomial.eval w CompPoly :=
      sum_coeff_mul_le_eval CompPoly (fun a => compPoly_coeff_nonneg S L β hβ_nonneg a) w hw_nonneg (u.image f_idx)
    have hterm_le : ∀ n ∈ u,
        y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 ≤
          C₀ * (CompPoly.coeff (f_idx n) * y ^ (∑ j, n j)) := by
      intro n hn
      let μ := Fin.append (0 : Fin S.left.count → ℕ) n
      have hμ_left : residualLeftPart μ = 0 := by
        ext i
        dsimp [residualLeftPart, μ]
        rw [Fin.append_left]
        rfl
      have hμ_deg : additiveFastDegree μ ≤ L := by
        dsimp [μ]
        rw [additiveFastDegree_pure]
        exact hu n hn
      let β_prev : AdditiveFastIndex S → ℝ := fun ν =>
        if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
      have hβ_prev_nonneg : ∀ ν, 0 ≤ β_prev ν := by
        intro ν
        dsimp [β_prev]
        split_ifs
        · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
        · rfl
      have hβ_mono : ∀ ν, β_prev ν ≤ β ν := by
        intro ν
        dsimp [β_prev, β]
        by_cases hlt : ν < μ
        · rw [ite_eq_left hlt]
          have hν_left : residualLeftPart ν = 0 := residualLeftPart_eq_zero_of_lt hμ_left hlt
          have hν_deg_lt : additiveFastDegree ν < additiveFastDegree μ :=
            additiveFastDegree_lt_of_lt hlt
          have hdeg_lt_L : additiveFastDegree ν < L := lt_of_lt_of_le hν_deg_lt hμ_deg
          have hcond : residualLeftPart ν = 0 ∧ additiveFastDegree ν < L := ⟨hν_left, hdeg_lt_L⟩
          rw [ite_eq_left hcond]
        · rw [ite_eq_right hlt]
          by_cases hcond : residualLeftPart ν = 0 ∧ additiveFastDegree ν < L
          · rw [ite_eq_left hcond]
            exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
          · rw [ite_eq_right hcond]
      have hmono := (residual_majorants_mono S β_prev β (fun _ => 0) (fun _ => 0)
        hβ_prev_nonneg hβ_mono (fun _ => le_rfl) (fun _ => le_rfl) μ L hμ_deg).1
      have hfst_le := residualRecursiveBound_pure_row_fst_le S J cauchy hJ hc C₀ hC₀ hJpure n
      have hcomp_le : (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 ≤ C₀ * CompPoly.coeff (f_idx n) := by
        have h_mul := mul_le_mul_of_nonneg_left hmono hC₀
        exact hfst_le.trans h_mul
      have hy_pow_nonneg : 0 ≤ y ^ (∑ j, n j) := pow_nonneg hy.le _
      have h_mul2 := mul_le_mul_of_nonneg_left hcomp_le hy_pow_nonneg
      calc y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1
        _ ≤ y ^ (∑ j, n j) * (C₀ * CompPoly.coeff (f_idx n)) := h_mul2
        _ = C₀ * (CompPoly.coeff (f_idx n) * y ^ (∑ j, n j)) := by ring
    calc ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1
      _ ≤ ∑ n ∈ u, C₀ * (CompPoly.coeff (f_idx n) * y ^ (∑ j, n j)) :=
        Finset.sum_le_sum hterm_le
      _ = C₀ * ∑ n ∈ u, CompPoly.coeff (f_idx n) * y ^ (∑ j, n j) := by
        rw [← Finset.mul_sum]
      _ = C₀ * ∑ a ∈ u.image f_idx, CompPoly.coeff a * ∏ j, w j ^ a j := by
        rw [hsum_rew]
      _ ≤ C₀ * MvPolynomial.eval w CompPoly :=
        mul_le_mul_of_nonneg_left hsum_le_eval hC₀
      _ ≤ C₀ * (2 * S.field.bound *
            ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)) :=
        mul_le_mul_of_nonneg_left heval_comp hC₀
      _ = Z := by
        dsimp [Z]
        ring

private lemma pure_row_sum_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S)
    (u : Finset (Fin S.right.count → ℕ)) :
    ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
  let L := ∑ n ∈ u, ∑ j, n j
  have hL : ∀ n ∈ u, ∑ j, n j ≤ L := fun n hn =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn
  exact pure_row_sum_degree_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall L u hL

private lemma pure_row_summable_and_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    Summable (fun n : Fin S.right.count → ℕ =>
      y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1) ∧
    (∑' n : Fin S.right.count → ℕ,
        y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1) ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
  have hnonneg : ∀ n : Fin S.right.count → ℕ,
      0 ≤ y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 := fun n =>
    mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc _).1
  have hbound := pure_row_sum_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall
  exact ⟨summable_of_sum_le hnonneg hbound, Real.tsum_le_of_sum_le hnonneg hbound⟩

private def blockWeights (S : AdditiveBSpec) (e y : ℝ) :
    Fin (S.left.count + S.right.count) → ℝ :=
  Fin.append (fun _ => e) (fun _ => y)

private lemma blockWeights_nonneg (S : AdditiveBSpec) (e y : ℝ)
    (he : 0 ≤ e) (hy : 0 ≤ y) (j : Fin (S.left.count + S.right.count)) :
    0 ≤ blockWeights S e y j := by
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
  · dsimp [blockWeights]
    rw [Fin.append_left]
    exact he
  · dsimp [blockWeights]
    rw [Fin.append_right]
    exact hy

private lemma blockWeights_cauchy_le (S : AdditiveBSpec) (e y : ℝ)
    (hey : e ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (j : Fin (S.left.count + S.right.count)) :
    2 * residualCauchyConstant S * blockWeights S e y j ≤ S.profileRadius := by
  have hc := cauchy_constant_pos S
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
  · dsimp [blockWeights]
    rw [Fin.append_left]
    have : 2 * residualCauchyConstant S * e ≤ 2 * residualCauchyConstant S * y :=
      mul_le_mul_of_nonneg_left hey (by positivity)
    exact this.trans hyc
  · dsimp [blockWeights]
    rw [Fin.append_right]
    exact hyc

private lemma blockWeights_prod (S : AdditiveBSpec) (e y : ℝ) (μ : AdditiveFastIndex S) :
    ∏ i : Fin (S.left.count + S.right.count), (blockWeights S e y i) ^ μ i =
      e ^ (∑ i, residualLeftPart μ i) * y ^ (∑ j, residualRightPart μ j) := by
  dsimp [blockWeights]
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin S.left.count,
      (Fin.append (fun _ => e) (fun _ => y) (Fin.castAdd S.right.count i)) ^
        μ (Fin.castAdd S.right.count i) = e ^ (∑ i, residualLeftPart μ i) := by
    have : ∀ i : Fin S.left.count,
        (Fin.append (fun _ => e) (fun _ => y) (Fin.castAdd S.right.count i)) ^
          μ (Fin.castAdd S.right.count i) = e ^ residualLeftPart μ i := by
      intro i
      rw [Fin.append_left]
      rfl
    simp_rw [this]
    exact Finset.prod_pow_eq_pow_sum Finset.univ (residualLeftPart μ) e
  have hright : ∏ j : Fin S.right.count,
      (Fin.append (fun _ => e) (fun _ => y) (Fin.natAdd S.left.count j)) ^
        μ (Fin.natAdd S.left.count j) = y ^ (∑ j, residualRightPart μ j) := by
    have : ∀ j : Fin S.right.count,
        (Fin.append (fun _ => e) (fun _ => y) (Fin.natAdd S.left.count j)) ^
          μ (Fin.natAdd S.left.count j) = y ^ residualRightPart μ j := by
      intro j
      rw [Fin.append_right]
      rfl
    simp_rw [this]
    exact Finset.prod_pow_eq_pow_sum Finset.univ (residualRightPart μ) y
  rw [hleft, hright]

private lemma blockWeights_prod_append (S : AdditiveBSpec) (e y : ℝ)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    ∏ i : Fin (S.left.count + S.right.count),
      (blockWeights S e y i) ^ (Fin.append m n i) =
      e ^ (∑ i, m i) * y ^ (∑ j, n j) := by
  rw [blockWeights_prod]
  have hleft : residualLeftPart (Fin.append m n) = m := by
    ext i
    dsimp [residualLeftPart]
    rw [Fin.append_left]
  have hright : residualRightPart (Fin.append m n) = n := by
    ext j
    dsimp [residualRightPart]
    rw [Fin.append_right]
  rw [hleft, hright]

private lemma append_residualParts (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    Fin.append (residualLeftPart μ) (residualRightPart μ) = μ := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

private lemma blockWeights_prod_of_left_zero (S : AdditiveBSpec) (e y : ℝ)
    (μ : AdditiveFastIndex S) (hμ : residualLeftPart μ = 0) :
    ∏ i : Fin (S.left.count + S.right.count), (blockWeights S e y i) ^ μ i =
      y ^ (∑ j, residualRightPart μ j) := by
  rw [blockWeights_prod, hμ]
  dsimp
  have : ∑ i : Fin S.left.count, (0 : ℕ) = 0 := Finset.sum_const_zero
  rw [this, pow_zero, one_mul]

private def blockPhi (S : AdditiveBSpec) (y : ℝ) : ℝ :=
  (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) - 1

private lemma blockPhi_bound (S : AdditiveBSpec) (e y : ℝ)
    (_he : 0 ≤ e) (hey : e ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius) :
    (∏ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius)⁻¹) - 1 ≤
    blockPhi S y := by
  have hc := cauchy_constant_pos S
  have hρ := S.profileRadius_positive
  have hy_half : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hsub_pos : 0 < 1 - residualCauchyConstant S * y / S.profileRadius := by
    linarith
  have hfactor_le : ∀ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius)⁻¹ ≤
      (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ := by
    intro j
    have hw_le : blockWeights S e y j ≤ y := by
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
      · dsimp [blockWeights]
        rw [Fin.append_left]
        exact hey
      · dsimp [blockWeights]
        rw [Fin.append_right]
    have hterm_le : residualCauchyConstant S * blockWeights S e y j / S.profileRadius ≤
        residualCauchyConstant S * y / S.profileRadius := by
      refine div_le_div_of_nonneg_right ?_ hρ.le
      exact mul_le_mul_of_nonneg_left hw_le hc.le
    have hsub_w_pos : 0 < 1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius := by
      calc 0 < 1 - residualCauchyConstant S * y / S.profileRadius := hsub_pos
        _ ≤ 1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius := by linarith
    have hsub_le : 1 - residualCauchyConstant S * y / S.profileRadius ≤
        1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius := by linarith
    exact (inv_le_inv₀ hsub_w_pos hsub_pos).mpr hsub_le
  have hfactor_nonneg : ∀ j : Fin (S.left.count + S.right.count),
      0 ≤ (1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius)⁻¹ := by
    intro j
    have hw_le : blockWeights S e y j ≤ y := by
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
      · dsimp [blockWeights]; rw [Fin.append_left]; exact hey
      · dsimp [blockWeights]; rw [Fin.append_right]
    have : 0 < 1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius := by
      have : residualCauchyConstant S * blockWeights S e y j / S.profileRadius ≤ 1 / 2 := by
        calc residualCauchyConstant S * blockWeights S e y j / S.profileRadius
          _ ≤ residualCauchyConstant S * y / S.profileRadius := by
            refine div_le_div_of_nonneg_right ?_ hρ.le
            exact mul_le_mul_of_nonneg_left hw_le hc.le
          _ ≤ 1 / 2 := hy_half
      linarith
    positivity
  have hprod_le : ∏ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius)⁻¹ ≤
      ∏ j : Fin (S.left.count + S.right.count),
        (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ :=
    Finset.prod_le_prod₀ (fun j _ => hfactor_nonneg j) (fun j _ => hfactor_le j)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
  dsimp [blockPhi]
  linarith

open Classical in
private lemma eval_realFastPolynomial_block_le_Z (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ)
    (m : Fin S.left.count → ℕ) (e y : ℝ)
    (Z : ℝ) (hZ_nonneg : 0 ≤ Z)
    (L : ℕ)
    (ih : ∀ L' < L, ∀ u : Finset (AdditiveFastIndex S),
      (∀ μ ∈ u, residualLeftPart μ ≤ m ∧ additiveFastDegree μ ≤ L') →
      ∑ μ ∈ u, (∏ i, blockWeights S e y i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤ Z)
    (β : AdditiveFastIndex S → ℝ)
    (hβ : β = fun ν => if residualLeftPart ν ≤ m ∧ additiveFastDegree ν < L then
      (residualRecursiveBound S J cauchy ν).1 else 0) :
    MvPolynomial.eval (blockWeights S e y) (realFastPolynomial L β) ≤ Z := by
  let w := blockWeights S e y
  by_cases hL0 : L = 0
  · subst hL0
    have hβ0 : β = fun _ => 0 := by
      ext ν
      rw [hβ]
      dsimp
      have : ¬(additiveFastDegree ν < 0) := by omega
      simp [this]
    rw [hβ0, realFastPolynomial_zero, map_zero]
    exact hZ_nonneg
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    let L' := L - 1
    have hL' : L' < L := Nat.sub_lt hLpos (by omega)
    rw [eval_realFastPolynomial_eq]
    let s := (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (L + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ L)
    have hterm : ∀ μ ∈ s, β (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val =
        if residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) ≤ L' then
          (∏ i, w i ^ (μ i).val) *
            (residualRecursiveBound S J cauchy (fun i => (μ i).val)).1
        else 0 := by
      intro μ _
      rw [hβ]
      dsimp
      have hdeg_iff : additiveFastDegree (fun i => (μ i).val) < L ↔ additiveFastDegree (fun i => (μ i).val) ≤ L' := by
        dsimp [L']
        omega
      have hcond_iff : (residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) < L) ↔
          (residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) ≤ L') := by
        rw [hdeg_iff]
      by_cases hcond : residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) ≤ L'
      · have hcond_old : residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) < L :=
          hcond_iff.mpr hcond
        rw [ite_eq_left hcond_old, ite_eq_left hcond, mul_comm]
      · have hcond_old : ¬(residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) < L) := by
          intro h
          exact hcond (hcond_iff.mp h)
        rw [ite_eq_right hcond_old, ite_eq_right hcond, zero_mul]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter]
    let s_good := s.filter (fun μ => residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) ≤ L')
    let to_idx : (Fin (S.left.count + S.right.count) → Fin (L + 1)) → AdditiveFastIndex S :=
      fun μ => fun i => (μ i).val
    let u := s_good.image to_idx
    have hginj : Set.InjOn to_idx (↑s_good : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) := by
      intro μ₁ _ μ₂ _ heq
      funext i
      exact Fin.ext (congrFun heq i)
    have hsum_eq : (∑ μ ∈ s_good, (∏ i, w i ^ (μ i).val) * (residualRecursiveBound S J cauchy (to_idx μ)).1) =
        ∑ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 := by
      dsimp [u]
      exact (Finset.sum_image (f := fun μ => (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) hginj).symm
    change (∑ μ ∈ s_good, (∏ i, w i ^ (μ i).val) * (residualRecursiveBound S J cauchy (to_idx μ)).1) ≤ Z
    rw [hsum_eq]
    refine ih L' hL' u ?_
    intro μ hμ
    rw [Finset.mem_image] at hμ
    rcases hμ with ⟨μ', hμ', rfl⟩
    rw [Finset.mem_filter] at hμ'
    exact hμ'.2

private def blockSndSupport (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) : Finset (AdditiveFastIndex S) :=
  let K := ∑ i, S.left.weight i * m i
  let s_left : Finset (Fin S.left.count → ℕ) := Fintype.piFinset (fun i => Finset.Iic (m i))
  let s_right : Finset (Fin S.right.count → ℕ) := Fintype.piFinset (fun _ => Finset.Iic K)
  (s_left ×ˢ s_right).image (fun p => Fin.append p.1 p.2)

open Classical in
private lemma residualRecursiveBound_snd_of_not_mem_blockSndSupport
    (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (m : Fin S.left.count → ℕ) (μ : AdditiveFastIndex S)
    (hleft : residualLeftPart μ ≤ m)
    (hnot : μ ∉ blockSndSupport S m) :
    (residualRecursiveBound S J cauchy μ).2 = 0 := by
  let K := ∑ i, S.left.weight i * m i
  have hleft_charge : additiveLeftCharge S μ ≤ K := by
    dsimp [additiveLeftCharge, K]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.mul_le_mul_left (S.left.weight i) (hleft i)
  have hmem_left : residualLeftPart μ ∈ Fintype.piFinset (fun i => Finset.Iic (m i)) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Iic]
    exact hleft i
  have hnot_right : residualRightPart μ ∉ Fintype.piFinset (fun _ : Fin S.right.count => Finset.Iic K) := by
    intro hmem_right
    apply hnot
    dsimp [blockSndSupport, K]
    rw [Finset.mem_image]
    refine ⟨(residualLeftPart μ, residualRightPart μ), ?_, append_residualParts S μ⟩
    rw [Finset.mem_product]
    exact ⟨hmem_left, hmem_right⟩
  rw [Fintype.mem_piFinset] at hnot_right
  push Not at hnot_right
  rcases hnot_right with ⟨j, hj⟩
  rw [Finset.mem_Iic] at hj
  have hj_gt : K < residualRightPart μ j := by omega
  have hpos : 0 < S.right.weight j := S.right.positive j
  have hle : residualRightPart μ j ≤ S.right.weight j * residualRightPart μ j := by
    have h1 : 1 ≤ S.right.weight j := hpos
    calc residualRightPart μ j = 1 * residualRightPart μ j := by rw [one_mul]
      _ ≤ S.right.weight j * residualRightPart μ j := Nat.mul_le_mul_right _ h1
  have hsum_le : S.right.weight j * residualRightPart μ j ≤ ∑ j', S.right.weight j' * residualRightPart μ j' :=
    Finset.single_le_sum (f := fun j' => S.right.weight j' * residualRightPart μ j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hright_gt : K < additiveRightCharge S μ := by
    calc K < residualRightPart μ j := hj_gt
      _ ≤ S.right.weight j * residualRightPart μ j := hle
      _ ≤ additiveRightCharge S μ := hsum_le
  have himbal : additiveImbalance S μ ≠ 0 := by
    dsimp [additiveImbalance]
    intro heq
    omega
  have hbound_eq := WellFounded.fix_eq (wellFounded_lt (α := AdditiveFastIndex S))
    (fun μ rec =>
      let β : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
      let βc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
      (if additiveImbalance S μ ≠ 0 then
          J μ * (residualCompositionMajorant S β μ + cauchy μ * residualDriftMajorant S β βc μ)
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionMajorant S β μ else 0))
    μ
  dsimp [residualRecursiveBound]
  rw [hbound_eq]
  dsimp
  have hcond : ¬(additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ) := by
    intro h
    exact himbal h.1
  simp [hcond]

private lemma sum_residualLeftPart_pos_of_snd_ne_zero (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (h2 : (residualRecursiveBound S J cauchy μ).2 ≠ 0) :
    1 ≤ ∑ i, residualLeftPart μ i := by
  have hne : residualLeftPart μ ≠ 0 := by
    intro h0
    exact h2 (residualRecursiveBound_snd_of_left_zero S J cauchy μ h0)
  have : ∃ i, residualLeftPart μ i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hne
    ext i
    exact hzero i
  rcases this with ⟨i, hi⟩
  have hpos : 1 ≤ residualLeftPart μ i := Nat.pos_of_ne_zero hi
  have hsum : residualLeftPart μ i ≤ ∑ j, residualLeftPart μ j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hpos.trans hsum

private lemma blockWeights_prod_le_mul_y (S : AdditiveBSpec) (e y : ℝ)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hy : 0 ≤ y) (μ : AdditiveFastIndex S)
    (h1 : 1 ≤ ∑ i, residualLeftPart μ i) :
    ∏ i : Fin (S.left.count + S.right.count), (blockWeights S e y i) ^ μ i ≤
      e * y ^ (∑ j, residualRightPart μ j) := by
  rw [blockWeights_prod]
  have he_pow : e ^ (∑ i, residualLeftPart μ i) ≤ e := by
    have h := pow_le_pow_of_le_one he he1 h1
    rwa [pow_one] at h
  exact mul_le_mul_of_nonneg_right he_pow (pow_nonneg hy _)

open Classical in
private lemma eval_realFastPolynomial_block_snd_le (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ) (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ)
    (m : Fin S.left.count → ℕ) (e y : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) (hy : 0 ≤ y) (L : ℕ) :
    MvPolynomial.eval (blockWeights S e y) (realFastPolynomial L
      (fun ν => if ν ∈ blockSndSupport S m then (residualRecursiveBound S J cauchy ν).2 else 0)) ≤
      e * ∑ μ ∈ blockSndSupport S m, y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).2 := by
  let w := blockWeights S e y
  let βc : AdditiveFastIndex S → ℝ := fun ν =>
    if ν ∈ blockSndSupport S m then (residualRecursiveBound S J cauchy ν).2 else 0
  rw [eval_realFastPolynomial_eq]
  let s := (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (L + 1))).filter
    (fun μ => (∑ i, (μ i).val) ≤ L)
  let to_idx : (Fin (S.left.count + S.right.count) → Fin (L + 1)) → AdditiveFastIndex S :=
    fun μ => fun i => (μ i).val
  have hginj : Set.InjOn to_idx (↑s : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) := by
    intro μ₁ _ μ₂ _ heq
    funext i
    exact Fin.ext (congrFun heq i)
  have hterm : ∀ μ ∈ s, βc (to_idx μ) * ∏ i, w i ^ (to_idx μ i) =
      if to_idx μ ∈ blockSndSupport S m ∧ (residualRecursiveBound S J cauchy (to_idx μ)).2 ≠ 0 then
        (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i)
      else 0 := by
    intro μ _
    dsimp [βc]
    by_cases hcond : to_idx μ ∈ blockSndSupport S m ∧ (residualRecursiveBound S J cauchy (to_idx μ)).2 ≠ 0
    · rw [ite_eq_left hcond, ite_eq_left hcond.1]
    · rw [ite_eq_right hcond]
      by_cases hmem : to_idx μ ∈ blockSndSupport S m
      · rw [ite_eq_left hmem]
        have : (residualRecursiveBound S J cauchy (to_idx μ)).2 = 0 := by
          by_contra hne
          exact hcond ⟨hmem, hne⟩
        rw [this, zero_mul]
      · rw [ite_eq_right hmem, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  let s_supp := s.filter (fun μ => to_idx μ ∈ blockSndSupport S m ∧ (residualRecursiveBound S J cauchy (to_idx μ)).2 ≠ 0)
  have hle_term : ∀ μ ∈ s_supp,
      (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i) ≤
        e * (y ^ (∑ j, residualRightPart (to_idx μ) j) * (residualRecursiveBound S J cauchy (to_idx μ)).2) := by
    intro μ hμ
    rw [Finset.mem_filter] at hμ
    have hpos := sum_residualLeftPart_pos_of_snd_ne_zero S J cauchy (to_idx μ) hμ.2.2
    have hw_le := blockWeights_prod_le_mul_y S e y he he1 hy (to_idx μ) hpos
    have h2_nonneg := (residualRecursiveBound_nonneg S J cauchy hJ hc (to_idx μ)).2
    calc (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i)
      _ ≤ (residualRecursiveBound S J cauchy (to_idx μ)).2 * (e * y ^ (∑ j, residualRightPart (to_idx μ) j)) :=
        mul_le_mul_of_nonneg_left hw_le h2_nonneg
      _ = e * (y ^ (∑ j, residualRightPart (to_idx μ) j) * (residualRecursiveBound S J cauchy (to_idx μ)).2) := by ring
  have hsum1 : (∑ μ ∈ s_supp, (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i)) ≤
      ∑ μ ∈ s_supp, e * (y ^ (∑ j, residualRightPart (to_idx μ) j) * (residualRecursiveBound S J cauchy (to_idx μ)).2) :=
    Finset.sum_le_sum hle_term
  have hinj_supp : Set.InjOn to_idx (↑s_supp : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) :=
    fun μ₁ h₁ μ₂ h₂ heq => hginj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq
  let g := fun ν => e * (y ^ (∑ j, residualRightPart ν j) * (residualRecursiveBound S J cauchy ν).2)
  have hsum_eq_img : (∑ μ ∈ s_supp, g (to_idx μ)) = ∑ ν ∈ s_supp.image to_idx, g ν :=
    (Finset.sum_image hinj_supp).symm
  change (∑ μ ∈ s_supp, _) ≤ ∑ μ ∈ s_supp, g (to_idx μ) at hsum1
  rw [hsum_eq_img] at hsum1
  have hsub : s_supp.image to_idx ⊆ blockSndSupport S m := by
    intro ν hν
    rw [Finset.mem_image] at hν
    rcases hν with ⟨μ, hμ, rfl⟩
    rw [Finset.mem_filter] at hμ
    exact hμ.2.1
  have hnonneg_term : ∀ ν,
      0 ≤ e * (y ^ (∑ j, residualRightPart ν j) * (residualRecursiveBound S J cauchy ν).2) := fun ν =>
    mul_nonneg he (mul_nonneg (pow_nonneg hy _) (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2)
  have hsum2 : (∑ ν ∈ s_supp.image to_idx, g ν) ≤ ∑ ν ∈ blockSndSupport S m, g ν :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ν _ _ => hnonneg_term ν)
  have hsum3 : (∑ ν ∈ blockSndSupport S m, g ν) =
      e * ∑ ν ∈ blockSndSupport S m, y ^ (∑ j, residualRightPart ν j) * (residualRecursiveBound S J cauchy ν).2 := by
    dsimp [g]
    rw [← Finset.mul_sum]
  exact hsum1.trans (hsum2.trans_eq hsum3)

private def blockInitialSet (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) (N : ℕ) : Finset (AdditiveFastIndex S) :=
  let s_left : Finset (Fin S.left.count → ℕ) := Fintype.piFinset (fun i => Finset.Iic (m i))
  let s_right : Finset (Fin S.right.count → ℕ) := Fintype.piFinset (fun _ => Finset.Iic N)
  ((s_left ×ˢ s_right).image (fun p => Fin.append p.1 p.2)).filter
    (fun μ => residualLeftPart μ ≠ 0 ∧ ∑ j, residualRightPart μ j < N)

private lemma mem_blockInitialSet_of_conditions (S : AdditiveBSpec)
    (m : Fin S.left.count → ℕ) (N : ℕ) (μ : AdditiveFastIndex S)
    (hleft : residualLeftPart μ ≤ m) (hne : residualLeftPart μ ≠ 0)
    (hdeg : ∑ j, residualRightPart μ j < N) :
    μ ∈ blockInitialSet S m N := by
  dsimp [blockInitialSet]
  rw [Finset.mem_filter]
  refine ⟨?_, ⟨hne, hdeg⟩⟩
  rw [Finset.mem_image]
  refine ⟨(residualLeftPart μ, residualRightPart μ), ?_, append_residualParts S μ⟩
  rw [Finset.mem_product]
  refine ⟨?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Iic]
    exact hleft i
  · rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Iic]
    dsimp
    have hj : residualRightPart μ j ≤ ∑ j', residualRightPart μ j' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

private lemma sum_residualLeftPart_pos_of_mem_blockInitialSet (S : AdditiveBSpec)
    (m : Fin S.left.count → ℕ) (N : ℕ) (μ : AdditiveFastIndex S)
    (hμ : μ ∈ blockInitialSet S m N) :
    1 ≤ ∑ i, residualLeftPart μ i := by
  dsimp [blockInitialSet] at hμ
  rw [Finset.mem_filter] at hμ
  have hne := hμ.2.1
  have : ∃ i, residualLeftPart μ i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hne
    ext i
    exact hzero i
  rcases this with ⟨i, hi⟩
  have hpos : 1 ≤ residualLeftPart μ i := Nat.pos_of_ne_zero hi
  have hsum : residualLeftPart μ i ≤ ∑ j, residualLeftPart μ j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hpos.trans hsum

open Classical in
private lemma block_row_summable (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (hJrow : ∀ (m : Fin S.left.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ,
      residualLeftPart μ ≤ m → N ≤ ∑ j, residualRightPart μ j → J μ ≤ ε)
    (hcrow : ∀ m : Fin S.left.count → ℕ, ∃ C : ℝ, ∀ μ, residualLeftPart μ ≤ m → cauchy μ ≤ C)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S)
    (m : Fin S.left.count → ℕ) :
    Summable (fun n : Fin S.right.count → ℕ =>
      y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) := by
  rcases hcrow m with ⟨C₁, hC₁⟩
  let C₁' := max 0 C₁
  have hC₁' : ∀ μ, residualLeftPart μ ≤ m → cauchy μ ≤ C₁' := fun μ hμ =>
    (hC₁ μ hμ).trans (le_max_right 0 C₁)
  have hC₁'_nonneg : 0 ≤ C₁' := le_max_left 0 C₁
  have hc_pos := cauchy_constant_pos S
  have hr_pos := S.stateRadius_positive
  let Z := S.stateRadius / (2 * residualCauchyConstant S)
  have hZ_pos : 0 < Z := div_pos hr_pos (mul_pos (by linarith) hc_pos)
  have hZ_nonneg : 0 ≤ Z := hZ_pos.le
  have hZc : 2 * residualCauchyConstant S * Z ≤ S.stateRadius := by
    dsimp [Z]
    rw [mul_div_cancel₀ _ (by positivity)]
  let M_snd := ∑ μ ∈ blockSndSupport S m, y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).2
  have hM_snd_nonneg : 0 ≤ M_snd :=
    Finset.sum_nonneg fun μ _ => mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc μ).2
  let M_comp := 2 * S.field.bound * blockPhi S y
  have hM_comp_nonneg : 0 ≤ M_comp := by
    have hb_nonneg : 0 ≤ 2 * S.field.bound := mul_nonneg (by linarith) S.field.bound_positive.le
    refine mul_nonneg hb_nonneg ?_
    have hdiv : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2 := by
      rw [div_le_iff₀ S.profileRadius_positive]
      linarith
    have hsub : 0 < 1 - residualCauchyConstant S * y / S.profileRadius := by linarith
    have hsub_le : 1 - residualCauchyConstant S * y / S.profileRadius ≤ 1 := by
      have : 0 ≤ residualCauchyConstant S * y / S.profileRadius := div_nonneg (mul_nonneg hc_pos.le hy.le) S.profileRadius_positive.le
      linarith
    have hinv : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ := one_le_inv₀ hsub |>.mpr hsub_le
    have hpow : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) := one_le_pow₀ hinv
    dsimp [blockPhi]
    linarith
  let M_tail := M_comp + C₁' * Z * y * M_snd
  have hM_tail_nonneg : 0 ≤ M_tail := by
    refine add_nonneg hM_comp_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₁'_nonneg hZ_nonneg) hy.le) hM_snd_nonneg)
  let ε := (Z / 8) / (M_tail + 1)
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  have hε_mul : ε * M_tail ≤ Z / 8 := by
    calc ε * M_tail
      _ = (M_tail / (M_tail + 1)) * (Z / 8) := by ring
      _ ≤ 1 * (Z / 8) := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by linarith)) (by linarith)
      _ = Z / 8 := one_mul _
  rcases hJrow m ε hε_pos with ⟨N, hN⟩
  let K₀ := ∑ μ ∈ blockInitialSet S m N, y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1
  have hK₀_nonneg : 0 ≤ K₀ :=
    Finset.sum_nonneg fun μ _ => mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1
  let e := min y (min 1 ((Z / 8) / (K₀ + 1)))
  have he_pos : 0 < e := lt_min hy (lt_min (by linarith) (div_pos (by linarith) (by linarith)))
  have he_le_y : e ≤ y := min_le_left y _
  have he_le_one : e ≤ 1 := (min_le_right y _).trans (min_le_left 1 _)
  have he_le_div : e ≤ (Z / 8) / (K₀ + 1) := (min_le_right y _).trans (min_le_right 1 _)
  have he_mul : e * K₀ ≤ Z / 8 := by
    calc e * K₀
      _ ≤ ((Z / 8) / (K₀ + 1)) * K₀ := mul_le_mul_of_nonneg_right he_le_div hK₀_nonneg
      _ = (K₀ / (K₀ + 1)) * (Z / 8) := by ring
      _ ≤ 1 * (Z / 8) := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by linarith)) (by linarith)
      _ = Z / 8 := one_mul _
  let w := blockWeights S e y
  have hw_nonneg : ∀ j, 0 ≤ w j := blockWeights_nonneg S e y he_pos.le hy.le
  have hwc : ∀ j, 2 * residualCauchyConstant S * w j ≤ S.profileRadius :=
    blockWeights_cauchy_le S e y he_le_y hyc
  have hdeg : ∀ L : ℕ, ∀ u : Finset (AdditiveFastIndex S),
      (∀ μ ∈ u, residualLeftPart μ ≤ m ∧ additiveFastDegree μ ≤ L) →
      ∑ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤ Z := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro u hu
      let β : AdditiveFastIndex S → ℝ := fun ν =>
        if residualLeftPart ν ≤ m ∧ additiveFastDegree ν < L then
          (residualRecursiveBound S J cauchy ν).1 else 0
      have hβ_nonneg : ∀ ν, 0 ≤ β ν := by
        intro ν
        dsimp [β]
        split_ifs
        · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
        · rfl
      have hZ_poly : MvPolynomial.eval w (realFastPolynomial L β) ≤ Z :=
        eval_realFastPolynomial_block_le_Z S J cauchy m e y Z hZ_nonneg L ih β rfl
      let CompPoly := (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
            else realFastPolynomial L β)) (realFastPolynomial L (residualFieldMajorant S))
      have heval_comp : MvPolynomial.eval w CompPoly ≤ M_comp := by
        have hcomp_le := eval_residualComposition_le S L β hβ_nonneg w hw_nonneg hwc Z hZ_poly hZc
        have hphi_le := blockPhi_bound S e y he_pos.le he_le_y hyc
        have hb_nonneg : 0 ≤ 2 * S.field.bound := mul_nonneg (by linarith) S.field.bound_positive.le
        calc MvPolynomial.eval w CompPoly
          _ ≤ 2 * S.field.bound * ((∏ j, (1 - residualCauchyConstant S * w j / S.profileRadius)⁻¹) - 1) := hcomp_le
          _ ≤ 2 * S.field.bound * blockPhi S y := mul_le_mul_of_nonneg_left hphi_le hb_nonneg
          _ = M_comp := rfl
      let βc' : AdditiveFastIndex S → ℝ := fun ν =>
        if ν ∈ blockSndSupport S m then (residualRecursiveBound S J cauchy ν).2 else 0
      have hβc'_nonneg : ∀ ν, 0 ≤ βc' ν := by
        intro ν
        dsimp [βc']
        split_ifs
        · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
        · rfl
      let P_drift := realFastPolynomial L β * realFastPolynomial L βc'
      have heval_drift : MvPolynomial.eval w P_drift ≤ Z * (e * M_snd) := by
        dsimp [P_drift]
        rw [map_mul]
        have hsnd_le := eval_realFastPolynomial_block_snd_le S J cauchy hJ hc m e y he_pos.le he_le_one hy.le L
        have heval_βc'_nonneg : 0 ≤ MvPolynomial.eval w (realFastPolynomial L βc') := by
          rw [eval_realFastPolynomial_eq]
          refine Finset.sum_nonneg fun ν _ => mul_nonneg (hβc'_nonneg _) ?_
          exact Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
        exact mul_le_mul hZ_poly hsnd_le heval_βc'_nonneg hZ_nonneg
      let f_idx : AdditiveFastIndex S → (Fin (S.left.count + S.right.count) →₀ ℕ) :=
        fun μ => Finsupp.equivFunOnFinite.symm μ
      have hinj_f : Set.InjOn f_idx (↑u : Set (AdditiveFastIndex S)) :=
        fun _ _ _ _ heq => Finsupp.equivFunOnFinite.symm.injective heq
      have hcomp_sum : ∑ μ ∈ u, CompPoly.coeff (f_idx μ) * ∏ i, w i ^ μ i ≤ M_comp := by
        have hle := (sum_coeff_mul_le_eval CompPoly (fun a => compPoly_coeff_nonneg S L β hβ_nonneg a) w hw_nonneg (u.image f_idx)).trans heval_comp
        have hsum_eq : (∑ a ∈ u.image f_idx, CompPoly.coeff a * ∏ i, w i ^ a i) =
            ∑ μ ∈ u, CompPoly.coeff (f_idx μ) * ∏ i, w i ^ μ i := by
          rw [Finset.sum_image hinj_f]
          rfl
        rwa [hsum_eq] at hle
      have hdrift_coeff_nonneg : ∀ a, 0 ≤ P_drift.coeff a := fun a =>
        coeff_mul_nonneg (realFastPolynomial L β) (realFastPolynomial L βc')
          (fun a => realFastPolynomial_coeff_nonneg L β hβ_nonneg a)
          (fun a => realFastPolynomial_coeff_nonneg L βc' hβc'_nonneg a) a
      have hdrift_sum : ∑ μ ∈ u, P_drift.coeff (f_idx μ) * ∏ i, w i ^ μ i ≤ Z * (e * M_snd) := by
        have hle := (sum_coeff_mul_le_eval P_drift hdrift_coeff_nonneg w hw_nonneg (u.image f_idx)).trans heval_drift
        have hsum_eq : (∑ a ∈ u.image f_idx, P_drift.coeff a * ∏ i, w i ^ a i) =
            ∑ μ ∈ u, P_drift.coeff (f_idx μ) * ∏ i, w i ^ μ i := by
          rw [Finset.sum_image hinj_f]
          rfl
        rwa [hsum_eq] at hle
      have hterm_le : ∀ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤
          J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by
        intro μ hμ
        let β_prev : AdditiveFastIndex S → ℝ := fun ν =>
          if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
        let βc_prev : AdditiveFastIndex S → ℝ := fun ν =>
          if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
        have hβ_prev_nonneg : ∀ ν, 0 ≤ β_prev ν := fun ν => by
          dsimp [β_prev]
          by_cases hlt : ν < μ
          · rw [ite_eq_left hlt]
            exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
          · rw [ite_eq_right hlt]
        have hβc_prev_nonneg : ∀ ν, 0 ≤ βc_prev ν := fun ν => by
          dsimp [βc_prev]
          by_cases hlt : ν < μ
          · rw [ite_eq_left hlt]
            exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
          · rw [ite_eq_right hlt]
        have hβ_mono : ∀ ν, β_prev ν ≤ β ν := by
          intro ν
          dsimp [β_prev, β]
          by_cases hlt : ν < μ
          · rw [ite_eq_left hlt]
            have hleft_ν : residualLeftPart ν ≤ m := by
              have h1 : ν ≤ μ := hlt.le
              have h2 : residualLeftPart ν ≤ residualLeftPart μ := fun i => h1 (Fin.castAdd S.right.count i)
              exact fun i => (h2 i).trans ((hu μ hμ).1 i)
            have hdeg_ν : additiveFastDegree ν < L :=
              (additiveFastDegree_lt_of_lt hlt).trans_le (hu μ hμ).2
            have hcond : residualLeftPart ν ≤ m ∧ additiveFastDegree ν < L := ⟨hleft_ν, hdeg_ν⟩
            rw [ite_eq_left hcond]
          · rw [ite_eq_right hlt]
            by_cases hcond : residualLeftPart ν ≤ m ∧ additiveFastDegree ν < L
            · rw [ite_eq_left hcond]
              exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
            · rw [ite_eq_right hcond]
        have hβc_mono : ∀ ν, βc_prev ν ≤ βc' ν := by
          intro ν
          dsimp [βc_prev, βc']
          by_cases hlt : ν < μ
          · rw [ite_eq_left hlt]
            by_cases hmem : ν ∈ blockSndSupport S m
            · rw [ite_eq_left hmem]
            · rw [ite_eq_right hmem]
              have hleft_ν : residualLeftPart ν ≤ m := by
                have h1 : ν ≤ μ := hlt.le
                have h2 : residualLeftPart ν ≤ residualLeftPart μ := fun i => h1 (Fin.castAdd S.right.count i)
                exact fun i => (h2 i).trans ((hu μ hμ).1 i)
              rw [residualRecursiveBound_snd_of_not_mem_blockSndSupport S J cauchy m ν hleft_ν hmem]
          · rw [ite_eq_right hlt]
            by_cases hmem : ν ∈ blockSndSupport S m
            · rw [ite_eq_left hmem]
              exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
            · rw [ite_eq_right hmem]
        have hmono := residual_majorants_mono S β_prev β βc_prev βc'
          hβ_prev_nonneg hβ_mono hβc_prev_nonneg hβc_mono μ L (hu μ hμ).2
        rw [residualRecursiveBound_eq S J cauchy μ]
        dsimp only
        change (∏ i, w i ^ μ i) * (if additiveImbalance S μ ≠ 0 then
            J μ * (residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ)
          else 0) ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)))
        have hw_prod_nonneg : 0 ≤ ∏ i, w i ^ μ i :=
          Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
        by_cases himbal : additiveImbalance S μ ≠ 0
        · rw [ite_eq_left himbal]
          have hcauchy_le := hC₁' μ (hu μ hμ).1
          have hdrift_nonneg : 0 ≤ residualDriftMajorant S β_prev βc_prev μ := by
            dsimp [residualDriftMajorant]
            exact coeff_mul_nonneg _ _
              (fun a => realFastPolynomial_coeff_nonneg _ β_prev hβ_prev_nonneg a)
              (fun a => realFastPolynomial_coeff_nonneg _ βc_prev hβc_prev_nonneg a) _
          have hF_nonneg := residualCompositionMajorant_nonneg S β_prev hβ_prev_nonneg μ
          have hinside : residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ ≤
              CompPoly.coeff (f_idx μ) + C₁' * P_drift.coeff (f_idx μ) := by
            refine add_le_add hmono.1 ?_
            exact mul_le_mul hcauchy_le hmono.2 hdrift_nonneg hC₁'_nonneg
          calc (∏ i, w i ^ μ i) * (J μ * (residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ))
            _ = J μ * ((residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ) * ∏ i, w i ^ μ i) := by ring
            _ ≤ J μ * ((CompPoly.coeff (f_idx μ) + C₁' * P_drift.coeff (f_idx μ)) * ∏ i, w i ^ μ i) := by
              refine mul_le_mul_of_nonneg_left ?_ (hJ μ)
              exact mul_le_mul_of_nonneg_right hinside hw_prod_nonneg
            _ = J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                  C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by ring
        · rw [ite_eq_right himbal]
          have h_rhs_nonneg : 0 ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by
            refine mul_nonneg (hJ μ) (add_nonneg ?_ ?_)
            · exact mul_nonneg (compPoly_coeff_nonneg S L β hβ_nonneg _) hw_prod_nonneg
            · exact mul_nonneg hC₁'_nonneg (mul_nonneg (hdrift_coeff_nonneg _) hw_prod_nonneg)
          calc (∏ i, w i ^ μ i) * 0 = 0 := mul_zero _
            _ ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                  C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := h_rhs_nonneg
      have hsplit1 : ∑ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 =
          (∑ μ ∈ u.filter (fun μ => residualLeftPart μ = 0), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) +
          (∑ μ ∈ u.filter (fun μ => ¬(residualLeftPart μ = 0)), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) :=
        (Finset.sum_filter_add_sum_filter_not u (fun μ => residualLeftPart μ = 0) _).symm
      have hsplit2 : (∑ μ ∈ u.filter (fun μ => ¬(residualLeftPart μ = 0)), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) =
          (∑ μ ∈ (u.filter (fun μ => ¬(residualLeftPart μ = 0))).filter (fun μ => ∑ j, residualRightPart μ j < N), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) +
          (∑ μ ∈ (u.filter (fun μ => ¬(residualLeftPart μ = 0))).filter (fun μ => ¬(∑ j, residualRightPart μ j < N)), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) :=
        (Finset.sum_filter_add_sum_filter_not (u.filter (fun μ => ¬(residualLeftPart μ = 0))) (fun μ => ∑ j, residualRightPart μ j < N) _).symm
      let u_pure := u.filter (fun μ => residualLeftPart μ = 0)
      have hsum_pure : (∑ μ ∈ u_pure, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤ Z / 2 := by
        have hterm_pure : ∀ μ ∈ u_pure, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 =
            y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy (Fin.append 0 (residualRightPart μ))).1 := by
          intro μ hμ
          rw [Finset.mem_filter] at hμ
          rw [blockWeights_prod_of_left_zero S e y μ hμ.2]
          have hμ_eq : μ = Fin.append 0 (residualRightPart μ) := by
            have h := append_residualParts S μ
            rw [hμ.2] at h
            exact h.symm
          exact congrArg (fun x => y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy x).1) hμ_eq
        rw [Finset.sum_congr rfl hterm_pure]
        have hinj_pure : Set.InjOn residualRightPart (↑u_pure : Set (AdditiveFastIndex S)) := by
          intro μ₁ h₁ μ₂ h₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          have h1 := append_residualParts S μ₁
          have h2 := append_residualParts S μ₂
          rw [h₁.2] at h1
          rw [h₂.2] at h2
          rw [← h1, ← h2, heq]
        have hsum_eq_pure := (Finset.sum_image (f := fun n => y ^ (∑ j, n j) *
            (residualRecursiveBound S J cauchy (Fin.append 0 n)).1) hinj_pure).symm
        rw [hsum_eq_pure]
        have hle := pure_row_sum_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall (u_pure.image residualRightPart)
        have : 2 * C₀ * S.field.bound *
            ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤ Z / 2 := by
          dsimp [Z]
          rw [div_div]
          have hsmall' : 4 * (2 * C₀ * S.field.bound *
              ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)) ≤
              S.stateRadius / residualCauchyConstant S := by
            calc 4 * (2 * C₀ * S.field.bound *
                ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1))
              _ = 8 * C₀ * S.field.bound *
                  ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by ring
              _ ≤ S.stateRadius / residualCauchyConstant S := hsmall
          calc 2 * C₀ * S.field.bound *
              ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)
            _ ≤ (S.stateRadius / residualCauchyConstant S) / 4 := by linarith
            _ = S.stateRadius / (residualCauchyConstant S * 4) := by ring
            _ = S.stateRadius / (2 * residualCauchyConstant S * 2) := by ring
        exact hle.trans this
      let u₀ := (u.filter (fun μ => ¬(residualLeftPart μ = 0))).filter (fun μ => ∑ j, residualRightPart μ j < N)
      have hsum_0 : (∑ μ ∈ u₀, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤ Z / 8 := by
        have hu₀_sub : u₀ ⊆ blockInitialSet S m N := by
          intro μ hμ
          rw [Finset.mem_filter, Finset.mem_filter] at hμ
          have hleft := (hu μ hμ.1.1).1
          exact mem_blockInitialSet_of_conditions S m N μ hleft hμ.1.2 hμ.2
        have hterm_u₀ : ∀ μ ∈ u₀, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤
            e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1) := by
          intro μ hμ
          have hmem := hu₀_sub hμ
          have hpos := sum_residualLeftPart_pos_of_mem_blockInitialSet S m N μ hmem
          have hw_le := blockWeights_prod_le_mul_y S e y he_pos.le he_le_one hy.le μ hpos
          have h1_nonneg := (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1
          calc (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1
            _ ≤ (e * y ^ (∑ j, residualRightPart μ j)) * (residualRecursiveBound S J cauchy μ).1 :=
              mul_le_mul_of_nonneg_right hw_le h1_nonneg
            _ = e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1) := by ring
        have hsum_le_u₀ : (∑ μ ∈ u₀, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤
            ∑ μ ∈ u₀, e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1) :=
          Finset.sum_le_sum hterm_u₀
        have hnonneg_term_u₀ : ∀ μ, 0 ≤ e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1) := fun μ =>
          mul_nonneg he_pos.le (mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1)
        have hsum_sub : (∑ μ ∈ u₀, e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1)) ≤
            ∑ μ ∈ blockInitialSet S m N, e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hu₀_sub (fun μ _ _ => hnonneg_term_u₀ μ)
        have hsum_mul : (∑ μ ∈ blockInitialSet S m N, e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1)) =
            e * K₀ := by
          dsimp [K₀]
          rw [← Finset.mul_sum]
        exact hsum_le_u₀.trans (hsum_sub.trans (hsum_mul.trans_le he_mul))
      let u_tail := (u.filter (fun μ => ¬(residualLeftPart μ = 0))).filter (fun μ => ¬(∑ j, residualRightPart μ j < N))
      have hsum_tail : (∑ μ ∈ u_tail, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤ Z / 8 := by
        have hterm_tail : ∀ μ ∈ u_tail, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤
            ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by
          intro μ hμ
          have hμ_u : μ ∈ u := (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).1
          have hle_term := hterm_le μ hμ_u
          have hJ_le : J μ ≤ ε := by
            have hleft := (hu μ hμ_u).1
            have hright_ge : N ≤ ∑ j, residualRightPart μ j := by
              have := (Finset.mem_filter.mp hμ).2
              omega
            exact hN μ hleft hright_ge
          have hw_prod_nonneg : 0 ≤ ∏ i, w i ^ μ i :=
            Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
          have hinside_nonneg : 0 ≤ CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) := by
            refine add_nonneg ?_ ?_
            · exact mul_nonneg (compPoly_coeff_nonneg S L β hβ_nonneg _) hw_prod_nonneg
            · exact mul_nonneg hC₁'_nonneg (mul_nonneg (hdrift_coeff_nonneg _) hw_prod_nonneg)
          calc (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1
            _ ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := hle_term
            _ ≤ ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) :=
              mul_le_mul_of_nonneg_right hJ_le hinside_nonneg
        have hsum_le_tail : (∑ μ ∈ u_tail, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤
            ∑ μ ∈ u_tail, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) :=
          Finset.sum_le_sum hterm_tail
        have hsub_tail : u_tail ⊆ u := fun μ hμ => (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).1
        have hnonneg_tail : ∀ μ, 0 ≤ ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := fun μ => by
          have hw_prod_nonneg : 0 ≤ ∏ i, w i ^ μ i :=
            Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
          refine mul_nonneg hε_pos.le (add_nonneg ?_ ?_)
          · exact mul_nonneg (compPoly_coeff_nonneg S L β hβ_nonneg _) hw_prod_nonneg
          · exact mul_nonneg hC₁'_nonneg (mul_nonneg (hdrift_coeff_nonneg _) hw_prod_nonneg)
        have hsum_sub_tail : (∑ μ ∈ u_tail, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)))) ≤
            ∑ μ ∈ u, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_tail (fun μ _ _ => hnonneg_tail μ)
        have hsum_distrib : (∑ μ ∈ u, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)))) =
            ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) +
            (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) := by
          rw [← Finset.mul_sum]
          rw [Finset.sum_add_distrib]
          rw [← Finset.mul_sum]
          ring
        have hle_tail_const : ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) +
            (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) ≤
            ε * M_tail := by
          have h1 : ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) ≤ ε * M_comp :=
            mul_le_mul_of_nonneg_left hcomp_sum hε_pos.le
          have h2 : (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) ≤
              (ε * C₁') * (Z * (e * M_snd)) :=
            mul_le_mul_of_nonneg_left hdrift_sum (mul_nonneg hε_pos.le hC₁'_nonneg)
          have h3 : (ε * C₁') * (Z * (e * M_snd)) ≤ ε * (C₁' * Z * y * M_snd) := by
            have h_mid : (ε * C₁') * (Z * (e * M_snd)) = (ε * C₁' * Z * M_snd) * e := by ring
            have h_goal : ε * (C₁' * Z * y * M_snd) = (ε * C₁' * Z * M_snd) * y := by ring
            rw [h_mid, h_goal]
            have h_coeff : 0 ≤ ε * C₁' * Z * M_snd :=
              mul_nonneg (mul_nonneg (mul_nonneg hε_pos.le hC₁'_nonneg) hZ_nonneg) hM_snd_nonneg
            exact mul_le_mul_of_nonneg_left he_le_y h_coeff
          calc ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) +
              (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))
            _ ≤ ε * M_comp + (ε * C₁') * (Z * (e * M_snd)) := add_le_add h1 h2
            _ ≤ ε * M_comp + ε * (C₁' * Z * y * M_snd) := add_le_add le_rfl h3
            _ = ε * M_tail := by dsimp [M_tail]; ring
        exact hsum_le_tail.trans (hsum_sub_tail.trans (hsum_distrib.trans_le (hle_tail_const.trans hε_mul)))
      rw [hsplit1, hsplit2]
      change (∑ μ ∈ u_pure, _) + ((∑ μ ∈ u₀, _) + (∑ μ ∈ u_tail, _)) ≤ Z
      linarith [hsum_pure, hsum_0, hsum_tail]
  have hnonneg_term : ∀ n : Fin S.right.count → ℕ,
      0 ≤ y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 := fun n =>
    mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc _).1
  have hbound : ∀ u : Finset (Fin S.right.count → ℕ),
      ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 ≤
        Z / e ^ (∑ i, m i) := by
    intro u
    let u_idx := u.image (fun n => Fin.append m n)
    let L := (∑ i, m i) + ∑ n ∈ u, ∑ j, n j
    have hu_deg : ∀ μ ∈ u_idx, residualLeftPart μ ≤ m ∧ additiveFastDegree μ ≤ L := by
      intro μ hμ
      rw [Finset.mem_image] at hμ
      rcases hμ with ⟨n, hn, rfl⟩
      refine ⟨fun i => ?_, ?_⟩
      · dsimp [residualLeftPart]
        rw [Fin.append_left]
      · dsimp [additiveFastDegree, L]
        rw [Fin.sum_univ_add]
        have h1 : ∑ i : Fin S.left.count, Fin.append m n (Fin.castAdd S.right.count i) = ∑ i, m i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.append_left]
        have h2 : ∑ j : Fin S.right.count, Fin.append m n (Fin.natAdd S.left.count j) = ∑ j, n j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fin.append_right]
        rw [h1, h2]
        have : ∑ j, n j ≤ ∑ n' ∈ u, ∑ j, n' j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn
        omega
    have hsum_le := hdeg L u_idx hu_deg
    have hinj_app : Set.InjOn (fun n => Fin.append m n) (↑u : Set (Fin S.right.count → ℕ)) := by
      intro n₁ _ n₂ _ heq
      dsimp at heq
      ext j
      have := congrFun heq (Fin.natAdd S.left.count j)
      rw [Fin.append_right, Fin.append_right] at this
      exact this
    have hterm_app : (∑ μ ∈ u_idx, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) =
        ∑ n ∈ u, (∏ i, w i ^ (Fin.append m n i)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 :=
      Finset.sum_image hinj_app
    rw [hterm_app] at hsum_le
    have hprod_app : ∀ n ∈ u, ∏ i, w i ^ (Fin.append m n i) = e ^ (∑ i, m i) * y ^ (∑ j, n j) := fun n _ =>
      blockWeights_prod_append S e y m n
    have hcongr_prod : (∑ n ∈ u, (∏ i, w i ^ (Fin.append m n i)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) =
        ∑ n ∈ u, (e ^ (∑ i, m i) * y ^ (∑ j, n j)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 :=
      Finset.sum_congr rfl (fun n hn => by rw [hprod_app n hn])
    rw [hcongr_prod] at hsum_le
    have hfactor : (∑ n ∈ u, (e ^ (∑ i, m i) * y ^ (∑ j, n j)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) =
        e ^ (∑ i, m i) * ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
    rw [hfactor] at hsum_le
    have he_pow_pos : 0 < e ^ (∑ i, m i) := pow_pos he_pos _
    rw [mul_comm] at hsum_le
    exact (le_div_iff₀ he_pow_pos).mpr hsum_le
  exact summable_of_sum_le hnonneg_term hbound

private theorem residual_row_sums (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (hJrow : ∀ (m : Fin S.left.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ,
      residualLeftPart μ ≤ m → N ≤ ∑ j, residualRightPart μ j → J μ ≤ ε)
    (hcrow : ∀ m : Fin S.left.count → ℕ, ∃ C : ℝ, ∀ μ, residualLeftPart μ ≤ m → cauchy μ ≤ C)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    (∀ m : Fin S.left.count → ℕ,
      Summable (fun n : Fin S.right.count → ℕ =>
        y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) ∧
      Summable (fun n : Fin S.right.count → ℕ =>
        y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).2)) ∧
    (∑' n : Fin S.right.count → ℕ,
        y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1) ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
  refine ⟨fun m => ⟨?_, summable_snd_row S J cauchy y m⟩, ?_⟩
  · by_cases hm : m = 0
    · subst hm
      exact (pure_row_summable_and_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall).1
    · exact block_row_summable S J cauchy hJ hc C₀ hC₀ hJpure hJrow hcrow y hy hyc hsmall m
  · exact (pure_row_summable_and_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall).2

private lemma residualRecursiveBound_snd_of_right_zero (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) (hμ : residualRightPart μ = 0) :
    (residualRecursiveBound S J cauchy μ).2 = 0 := by
  classical
  rw [residualRecursiveBound, WellFounded.fix_eq]
  dsimp only
  have hcharge : additiveRightCharge S μ = 0 := by
    dsimp [additiveRightCharge]
    have hcoord (j : Fin S.right.count) : μ (Fin.natAdd S.left.count j) = 0 := congrFun hμ j
    simp [hcoord]
  have hcond : ¬(additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ) := by
    rintro ⟨himbal, hleft⟩
    dsimp [additiveImbalance] at himbal
    rw [hcharge] at himbal
    have heq : (0 : ℤ) = (additiveLeftCharge S μ : ℤ) := sub_eq_zero.mp himbal
    have : additiveLeftCharge S μ = 0 := Nat.cast_injective heq.symm
    rw [this] at hleft
    exact lt_irrefl 0 hleft
  simp [hcond]

private lemma residualRightPart_of_lt {S : AdditiveBSpec} {μ ν : AdditiveFastIndex S}
    (hμ : residualRightPart μ = 0) (h : ν < μ) :
    residualRightPart ν = 0 := by
  ext j
  dsimp [residualRightPart]
  have hle := h.le (Fin.natAdd S.left.count j)
  have heq : μ (Fin.natAdd S.left.count j) = 0 := congrFun hμ j
  exact Nat.le_zero.mp (heq ▸ hle)

private lemma summable_snd_col (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (y : ℝ) (n : Fin S.right.count → ℕ) :
    Summable (fun m : Fin S.left.count → ℕ =>
      y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).2) := by
  classical
  let K := ∑ j, S.right.weight j * n j
  let s : Finset (Fin S.left.count → ℕ) := Fintype.piFinset (fun _ => Finset.Iic K)
  refine summable_of_hasFiniteSupport ?_
  refine Set.Finite.subset (Finset.finite_toSet s) ?_
  intro m hm
  by_contra hnot
  have hms : m ∉ s := fun hmem => hnot (Finset.mem_coe.mpr hmem)
  rw [Fintype.mem_piFinset] at hms
  push Not at hms
  rcases hms with ⟨i, hi⟩
  rw [Finset.mem_Iic] at hi
  have hi_gt : K < m i := by omega
  have hpos : 0 < S.left.weight i := S.left.positive i
  have hle : m i ≤ S.left.weight i * m i := by
    have h1 : 1 ≤ S.left.weight i := hpos
    calc m i = 1 * m i := by rw [one_mul]
      _ ≤ S.left.weight i * m i := Nat.mul_le_mul_right (m i) h1
  have hsum_le : S.left.weight i * m i ≤ ∑ i', S.left.weight i' * m i' :=
    Finset.single_le_sum (f := fun i' => S.left.weight i' * m i') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hleft_gt : K < ∑ i', S.left.weight i' * m i' :=
    hi_gt.trans_le (hle.trans hsum_le)
  have hright_charge : additiveRightCharge S (Fin.append m n) = K := by
    dsimp [additiveRightCharge, K]
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    rw [Fin.append_right]
  have hleft_charge : additiveLeftCharge S (Fin.append m n) = ∑ i', S.left.weight i' * m i' := by
    dsimp [additiveLeftCharge]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    rw [Fin.append_left]
  have himbal : additiveImbalance S (Fin.append m n) ≠ 0 := by
    dsimp [additiveImbalance]
    rw [hright_charge, hleft_charge]
    intro heq
    have : (K : ℤ) = ((∑ i', S.left.weight i' * m i' : ℕ) : ℤ) := by linarith
    exact (ne_of_lt hleft_gt) (Nat.cast_injective this)
  have hsnd_zero : (residualRecursiveBound S J cauchy (Fin.append m n)).2 = 0 := by
    rw [residualRecursiveBound, WellFounded.fix_eq]
    dsimp only
    have hcond : ¬(additiveImbalance S (Fin.append m n) = 0 ∧ 0 < additiveLeftCharge S (Fin.append m n)) := by
      intro h
      exact himbal h.1
    simp [hcond]
  apply hm
  dsimp [Function.support]
  rw [hsnd_zero, mul_zero]

open Classical in
private lemma residualRecursiveBound_pure_col_fst_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀)
    (m : Fin S.left.count → ℕ) :
    (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤
      C₀ * residualCompositionMajorant S
        (fun ν => if ν < Fin.append m 0 then (residualRecursiveBound S J cauchy ν).1 else 0)
        (Fin.append m 0) := by
  classical
  let μ : AdditiveFastIndex S := Fin.append m 0
  have hμ_right : residualRightPart μ = 0 := by
    ext j
    dsimp [residualRightPart, μ]
    rw [Fin.append_right]
    rfl
  let β : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
  let βc : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
  have hβ_eq : β = fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0 := rfl
  have hβc_zero : βc = fun _ => 0 := by
    funext ν
    dsimp [βc]
    split_ifs with hν
    · have hν_right : residualRightPart ν = 0 := residualRightPart_of_lt hμ_right hν
      exact residualRecursiveBound_snd_of_right_zero S J cauchy ν hν_right
    · rfl
  have hdrift : residualDriftMajorant S β βc μ = 0 := by
    rw [hβc_zero]
    exact residualDriftMajorant_zero S β μ
  have hβ_nonneg : ∀ ν, 0 ≤ β ν := by
    intro ν
    dsimp [β]
    split_ifs with hν
    · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
    · exact le_rfl
  have hcomp_nonneg : 0 ≤ residualCompositionMajorant S β μ :=
    residualCompositionMajorant_nonneg S β hβ_nonneg μ
  have hbound_eq := WellFounded.fix_eq (wellFounded_lt (α := AdditiveFastIndex S))
    (fun μ rec =>
      let b : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
      let bc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
      (if additiveImbalance S μ ≠ 0 then
          J μ * (residualCompositionMajorant S b μ + cauchy μ * residualDriftMajorant S b bc μ)
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionMajorant S b μ else 0)) μ
  have hfst : (residualRecursiveBound S J cauchy μ).1 =
      if additiveImbalance S μ ≠ 0 then
        J μ * (residualCompositionMajorant S β μ + cauchy μ * residualDriftMajorant S β βc μ)
      else 0 := congrArg Prod.fst hbound_eq
  rw [hfst]
  rw [hdrift, mul_zero, add_zero]
  rw [hβ_eq]
  split_ifs with h_imbal
  · exact mul_le_mul (hJpure μ hμ_right) le_rfl (hβ_eq ▸ hcomp_nonneg) hC₀
  · exact mul_nonneg hC₀ (hβ_eq ▸ hcomp_nonneg)

private lemma residualRecursiveBound_zero_fst (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ) :
    (residualRecursiveBound S J cauchy (Fin.append 0 0)).1 = 0 := by
  rw [residualRecursiveBound, WellFounded.fix_eq]
  dsimp only
  have himbal : additiveImbalance S (Fin.append 0 0) = 0 := by
    dsimp [additiveImbalance, additiveRightCharge, additiveLeftCharge]
    have h1 : (fun j : Fin S.right.count => S.right.weight j * (Fin.append 0 0) (Fin.natAdd S.left.count j)) = fun _ => 0 := by
      funext j; rw [Fin.append_right]; simp
    have h2 : (fun i : Fin S.left.count => S.left.weight i * (Fin.append 0 0) (Fin.castAdd S.right.count i)) = fun _ => 0 := by
      funext i; rw [Fin.append_left]; simp
    rw [h1, h2, Finset.sum_const_zero, Finset.sum_const_zero]
    rfl
  simp [himbal]

private lemma additiveFastDegree_pure_col (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) :
    additiveFastDegree (Fin.append m (0 : Fin S.right.count → ℕ)) = ∑ i, m i := by
  dsimp [additiveFastDegree]
  rw [Fin.sum_univ_add]
  have hleft : ∑ i : Fin S.left.count, (Fin.append m (0 : Fin S.right.count → ℕ) (Fin.castAdd S.right.count i)) = ∑ i, m i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_left]
  have hright : ∑ j : Fin S.right.count, (Fin.append m (0 : Fin S.right.count → ℕ) (Fin.natAdd S.left.count j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Fin.append_right]
    rfl
  rw [hleft, hright, add_zero]

private lemma pure_col_phi_nonneg (S : AdditiveBSpec) (y : ℝ) (hy : 0 ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius) :
    0 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1 := by
  have hc := cauchy_constant_pos S
  have hρ := S.profileRadius_positive
  have hdiv : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hsub_pos : 0 < 1 - residualCauchyConstant S * y / S.profileRadius := by
    linarith
  have hsub_le_one : 1 - residualCauchyConstant S * y / S.profileRadius ≤ 1 := by
    have : 0 ≤ residualCauchyConstant S * y / S.profileRadius := div_nonneg (mul_nonneg hc.le hy) hρ.le
    linarith
  have hinv_ge_one : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ :=
    one_le_inv₀ hsub_pos |>.mpr hsub_le_one
  have hpow_ge_one : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count :=
    one_le_pow₀ hinv_ge_one
  linarith

private lemma pure_col_hZc (S : AdditiveBSpec) (C₀ y : ℝ) (hC₀ : 0 ≤ C₀) (hy : 0 ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    2 * residualCauchyConstant S *
      (2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)) ≤
      S.stateRadius := by
  have hc := cauchy_constant_pos S
  have hphi := pure_col_phi_nonneg S y hy hyc
  have hB := S.field.bound_positive.le
  have hsmall' : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
      residualCauchyConstant S ≤ S.stateRadius :=
    (le_div_iff₀ hc).mp hsmall
  have hterm_nonneg : 0 ≤ C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
      residualCauchyConstant S := by
    refine mul_nonneg (mul_nonneg (mul_nonneg hC₀ hB) hphi) hc.le
  calc 2 * residualCauchyConstant S *
      (2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)) =
      4 * (C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
        residualCauchyConstant S) := by ring
    _ ≤ 8 * (C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
        residualCauchyConstant S) := by linarith
    _ = 8 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
        residualCauchyConstant S := by ring
    _ ≤ S.stateRadius := hsmall'

private lemma pure_col_weights_nonneg (S : AdditiveBSpec) (y : ℝ) (hy : 0 ≤ y)
    (j : Fin (S.left.count + S.right.count)) :
    0 ≤ Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) j := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    exact hy
  · rw [Fin.append_right]
    exact le_rfl

private lemma pure_col_weights_cauchy_le (S : AdditiveBSpec) (y : ℝ)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (j : Fin (S.left.count + S.right.count)) :
    2 * residualCauchyConstant S * Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) j ≤ S.profileRadius := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    exact hyc
  · rw [Fin.append_right]
    dsimp
    rw [mul_zero]
    exact S.profileRadius_positive.le

private lemma prod_one_sub_pure_col_weights (S : AdditiveBSpec) (y : ℝ) :
    ∏ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) j) / S.profileRadius)⁻¹ =
    (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count := by
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin S.left.count,
      (1 - residualCauchyConstant S * (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.castAdd S.right.count i)) / S.profileRadius)⁻¹ =
    (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count := by
    have : ∀ i : Fin S.left.count,
        (1 - residualCauchyConstant S * (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.castAdd S.right.count i)) / S.profileRadius)⁻¹ =
        (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ := by
      intro i
      rw [Fin.append_left]
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hright : ∏ j : Fin S.right.count,
      (1 - residualCauchyConstant S * (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.natAdd S.left.count j)) / S.profileRadius)⁻¹ = 1 := by
    have : ∀ j : Fin S.right.count,
        (1 - residualCauchyConstant S * (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.natAdd S.left.count j)) / S.profileRadius)⁻¹ = 1 := by
      intro j
      rw [Fin.append_right]
      dsimp
      rw [mul_zero, zero_div, sub_zero, inv_one]
    simp_rw [this, Finset.prod_const_one]
  rw [hleft, hright, mul_one]

private lemma pure_col_weights_prod_eq_zero (S : AdditiveBSpec) (y : ℝ) (μ : AdditiveFastIndex S)
    (hμ : residualRightPart μ ≠ 0) :
    ∏ i : Fin (S.left.count + S.right.count),
      (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) i) ^ μ i = 0 := by
  rw [Fin.prod_univ_add]
  have : ∃ j : Fin S.right.count, μ (Fin.natAdd S.left.count j) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hμ
    ext j
    exact hzero j
  rcases this with ⟨j, hj⟩
  have hzero_j : (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.natAdd S.left.count j)) ^ μ (Fin.natAdd S.left.count j) = 0 := by
    rw [Fin.append_right]
    exact zero_pow hj
  have hright : ∏ j' : Fin S.right.count,
      (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.natAdd S.left.count j')) ^ μ (Fin.natAdd S.left.count j') = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hzero_j
  rw [hright, mul_zero]

private lemma pure_col_weights_prod_eq_pow_sum (S : AdditiveBSpec) (y : ℝ) (m : Fin S.left.count → ℕ) :
    ∏ i : Fin (S.left.count + S.right.count),
      (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) i) ^ (Fin.append m (0 : Fin S.right.count → ℕ) i) =
    y ^ (∑ i, m i) := by
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin S.left.count,
      (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.castAdd S.right.count i)) ^
        (Fin.append m (0 : Fin S.right.count → ℕ) (Fin.castAdd S.right.count i)) =
      y ^ (∑ i, m i) := by
    have : ∀ i : Fin S.left.count,
        (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.castAdd S.right.count i)) ^
          (Fin.append m (0 : Fin S.right.count → ℕ) (Fin.castAdd S.right.count i)) = y ^ m i := by
      intro i
      rw [Fin.append_left, Fin.append_left]
    simp_rw [this]
    exact Finset.prod_pow_eq_pow_sum Finset.univ m y
  have hright : ∏ j : Fin S.right.count,
      (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.natAdd S.left.count j)) ^
        (Fin.append m (0 : Fin S.right.count → ℕ) (Fin.natAdd S.left.count j)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Fin.append_right, Fin.append_right]
    exact pow_zero 0
  rw [hleft, hright, mul_one]

private lemma fin_append_zero_eq {k l : ℕ}
    (μ : Fin (k + l) → ℕ)
    (hright : ∀ j : Fin l, μ (Fin.natAdd k j) = 0) :
    μ = Fin.append (fun i => μ (Fin.castAdd l i)) (0 : Fin l → ℕ) := by
  ext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · rw [Fin.append_left]
  · rw [Fin.append_right]
    exact hright j

private lemma append_zero_injective {k l : ℕ} :
    Function.Injective (fun m : Fin k → ℕ => Fin.append m (0 : Fin l → ℕ)) := by
  intro m₁ m₂ heq
  ext i
  have := congrFun heq (Fin.castAdd l i)
  dsimp only at this
  rw [Fin.append_left, Fin.append_left] at this
  exact this

open Classical in
private lemma pure_col_sum_degree_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    ∀ L : ℕ, ∀ u : Finset (Fin S.left.count → ℕ),
      (∀ m ∈ u, ∑ i, m i ≤ L) →
      ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤
        2 * C₀ * S.field.bound *
          ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by
  intro L
  induction L with
  | zero =>
    intro u hu
    have hu_zero : ∀ m ∈ u, m = 0 := by
      intro m hm
      have hle := hu m hm
      ext i
      have hsingle : m i ≤ ∑ j, m j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.le_zero.mp (hsingle.trans hle)
    have hsum_le : ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤ 0 := by
      calc ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 =
          ∑ m ∈ u, 0 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hu_zero m hm]
            rw [residualRecursiveBound_zero_fst, mul_zero]
        _ = 0 := Finset.sum_const_zero
        _ ≤ 0 := le_rfl
    have hphi := pure_col_phi_nonneg S y hy.le hyc
    have hB := S.field.bound_positive.le
    have hZ_nonneg : 0 ≤ 2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀) hB) hphi
    exact hsum_le.trans hZ_nonneg
  | succ L ih =>
    intro u hu
    let Z := 2 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)
    let w : Fin (S.left.count + S.right.count) → ℝ :=
      Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ)
    let β' : AdditiveFastIndex S → ℝ := fun ν =>
      if residualRightPart ν = 0 ∧ additiveFastDegree ν ≤ L then
        (residualRecursiveBound S J cauchy ν).1 else 0
    have hβ'_nonneg : ∀ ν, 0 ≤ β' ν := by
      intro ν
      dsimp [β']
      split_ifs
      · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
      · exact le_rfl
    let P : MvPolynomial (Fin (S.left.count + S.right.count)) ℝ :=
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (S.left.count + S.right.count + 1) =>
        if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
        else realFastPolynomial (L + 1) β')) (realFastPolynomial (L + 1) (residualFieldMajorant S))
    have hP_nonneg : ∀ a, 0 ≤ P.coeff a := fun a =>
      compPoly_coeff_nonneg S (L + 1) β' hβ'_nonneg a
    have hZc : 2 * residualCauchyConstant S * Z ≤ S.stateRadius :=
      pure_col_hZc S C₀ y hC₀ hy.le hyc hsmall
    have hw_nonneg := pure_col_weights_nonneg S y hy.le
    have hwc := pure_col_weights_cauchy_le S y hyc
    have hZ : MvPolynomial.eval w (realFastPolynomial (L + 1) β') ≤ Z := by
      rw [eval_realFastPolynomial_eq]
      let I : Finset (Fin (S.left.count + S.right.count) → Fin (L + 2)) :=
        (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (L + 2))).filter
          (fun μ => (∑ i, (μ i).val) ≤ L + 1)
      let s_pure : Finset (Fin (S.left.count + S.right.count) → Fin (L + 2)) :=
        I.filter (fun μ => residualRightPart (fun i => (μ i).val) = 0 ∧
          (∑ i, residualLeftPart (fun i => (μ i).val) i) ≤ L)
      have h_subset : ∑ μ ∈ I, β' (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val =
          ∑ μ ∈ s_pure, β' (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro μ hμ hnot
        rw [Finset.mem_filter] at hnot
        push Not at hnot
        have hnot' := hnot hμ
        by_cases hright : residualRightPart (fun i => (μ i).val) = 0
        · let m := residualLeftPart (fun i => (μ i).val)
          have hdeg : L < ∑ i, m i := hnot' hright
          have hext : (fun i => (μ i).val) =
              Fin.append m (0 : Fin S.right.count → ℕ) :=
            fin_append_zero_eq (fun i => (μ i).val) (fun j => congrFun hright j)
          have hdeg_eq : additiveFastDegree (fun i => (μ i).val) =
              ∑ i, m i := by
            rw [hext]
            exact additiveFastDegree_pure_col S m
          dsimp [β']
          have : ¬(residualRightPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) ≤ L) := by
            intro hcond
            rw [hdeg_eq] at hcond
            omega
          rw [ite_eq_right this, zero_mul]
        · have hprod : ∏ i, w i ^ (μ i).val = 0 :=
            pure_col_weights_prod_eq_zero S y (fun i => (μ i).val) hright
          rw [hprod, mul_zero]
      rw [h_subset]
      let π (μ : Fin (S.left.count + S.right.count) → Fin (L + 2)) : Fin S.left.count → ℕ :=
        residualLeftPart (fun i => (μ i).val)
      let u_pure : Finset (Fin S.left.count → ℕ) := s_pure.image π
      let g (m : Fin S.left.count → ℕ) : ℝ :=
        y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1
      have h_term (μ : Fin (S.left.count + S.right.count) → Fin (L + 2)) (hμ : μ ∈ s_pure) :
          β' (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val = g (π μ) := by
        rw [Finset.mem_filter] at hμ
        rcases hμ.2 with ⟨hright, hdeg_le⟩
        let m := residualLeftPart (fun i => (μ i).val)
        have hext : (fun i => (μ i).val) =
            Fin.append m (0 : Fin S.right.count → ℕ) :=
          fin_append_zero_eq (fun i => (μ i).val) (fun j => congrFun hright j)
        have hdeg_eq : additiveFastDegree (fun i => (μ i).val) =
            ∑ i, m i := by
          rw [hext]
          exact additiveFastDegree_pure_col S m
        have hcond : residualRightPart (fun i => (μ i).val) = 0 ∧
            additiveFastDegree (fun i => (μ i).val) ≤ L := ⟨hright, hdeg_eq ▸ hdeg_le⟩
        have hprod : ∏ i, w i ^ (μ i).val = y ^ (∑ i, m i) := by
          calc ∏ i, w i ^ (μ i).val = ∏ i, w i ^ (Fin.append m 0 i) := by
                refine Finset.prod_congr rfl (fun i _ => ?_)
                rw [congrFun hext i]
            _ = y ^ (∑ i, m i) :=
                pure_col_weights_prod_eq_pow_sum S y m
        dsimp [β', g, m, π]
        rw [ite_eq_left hcond, hprod]
        conv_lhs =>
          arg 1
          arg 1
          rw [hext]
        rw [mul_comm]
      have h_inj : ∀ μ₁ ∈ s_pure, ∀ μ₂ ∈ s_pure, π μ₁ = π μ₂ → μ₁ = μ₂ := by
        intro μ₁ hμ₁ μ₂ hμ₂ heq
        rw [Finset.mem_filter] at hμ₁ hμ₂
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · have := congrFun heq i
          dsimp [π, residualLeftPart] at this
          exact this
        · have h1 := congrFun hμ₁.2.1 j
          have h2 := congrFun hμ₂.2.1 j
          dsimp [residualRightPart] at h1 h2
          rw [h1, h2]
      have h_sum_img : ∑ μ ∈ s_pure, β' (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val =
          ∑ m ∈ u_pure, g m := by
        rw [Finset.sum_congr rfl h_term]
        exact (Finset.sum_image h_inj).symm
      rw [h_sum_img]
      apply ih u_pure
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨μ, hμ, rfl⟩
      rw [Finset.mem_filter] at hμ
      exact hμ.2.2
    have heval_le := eval_residualComposition_le S (L + 1) β' hβ'_nonneg w hw_nonneg hwc Z hZ hZc
    rw [prod_one_sub_pure_col_weights S y] at heval_le
    let s : Finset (Fin (S.left.count + S.right.count) →₀ ℕ) :=
      u.image (fun m => Finsupp.equivFunOnFinite.symm (Fin.append m (0 : Fin S.right.count → ℕ)))
    have hsum_s_le := sum_coeff_mul_le_eval P hP_nonneg w hw_nonneg s
    have hsum_img : ∑ a ∈ s, P.coeff a * ∏ j, w j ^ a j =
        ∑ m ∈ u, P.coeff (Finsupp.equivFunOnFinite.symm (Fin.append m 0)) * y ^ (∑ i, m i) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun m hm => ?_)
        have hprod := pure_col_weights_prod_eq_pow_sum S y m
        have hext (j : Fin (S.left.count + S.right.count)) :
            (Finsupp.equivFunOnFinite.symm (Fin.append m (0 : Fin S.right.count → ℕ))) j = Fin.append m 0 j := by
          simp [Finsupp.equivFunOnFinite]
        simp_rw [hext]
        rw [hprod]
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := Finsupp.equivFunOnFinite.symm.injective heq
        exact append_zero_injective h1
    have hterm_le (m : Fin S.left.count → ℕ) (hm : m ∈ u) :
        (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤
          C₀ * P.coeff (Finsupp.equivFunOnFinite.symm (Fin.append m 0)) := by
      have h1 := residualRecursiveBound_pure_col_fst_le S J cauchy hJ hc C₀ hC₀ hJpure m
      refine h1.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC₀
      let β_m : AdditiveFastIndex S → ℝ :=
        fun ν => if ν < Fin.append m 0 then (residualRecursiveBound S J cauchy ν).1 else 0
      have hβ_m_nonneg : ∀ ν, 0 ≤ β_m ν := by
        intro ν
        dsimp [β_m]
        split_ifs with h
        · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
        · exact le_rfl
      have hβ_m_le : ∀ ν, β_m ν ≤ β' ν := by
        intro ν
        dsimp [β_m]
        split_ifs with h_lt
        · dsimp [β']
          have hright : residualRightPart (Fin.append m 0) = 0 := by
            ext j; rw [residualRightPart, Fin.append_right]
          have hν_right := residualRightPart_of_lt hright h_lt
          have hdeg_lt := additiveFastDegree_lt_of_lt h_lt
          rw [additiveFastDegree_pure_col S m] at hdeg_lt
          have hdeg_L : additiveFastDegree ν ≤ L := by
            have := hu m hm
            omega
          rw [ite_eq_left ⟨hν_right, hdeg_L⟩]
        · exact hβ'_nonneg ν
      have hmono := (residual_majorants_mono S β_m β' (fun _ => 0) (fun _ => 0)
        hβ_m_nonneg hβ_m_le (fun _ => le_rfl) (fun _ => le_rfl) (Fin.append m 0) (L + 1)
        (by rw [additiveFastDegree_pure_col S m]; exact hu m hm)).1
      exact hmono
    calc ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 =
        ∑ m ∈ u, (residualRecursiveBound S J cauchy (Fin.append m 0)).1 * y ^ (∑ i, m i) := by
          refine Finset.sum_congr rfl (fun m hm => by ring)
      _ ≤ ∑ m ∈ u, (C₀ * P.coeff (Finsupp.equivFunOnFinite.symm (Fin.append m 0))) * y ^ (∑ i, m i) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          refine mul_le_mul_of_nonneg_right (hterm_le m hm) (pow_nonneg hy.le _)
      _ = C₀ * ∑ m ∈ u, P.coeff (Finsupp.equivFunOnFinite.symm (Fin.append m 0)) * y ^ (∑ i, m i) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = C₀ * ∑ a ∈ s, P.coeff a * ∏ j, w j ^ a j := by rw [hsum_img]
      _ ≤ C₀ * MvPolynomial.eval w P := mul_le_mul_of_nonneg_left hsum_s_le hC₀
      _ ≤ C₀ * (2 * S.field.bound *
            ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)) :=
          mul_le_mul_of_nonneg_left heval_le hC₀
      _ = Z := by ring

private lemma pure_col_sum_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤
        S.stateRadius / residualCauchyConstant S)
    (u : Finset (Fin S.left.count → ℕ)) :
    ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by
  let L := ∑ m ∈ u, ∑ i, m i
  have hL : ∀ m ∈ u, ∑ i, m i ≤ L := fun m hm =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
  exact pure_col_sum_degree_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall L u hL

private lemma pure_col_summable_and_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    Summable (fun m : Fin S.left.count → ℕ =>
      y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1) ∧
    (∑' m : Fin S.left.count → ℕ,
        y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1) ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by
  have hnonneg : ∀ m : Fin S.left.count → ℕ,
      0 ≤ y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 := fun m =>
    mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc _).1
  have hbound := pure_col_sum_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall
  exact ⟨summable_of_sum_le hnonneg hbound, Real.tsum_le_of_sum_le hnonneg hbound⟩

private lemma blockWeights_cauchy_le_col (S : AdditiveBSpec) (e y : ℝ)
    (hey : e ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (j : Fin (S.left.count + S.right.count)) :
    2 * residualCauchyConstant S * blockWeights S y e j ≤ S.profileRadius := by
  have hc := cauchy_constant_pos S
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
  · dsimp [blockWeights]
    rw [Fin.append_left]
    exact hyc
  · dsimp [blockWeights]
    rw [Fin.append_right]
    have : 2 * residualCauchyConstant S * e ≤ 2 * residualCauchyConstant S * y :=
      mul_le_mul_of_nonneg_left hey (by positivity)
    exact this.trans hyc

private lemma blockWeights_prod_of_right_zero (S : AdditiveBSpec) (e y : ℝ)
    (μ : AdditiveFastIndex S) (hμ : residualRightPart μ = 0) :
    ∏ i : Fin (S.left.count + S.right.count), (blockWeights S y e i) ^ μ i =
      y ^ (∑ i, residualLeftPart μ i) := by
  rw [blockWeights_prod, hμ]
  dsimp
  have : ∑ j : Fin S.right.count, (0 : ℕ) = 0 := Finset.sum_const_zero
  rw [this, pow_zero, mul_one]

private lemma blockPhi_bound_col (S : AdditiveBSpec) (e y : ℝ)
    (_he : 0 ≤ e) (hey : e ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius) :
    (∏ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * blockWeights S y e j / S.profileRadius)⁻¹) - 1 ≤
    blockPhi S y := by
  have hc := cauchy_constant_pos S
  have hρ := S.profileRadius_positive
  have hy_half : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hsub_pos : 0 < 1 - residualCauchyConstant S * y / S.profileRadius := by
    linarith
  have hfactor_le : ∀ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * blockWeights S y e j / S.profileRadius)⁻¹ ≤
      (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ := by
    intro j
    have hw_le : blockWeights S y e j ≤ y := by
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
      · dsimp [blockWeights]
        rw [Fin.append_left]
      · dsimp [blockWeights]
        rw [Fin.append_right]
        exact hey
    have hterm_le : residualCauchyConstant S * blockWeights S y e j / S.profileRadius ≤
        residualCauchyConstant S * y / S.profileRadius := by
      refine div_le_div_of_nonneg_right ?_ hρ.le
      exact mul_le_mul_of_nonneg_left hw_le hc.le
    have hsub_w_pos : 0 < 1 - residualCauchyConstant S * blockWeights S y e j / S.profileRadius := by
      calc 0 < 1 - residualCauchyConstant S * y / S.profileRadius := hsub_pos
        _ ≤ 1 - residualCauchyConstant S * blockWeights S y e j / S.profileRadius := by linarith
    have hsub_le : 1 - residualCauchyConstant S * y / S.profileRadius ≤
        1 - residualCauchyConstant S * blockWeights S y e j / S.profileRadius := by linarith
    exact (inv_le_inv₀ hsub_w_pos hsub_pos).mpr hsub_le
  have hfactor_nonneg : ∀ j : Fin (S.left.count + S.right.count),
      0 ≤ (1 - residualCauchyConstant S * blockWeights S y e j / S.profileRadius)⁻¹ := by
    intro j
    have hw_le : blockWeights S y e j ≤ y := by
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
      · dsimp [blockWeights]; rw [Fin.append_left]
      · dsimp [blockWeights]; rw [Fin.append_right]; exact hey
    have : 0 < 1 - residualCauchyConstant S * blockWeights S y e j / S.profileRadius := by
      have : residualCauchyConstant S * blockWeights S y e j / S.profileRadius ≤ 1 / 2 := by
        calc residualCauchyConstant S * blockWeights S y e j / S.profileRadius
          _ ≤ residualCauchyConstant S * y / S.profileRadius := by
            refine div_le_div_of_nonneg_right ?_ hρ.le
            exact mul_le_mul_of_nonneg_left hw_le hc.le
          _ ≤ 1 / 2 := hy_half
      linarith
    positivity
  have hprod_le : ∏ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * blockWeights S y e j / S.profileRadius)⁻¹ ≤
      ∏ j : Fin (S.left.count + S.right.count),
        (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ :=
    Finset.prod_le_prod₀ (fun j _ => hfactor_nonneg j) (fun j _ => hfactor_le j)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
  dsimp [blockPhi]
  linarith

open Classical in
private lemma eval_realFastPolynomial_block_col_le_Z (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ)
    (n : Fin S.right.count → ℕ) (e y : ℝ)
    (Z : ℝ) (hZ_nonneg : 0 ≤ Z)
    (L : ℕ)
    (ih : ∀ L' < L, ∀ u : Finset (AdditiveFastIndex S),
      (∀ μ ∈ u, residualRightPart μ ≤ n ∧ additiveFastDegree μ ≤ L') →
      ∑ μ ∈ u, (∏ i, blockWeights S y e i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤ Z)
    (β : AdditiveFastIndex S → ℝ)
    (hβ : β = fun ν => if residualRightPart ν ≤ n ∧ additiveFastDegree ν < L then
      (residualRecursiveBound S J cauchy ν).1 else 0) :
    MvPolynomial.eval (blockWeights S y e) (realFastPolynomial L β) ≤ Z := by
  let w := blockWeights S y e
  by_cases hL0 : L = 0
  · subst hL0
    have hβ0 : β = fun _ => 0 := by
      ext ν
      rw [hβ]
      dsimp
      have : ¬(additiveFastDegree ν < 0) := by omega
      simp [this]
    rw [hβ0, realFastPolynomial_zero, map_zero]
    exact hZ_nonneg
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    let L' := L - 1
    have hL' : L' < L := Nat.sub_lt hLpos (by omega)
    rw [eval_realFastPolynomial_eq]
    let s := (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (L + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ L)
    have hterm : ∀ μ ∈ s, β (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val =
        if residualRightPart (fun i => (μ i).val) ≤ n ∧ additiveFastDegree (fun i => (μ i).val) ≤ L' then
          (∏ i, w i ^ (μ i).val) *
            (residualRecursiveBound S J cauchy (fun i => (μ i).val)).1
        else 0 := by
      intro μ _
      rw [hβ]
      dsimp
      have hdeg_iff : additiveFastDegree (fun i => (μ i).val) < L ↔ additiveFastDegree (fun i => (μ i).val) ≤ L' := by
        dsimp [L']
        omega
      have hcond_iff : (residualRightPart (fun i => (μ i).val) ≤ n ∧ additiveFastDegree (fun i => (μ i).val) < L) ↔
          (residualRightPart (fun i => (μ i).val) ≤ n ∧ additiveFastDegree (fun i => (μ i).val) ≤ L') := by
        rw [hdeg_iff]
      by_cases hcond : residualRightPart (fun i => (μ i).val) ≤ n ∧ additiveFastDegree (fun i => (μ i).val) ≤ L'
      · have hcond_old : residualRightPart (fun i => (μ i).val) ≤ n ∧ additiveFastDegree (fun i => (μ i).val) < L :=
          hcond_iff.mpr hcond
        rw [ite_eq_left hcond_old, ite_eq_left hcond, mul_comm]
      · have hcond_old : ¬(residualRightPart (fun i => (μ i).val) ≤ n ∧ additiveFastDegree (fun i => (μ i).val) < L) := by
          intro h
          exact hcond (hcond_iff.mp h)
        rw [ite_eq_right hcond_old, ite_eq_right hcond, zero_mul]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter]
    let s_good := s.filter (fun μ => residualRightPart (fun i => (μ i).val) ≤ n ∧ additiveFastDegree (fun i => (μ i).val) ≤ L')
    let to_idx : (Fin (S.left.count + S.right.count) → Fin (L + 1)) → AdditiveFastIndex S :=
      fun μ => fun i => (μ i).val
    let u := s_good.image to_idx
    have hginj : Set.InjOn to_idx (↑s_good : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) := by
      intro μ₁ _ μ₂ _ heq
      funext i
      exact Fin.ext (congrFun heq i)
    have hsum_eq : (∑ μ ∈ s_good, (∏ i, w i ^ (μ i).val) * (residualRecursiveBound S J cauchy (to_idx μ)).1) =
        ∑ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 := by
      dsimp [u]
      exact (Finset.sum_image (f := fun μ => (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) hginj).symm
    change (∑ μ ∈ s_good, (∏ i, w i ^ (μ i).val) * (residualRecursiveBound S J cauchy (to_idx μ)).1) ≤ Z
    rw [hsum_eq]
    refine ih L' hL' u ?_
    intro μ hμ
    rw [Finset.mem_image] at hμ
    rcases hμ with ⟨μ', hμ', rfl⟩
    rw [Finset.mem_filter] at hμ'
    exact hμ'.2

private def blockColSndSupport (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) : Finset (AdditiveFastIndex S) :=
  let K := ∑ j, S.right.weight j * n j
  let s_left : Finset (Fin S.left.count → ℕ) := Fintype.piFinset (fun _ => Finset.Iic K)
  let s_right : Finset (Fin S.right.count → ℕ) := Fintype.piFinset (fun j => Finset.Iic (n j))
  (s_left ×ˢ s_right).image (fun p => Fin.append p.1 p.2)

open Classical in
private lemma residualRecursiveBound_snd_of_not_mem_blockColSndSupport
    (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (n : Fin S.right.count → ℕ) (μ : AdditiveFastIndex S)
    (hright : residualRightPart μ ≤ n)
    (hnot : μ ∉ blockColSndSupport S n) :
    (residualRecursiveBound S J cauchy μ).2 = 0 := by
  let K := ∑ j, S.right.weight j * n j
  have hright_charge : additiveRightCharge S μ ≤ K := by
    dsimp [additiveRightCharge, K]
    refine Finset.sum_le_sum fun j _ => ?_
    exact Nat.mul_le_mul_left (S.right.weight j) (hright j)
  have hmem_right : residualRightPart μ ∈ Fintype.piFinset (fun j => Finset.Iic (n j)) := by
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Iic]
    exact hright j
  have hnot_left : residualLeftPart μ ∉ Fintype.piFinset (fun _ : Fin S.left.count => Finset.Iic K) := by
    intro hmem_left
    apply hnot
    dsimp [blockColSndSupport, K]
    rw [Finset.mem_image]
    refine ⟨(residualLeftPart μ, residualRightPart μ), ?_, append_residualParts S μ⟩
    rw [Finset.mem_product]
    exact ⟨hmem_left, hmem_right⟩
  rw [Fintype.mem_piFinset] at hnot_left
  push Not at hnot_left
  rcases hnot_left with ⟨i, hi⟩
  rw [Finset.mem_Iic] at hi
  have hi_gt : K < residualLeftPart μ i := by omega
  have hpos : 0 < S.left.weight i := S.left.positive i
  have hle : residualLeftPart μ i ≤ S.left.weight i * residualLeftPart μ i := by
    have h1 : 1 ≤ S.left.weight i := hpos
    calc residualLeftPart μ i = 1 * residualLeftPart μ i := by rw [one_mul]
      _ ≤ S.left.weight i * residualLeftPart μ i := Nat.mul_le_mul_right _ h1
  have hsum_le : S.left.weight i * residualLeftPart μ i ≤ ∑ i', S.left.weight i' * residualLeftPart μ i' :=
    Finset.single_le_sum (f := fun i' => S.left.weight i' * residualLeftPart μ i') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hleft_gt : K < additiveLeftCharge S μ := by
    calc K < residualLeftPart μ i := hi_gt
      _ ≤ S.left.weight i * residualLeftPart μ i := hle
      _ ≤ additiveLeftCharge S μ := hsum_le
  have himbal : additiveImbalance S μ ≠ 0 := by
    dsimp [additiveImbalance]
    intro heq
    omega
  rw [residualRecursiveBound_eq S J cauchy μ]
  dsimp
  have hcond : ¬(additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ) := by
    intro h
    exact himbal h.1
  simp [hcond]

private lemma sum_residualRightPart_pos_of_snd_ne_zero (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (h2 : (residualRecursiveBound S J cauchy μ).2 ≠ 0) :
    1 ≤ ∑ j, residualRightPart μ j := by
  have hne : residualRightPart μ ≠ 0 := by
    intro h0
    exact h2 (residualRecursiveBound_snd_of_right_zero S J cauchy μ h0)
  have : ∃ j, residualRightPart μ j ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hne
    ext j
    exact hzero j
  rcases this with ⟨j, hj⟩
  have hpos : 1 ≤ residualRightPart μ j := Nat.pos_of_ne_zero hj
  have hsum : residualRightPart μ j ≤ ∑ j', residualRightPart μ j' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact hpos.trans hsum

private lemma blockWeights_prod_le_mul_y_col (S : AdditiveBSpec) (e y : ℝ)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hy : 0 ≤ y) (μ : AdditiveFastIndex S)
    (h1 : 1 ≤ ∑ j, residualRightPart μ j) :
    ∏ i : Fin (S.left.count + S.right.count), (blockWeights S y e i) ^ μ i ≤
      e * y ^ (∑ i, residualLeftPart μ i) := by
  rw [blockWeights_prod, mul_comm (y ^ _)]
  have he_pow : e ^ (∑ j, residualRightPart μ j) ≤ e := by
    have h := pow_le_pow_of_le_one he he1 h1
    rwa [pow_one] at h
  exact mul_le_mul_of_nonneg_right he_pow (pow_nonneg hy _)

open Classical in
private lemma eval_realFastPolynomial_block_col_snd_le (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ) (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ)
    (n : Fin S.right.count → ℕ) (e y : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) (hy : 0 ≤ y) (L : ℕ) :
    MvPolynomial.eval (blockWeights S y e) (realFastPolynomial L
      (fun ν => if ν ∈ blockColSndSupport S n then (residualRecursiveBound S J cauchy ν).2 else 0)) ≤
      e * ∑ μ ∈ blockColSndSupport S n, y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).2 := by
  let w := blockWeights S y e
  let βc : AdditiveFastIndex S → ℝ := fun ν =>
    if ν ∈ blockColSndSupport S n then (residualRecursiveBound S J cauchy ν).2 else 0
  rw [eval_realFastPolynomial_eq]
  let s := (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (L + 1))).filter
    (fun μ => (∑ i, (μ i).val) ≤ L)
  let to_idx : (Fin (S.left.count + S.right.count) → Fin (L + 1)) → AdditiveFastIndex S :=
    fun μ => fun i => (μ i).val
  have hginj : Set.InjOn to_idx (↑s : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) := by
    intro μ₁ _ μ₂ _ heq
    funext i
    exact Fin.ext (congrFun heq i)
  have hterm : ∀ μ ∈ s, βc (to_idx μ) * ∏ i, w i ^ (to_idx μ i) =
      if to_idx μ ∈ blockColSndSupport S n ∧ (residualRecursiveBound S J cauchy (to_idx μ)).2 ≠ 0 then
        (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i)
      else 0 := by
    intro μ _
    dsimp [βc]
    by_cases hcond : to_idx μ ∈ blockColSndSupport S n ∧ (residualRecursiveBound S J cauchy (to_idx μ)).2 ≠ 0
    · rw [ite_eq_left hcond, ite_eq_left hcond.1]
    · rw [ite_eq_right hcond]
      by_cases hmem : to_idx μ ∈ blockColSndSupport S n
      · rw [ite_eq_left hmem]
        have : (residualRecursiveBound S J cauchy (to_idx μ)).2 = 0 := by
          by_contra hne
          exact hcond ⟨hmem, hne⟩
        rw [this, zero_mul]
      · rw [ite_eq_right hmem, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  let s_supp := s.filter (fun μ => to_idx μ ∈ blockColSndSupport S n ∧ (residualRecursiveBound S J cauchy (to_idx μ)).2 ≠ 0)
  have hle_term : ∀ μ ∈ s_supp,
      (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i) ≤
        e * (y ^ (∑ i, residualLeftPart (to_idx μ) i) * (residualRecursiveBound S J cauchy (to_idx μ)).2) := by
    intro μ hμ
    rw [Finset.mem_filter] at hμ
    have hpos := sum_residualRightPart_pos_of_snd_ne_zero S J cauchy (to_idx μ) hμ.2.2
    have hw_le := blockWeights_prod_le_mul_y_col S e y he he1 hy (to_idx μ) hpos
    have h2_nonneg := (residualRecursiveBound_nonneg S J cauchy hJ hc (to_idx μ)).2
    calc (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i)
      _ ≤ (residualRecursiveBound S J cauchy (to_idx μ)).2 * (e * y ^ (∑ i, residualLeftPart (to_idx μ) i)) :=
        mul_le_mul_of_nonneg_left hw_le h2_nonneg
      _ = e * (y ^ (∑ i, residualLeftPart (to_idx μ) i) * (residualRecursiveBound S J cauchy (to_idx μ)).2) := by ring
  have hsum1 : (∑ μ ∈ s_supp, (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i)) ≤
      ∑ μ ∈ s_supp, e * (y ^ (∑ i, residualLeftPart (to_idx μ) i) * (residualRecursiveBound S J cauchy (to_idx μ)).2) :=
    Finset.sum_le_sum hle_term
  have hinj_supp : Set.InjOn to_idx (↑s_supp : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) :=
    fun μ₁ h₁ μ₂ h₂ heq => hginj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq
  let g := fun ν => e * (y ^ (∑ i, residualLeftPart ν i) * (residualRecursiveBound S J cauchy ν).2)
  have hsum_eq_img : (∑ μ ∈ s_supp, g (to_idx μ)) = ∑ ν ∈ s_supp.image to_idx, g ν :=
    (Finset.sum_image hinj_supp).symm
  change (∑ μ ∈ s_supp, _) ≤ ∑ μ ∈ s_supp, g (to_idx μ) at hsum1
  rw [hsum_eq_img] at hsum1
  have hsub : s_supp.image to_idx ⊆ blockColSndSupport S n := by
    intro ν hν
    rw [Finset.mem_image] at hν
    rcases hν with ⟨μ, hμ, rfl⟩
    rw [Finset.mem_filter] at hμ
    exact hμ.2.1
  have hnonneg_term : ∀ ν,
      0 ≤ e * (y ^ (∑ i, residualLeftPart ν i) * (residualRecursiveBound S J cauchy ν).2) := fun ν =>
    mul_nonneg he (mul_nonneg (pow_nonneg hy _) (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2)
  have hsum2 : (∑ ν ∈ s_supp.image to_idx, g ν) ≤ ∑ ν ∈ blockColSndSupport S n, g ν :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ν _ _ => hnonneg_term ν)
  have hsum3 : (∑ ν ∈ blockColSndSupport S n, g ν) =
      e * ∑ ν ∈ blockColSndSupport S n, y ^ (∑ i, residualLeftPart ν i) * (residualRecursiveBound S J cauchy ν).2 := by
    dsimp [g]
    rw [← Finset.mul_sum]
  exact hsum1.trans (hsum2.trans_eq hsum3)

private def blockColInitialSet (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) (N : ℕ) : Finset (AdditiveFastIndex S) :=
  let s_left : Finset (Fin S.left.count → ℕ) := Fintype.piFinset (fun _ => Finset.Iic N)
  let s_right : Finset (Fin S.right.count → ℕ) := Fintype.piFinset (fun j => Finset.Iic (n j))
  ((s_left ×ˢ s_right).image (fun p => Fin.append p.1 p.2)).filter
    (fun μ => residualRightPart μ ≠ 0 ∧ ∑ i, residualLeftPart μ i < N)

private lemma mem_blockColInitialSet_of_conditions (S : AdditiveBSpec)
    (n : Fin S.right.count → ℕ) (N : ℕ) (μ : AdditiveFastIndex S)
    (hright : residualRightPart μ ≤ n) (hne : residualRightPart μ ≠ 0)
    (hdeg : ∑ i, residualLeftPart μ i < N) :
    μ ∈ blockColInitialSet S n N := by
  dsimp [blockColInitialSet]
  rw [Finset.mem_filter]
  refine ⟨?_, ⟨hne, hdeg⟩⟩
  rw [Finset.mem_image]
  refine ⟨(residualLeftPart μ, residualRightPart μ), ?_, append_residualParts S μ⟩
  rw [Finset.mem_product]
  refine ⟨?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Iic]
    dsimp
    have hi : residualLeftPart μ i ≤ ∑ i', residualLeftPart μ i' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Iic]
    exact hright j

private lemma sum_residualRightPart_pos_of_mem_blockColInitialSet (S : AdditiveBSpec)
    (n : Fin S.right.count → ℕ) (N : ℕ) (μ : AdditiveFastIndex S)
    (hμ : μ ∈ blockColInitialSet S n N) :
    1 ≤ ∑ j, residualRightPart μ j := by
  dsimp [blockColInitialSet] at hμ
  rw [Finset.mem_filter] at hμ
  have hne := hμ.2.1
  have : ∃ j, residualRightPart μ j ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hne
    ext j
    exact hzero j
  rcases this with ⟨j, hj⟩
  have hpos : 1 ≤ residualRightPart μ j := Nat.pos_of_ne_zero hj
  have hsum : residualRightPart μ j ≤ ∑ j', residualRightPart μ j' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact hpos.trans hsum

open Classical in
private lemma block_col_summable (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀)
    (hJcol : ∀ (n : Fin S.right.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ,
      residualRightPart μ ≤ n → N ≤ ∑ i, residualLeftPart μ i → J μ ≤ ε)
    (hccol : ∀ n : Fin S.right.count → ℕ, ∃ C : ℝ, ∀ μ, residualRightPart μ ≤ n → cauchy μ ≤ C)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤
        S.stateRadius / residualCauchyConstant S)
    (n : Fin S.right.count → ℕ) :
    Summable (fun m : Fin S.left.count → ℕ =>
      y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) := by
  rcases hccol n with ⟨C₁, hC₁⟩
  let C₁' := max 0 C₁
  have hC₁' : ∀ μ, residualRightPart μ ≤ n → cauchy μ ≤ C₁' := fun μ hμ =>
    (hC₁ μ hμ).trans (le_max_right 0 C₁)
  have hC₁'_nonneg : 0 ≤ C₁' := le_max_left 0 C₁
  have hc_pos := cauchy_constant_pos S
  have hr_pos := S.stateRadius_positive
  let Z := S.stateRadius / (2 * residualCauchyConstant S)
  have hZ_pos : 0 < Z := div_pos hr_pos (mul_pos (by linarith) hc_pos)
  have hZ_nonneg : 0 ≤ Z := hZ_pos.le
  have hZc : 2 * residualCauchyConstant S * Z ≤ S.stateRadius := by
    dsimp [Z]
    rw [mul_div_cancel₀ _ (by positivity)]
  let M_snd := ∑ μ ∈ blockColSndSupport S n, y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).2
  have hM_snd_nonneg : 0 ≤ M_snd :=
    Finset.sum_nonneg fun μ _ => mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc μ).2
  let M_comp := 2 * S.field.bound * blockPhi S y
  have hM_comp_nonneg : 0 ≤ M_comp := by
    have hb_nonneg : 0 ≤ 2 * S.field.bound := mul_nonneg (by linarith) S.field.bound_positive.le
    refine mul_nonneg hb_nonneg ?_
    have hdiv : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2 := by
      rw [div_le_iff₀ S.profileRadius_positive]
      linarith
    have hsub : 0 < 1 - residualCauchyConstant S * y / S.profileRadius := by linarith
    have hsub_le : 1 - residualCauchyConstant S * y / S.profileRadius ≤ 1 := by
      have : 0 ≤ residualCauchyConstant S * y / S.profileRadius := div_nonneg (mul_nonneg hc_pos.le hy.le) S.profileRadius_positive.le
      linarith
    have hinv : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ := one_le_inv₀ hsub |>.mpr hsub_le
    have hpow : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) := one_le_pow₀ hinv
    dsimp [blockPhi]
    linarith
  let M_tail := M_comp + C₁' * Z * y * M_snd
  have hM_tail_nonneg : 0 ≤ M_tail := by
    refine add_nonneg hM_comp_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₁'_nonneg hZ_nonneg) hy.le) hM_snd_nonneg)
  let ε := (Z / 8) / (M_tail + 1)
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  have hε_mul : ε * M_tail ≤ Z / 8 := by
    calc ε * M_tail
      _ = (M_tail / (M_tail + 1)) * (Z / 8) := by ring
      _ ≤ 1 * (Z / 8) := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by linarith)) (by linarith)
      _ = Z / 8 := one_mul _
  rcases hJcol n ε hε_pos with ⟨N, hN⟩
  let K₀ := ∑ μ ∈ blockColInitialSet S n N, y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).1
  have hK₀_nonneg : 0 ≤ K₀ :=
    Finset.sum_nonneg fun μ _ => mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1
  let e := min y (min 1 ((Z / 8) / (K₀ + 1)))
  have he_pos : 0 < e := lt_min hy (lt_min (by linarith) (div_pos (by linarith) (by linarith)))
  have he_le_y : e ≤ y := min_le_left y _
  have he_le_one : e ≤ 1 := (min_le_right y _).trans (min_le_left 1 _)
  have he_le_div : e ≤ (Z / 8) / (K₀ + 1) := (min_le_right y _).trans (min_le_right 1 _)
  have he_mul : e * K₀ ≤ Z / 8 := by
    calc e * K₀
      _ ≤ ((Z / 8) / (K₀ + 1)) * K₀ := mul_le_mul_of_nonneg_right he_le_div hK₀_nonneg
      _ = (K₀ / (K₀ + 1)) * (Z / 8) := by ring
      _ ≤ 1 * (Z / 8) := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by linarith)) (by linarith)
      _ = Z / 8 := one_mul _
  let w := blockWeights S y e
  have hw_nonneg : ∀ j, 0 ≤ w j := blockWeights_nonneg S y e hy.le he_pos.le
  have hwc : ∀ j, 2 * residualCauchyConstant S * w j ≤ S.profileRadius :=
    blockWeights_cauchy_le_col S e y he_le_y hyc
  have hdeg : ∀ L : ℕ, ∀ u : Finset (AdditiveFastIndex S),
      (∀ μ ∈ u, residualRightPart μ ≤ n ∧ additiveFastDegree μ ≤ L) →
      ∑ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤ Z := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro u hu
      let β : AdditiveFastIndex S → ℝ := fun ν =>
        if residualRightPart ν ≤ n ∧ additiveFastDegree ν < L then
          (residualRecursiveBound S J cauchy ν).1 else 0
      have hβ_nonneg : ∀ ν, 0 ≤ β ν := by
        intro ν
        dsimp [β]
        split_ifs
        · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
        · rfl
      have hZ_poly : MvPolynomial.eval w (realFastPolynomial L β) ≤ Z :=
        eval_realFastPolynomial_block_col_le_Z S J cauchy n e y Z hZ_nonneg L ih β rfl
      let CompPoly := (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
            else realFastPolynomial L β)) (realFastPolynomial L (residualFieldMajorant S))
      have heval_comp : MvPolynomial.eval w CompPoly ≤ M_comp := by
        have hcomp_le := eval_residualComposition_le S L β hβ_nonneg w hw_nonneg hwc Z hZ_poly hZc
        have hphi_le := blockPhi_bound_col S e y he_pos.le he_le_y hyc
        have hb_nonneg : 0 ≤ 2 * S.field.bound := mul_nonneg (by linarith) S.field.bound_positive.le
        calc MvPolynomial.eval w CompPoly
          _ ≤ 2 * S.field.bound * ((∏ j, (1 - residualCauchyConstant S * w j / S.profileRadius)⁻¹) - 1) := hcomp_le
          _ ≤ 2 * S.field.bound * blockPhi S y := mul_le_mul_of_nonneg_left hphi_le hb_nonneg
          _ = M_comp := rfl
      let βc' : AdditiveFastIndex S → ℝ := fun ν =>
        if ν ∈ blockColSndSupport S n then (residualRecursiveBound S J cauchy ν).2 else 0
      have hβc'_nonneg : ∀ ν, 0 ≤ βc' ν := by
        intro ν
        dsimp [βc']
        split_ifs
        · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
        · rfl
      let P_drift := realFastPolynomial L β * realFastPolynomial L βc'
      have heval_drift : MvPolynomial.eval w P_drift ≤ Z * (e * M_snd) := by
        dsimp [P_drift]
        rw [map_mul]
        have hsnd_le := eval_realFastPolynomial_block_col_snd_le S J cauchy hJ hc n e y he_pos.le he_le_one hy.le L
        have heval_βc'_nonneg : 0 ≤ MvPolynomial.eval w (realFastPolynomial L βc') := by
          rw [eval_realFastPolynomial_eq]
          refine Finset.sum_nonneg fun ν _ => mul_nonneg (hβc'_nonneg _) ?_
          exact Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
        exact mul_le_mul hZ_poly hsnd_le heval_βc'_nonneg hZ_nonneg
      let f_idx : AdditiveFastIndex S → (Fin (S.left.count + S.right.count) →₀ ℕ) :=
        fun μ => Finsupp.equivFunOnFinite.symm μ
      have hinj_f : Set.InjOn f_idx (↑u : Set (AdditiveFastIndex S)) :=
        fun _ _ _ _ heq => Finsupp.equivFunOnFinite.symm.injective heq
      have hcomp_sum : ∑ μ ∈ u, CompPoly.coeff (f_idx μ) * ∏ i, w i ^ μ i ≤ M_comp := by
        have hle := (sum_coeff_mul_le_eval CompPoly (fun a => compPoly_coeff_nonneg S L β hβ_nonneg a) w hw_nonneg (u.image f_idx)).trans heval_comp
        have hsum_eq : (∑ a ∈ u.image f_idx, CompPoly.coeff a * ∏ i, w i ^ a i) =
            ∑ μ ∈ u, CompPoly.coeff (f_idx μ) * ∏ i, w i ^ μ i := by
          rw [Finset.sum_image hinj_f]
          rfl
        rwa [hsum_eq] at hle
      have hdrift_coeff_nonneg : ∀ a, 0 ≤ P_drift.coeff a := fun a =>
        coeff_mul_nonneg (realFastPolynomial L β) (realFastPolynomial L βc')
          (fun a => realFastPolynomial_coeff_nonneg L β hβ_nonneg a)
          (fun a => realFastPolynomial_coeff_nonneg L βc' hβc'_nonneg a) a
      have hdrift_sum : ∑ μ ∈ u, P_drift.coeff (f_idx μ) * ∏ i, w i ^ μ i ≤ Z * (e * M_snd) := by
        have hle := (sum_coeff_mul_le_eval P_drift hdrift_coeff_nonneg w hw_nonneg (u.image f_idx)).trans heval_drift
        have hsum_eq : (∑ a ∈ u.image f_idx, P_drift.coeff a * ∏ i, w i ^ a i) =
            ∑ μ ∈ u, P_drift.coeff (f_idx μ) * ∏ i, w i ^ μ i := by
          rw [Finset.sum_image hinj_f]
          rfl
        rwa [hsum_eq] at hle
      have hterm_le : ∀ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤
          J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by
        intro μ hμ
        let β_prev : AdditiveFastIndex S → ℝ := fun ν =>
          if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
        let βc_prev : AdditiveFastIndex S → ℝ := fun ν =>
          if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
        have hβ_prev_nonneg : ∀ ν, 0 ≤ β_prev ν := fun ν => by
          dsimp [β_prev]
          by_cases hlt : ν < μ
          · rw [ite_eq_left hlt]
            exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
          · rw [ite_eq_right hlt]
        have hβc_prev_nonneg : ∀ ν, 0 ≤ βc_prev ν := fun ν => by
          dsimp [βc_prev]
          by_cases hlt : ν < μ
          · rw [ite_eq_left hlt]
            exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
          · rw [ite_eq_right hlt]
        have hβ_mono : ∀ ν, β_prev ν ≤ β ν := by
          intro ν
          dsimp [β_prev, β]
          by_cases hlt : ν < μ
          · rw [ite_eq_left hlt]
            have hright_ν : residualRightPart ν ≤ n := by
              have h1 : ν ≤ μ := hlt.le
              have h2 : residualRightPart ν ≤ residualRightPart μ := fun j => h1 (Fin.natAdd S.left.count j)
              exact fun j => (h2 j).trans ((hu μ hμ).1 j)
            have hdeg_ν : additiveFastDegree ν < L :=
              (additiveFastDegree_lt_of_lt hlt).trans_le (hu μ hμ).2
            have hcond : residualRightPart ν ≤ n ∧ additiveFastDegree ν < L := ⟨hright_ν, hdeg_ν⟩
            rw [ite_eq_left hcond]
          · rw [ite_eq_right hlt]
            by_cases hcond : residualRightPart ν ≤ n ∧ additiveFastDegree ν < L
            · rw [ite_eq_left hcond]
              exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
            · rw [ite_eq_right hcond]
        have hβc_mono : ∀ ν, βc_prev ν ≤ βc' ν := by
          intro ν
          dsimp [βc_prev, βc']
          by_cases hlt : ν < μ
          · rw [ite_eq_left hlt]
            by_cases hmem : ν ∈ blockColSndSupport S n
            · rw [ite_eq_left hmem]
            · rw [ite_eq_right hmem]
              have hright_ν : residualRightPart ν ≤ n := by
                have h1 : ν ≤ μ := hlt.le
                have h2 : residualRightPart ν ≤ residualRightPart μ := fun j => h1 (Fin.natAdd S.left.count j)
                exact fun j => (h2 j).trans ((hu μ hμ).1 j)
              rw [residualRecursiveBound_snd_of_not_mem_blockColSndSupport S J cauchy n ν hright_ν hmem]
          · rw [ite_eq_right hlt]
            by_cases hmem : ν ∈ blockColSndSupport S n
            · rw [ite_eq_left hmem]
              exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
            · rw [ite_eq_right hmem]
        have hmono := residual_majorants_mono S β_prev β βc_prev βc'
          hβ_prev_nonneg hβ_mono hβc_prev_nonneg hβc_mono μ L (hu μ hμ).2
        rw [residualRecursiveBound_eq S J cauchy μ]
        dsimp only
        change (∏ i, w i ^ μ i) * (if additiveImbalance S μ ≠ 0 then
            J μ * (residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ)
          else 0) ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)))
        have hw_prod_nonneg : 0 ≤ ∏ i, w i ^ μ i :=
          Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
        by_cases himbal : additiveImbalance S μ ≠ 0
        · rw [ite_eq_left himbal]
          have hcauchy_le := hC₁' μ (hu μ hμ).1
          have hdrift_nonneg : 0 ≤ residualDriftMajorant S β_prev βc_prev μ := by
            dsimp [residualDriftMajorant]
            exact coeff_mul_nonneg _ _
              (fun a => realFastPolynomial_coeff_nonneg _ β_prev hβ_prev_nonneg a)
              (fun a => realFastPolynomial_coeff_nonneg _ βc_prev hβc_prev_nonneg a) _
          have hinside : residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ ≤
              CompPoly.coeff (f_idx μ) + C₁' * P_drift.coeff (f_idx μ) := by
            refine add_le_add hmono.1 ?_
            exact mul_le_mul hcauchy_le hmono.2 hdrift_nonneg hC₁'_nonneg
          calc (∏ i, w i ^ μ i) * (J μ * (residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ))
            _ = J μ * ((residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ) * ∏ i, w i ^ μ i) := by ring
            _ ≤ J μ * ((CompPoly.coeff (f_idx μ) + C₁' * P_drift.coeff (f_idx μ)) * ∏ i, w i ^ μ i) := by
              refine mul_le_mul_of_nonneg_left ?_ (hJ μ)
              exact mul_le_mul_of_nonneg_right hinside hw_prod_nonneg
            _ = J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                  C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by ring
        · rw [ite_eq_right himbal]
          have h_rhs_nonneg : 0 ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by
            refine mul_nonneg (hJ μ) (add_nonneg ?_ ?_)
            · exact mul_nonneg (compPoly_coeff_nonneg S L β hβ_nonneg _) hw_prod_nonneg
            · exact mul_nonneg hC₁'_nonneg (mul_nonneg (hdrift_coeff_nonneg _) hw_prod_nonneg)
          calc (∏ i, w i ^ μ i) * 0 = 0 := mul_zero _
            _ ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                  C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := h_rhs_nonneg
      have hsplit1 : ∑ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 =
          (∑ μ ∈ u.filter (fun μ => residualRightPart μ = 0), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) +
          (∑ μ ∈ u.filter (fun μ => ¬(residualRightPart μ = 0)), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) :=
        (Finset.sum_filter_add_sum_filter_not u (fun μ => residualRightPart μ = 0) _).symm
      have hsplit2 : (∑ μ ∈ u.filter (fun μ => ¬(residualRightPart μ = 0)), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) =
          (∑ μ ∈ (u.filter (fun μ => ¬(residualRightPart μ = 0))).filter (fun μ => ∑ i, residualLeftPart μ i < N), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) +
          (∑ μ ∈ (u.filter (fun μ => ¬(residualRightPart μ = 0))).filter (fun μ => ¬(∑ i, residualLeftPart μ i < N)), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) :=
        (Finset.sum_filter_add_sum_filter_not (u.filter (fun μ => ¬(residualRightPart μ = 0))) (fun μ => ∑ i, residualLeftPart μ i < N) _).symm
      let u_pure := u.filter (fun μ => residualRightPart μ = 0)
      have hsum_pure : (∑ μ ∈ u_pure, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤ Z / 2 := by
        have hterm_pure : ∀ μ ∈ u_pure, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 =
            y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy (Fin.append (residualLeftPart μ) 0)).1 := by
          intro μ hμ
          rw [Finset.mem_filter] at hμ
          rw [blockWeights_prod_of_right_zero S e y μ hμ.2]
          have hμ_eq : μ = Fin.append (residualLeftPart μ) 0 := by
            have h := append_residualParts S μ
            rw [hμ.2] at h
            exact h.symm
          exact congrArg (fun x => y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy x).1) hμ_eq
        rw [Finset.sum_congr rfl hterm_pure]
        have hinj_pure : Set.InjOn residualLeftPart (↑u_pure : Set (AdditiveFastIndex S)) := by
          intro μ₁ h₁ μ₂ h₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          have h1 := append_residualParts S μ₁
          have h2 := append_residualParts S μ₂
          rw [h₁.2] at h1
          rw [h₂.2] at h2
          rw [← h1, ← h2, heq]
        have hsum_eq_pure := (Finset.sum_image (f := fun m => y ^ (∑ i, m i) *
            (residualRecursiveBound S J cauchy (Fin.append m 0)).1) hinj_pure).symm
        rw [hsum_eq_pure]
        have hle := pure_col_sum_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall (u_pure.image residualLeftPart)
        have : 2 * C₀ * S.field.bound *
            ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤ Z / 2 := by
          dsimp [Z]
          rw [div_div]
          have hsmall' : 4 * (2 * C₀ * S.field.bound *
              ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)) ≤
              S.stateRadius / residualCauchyConstant S := by
            calc 4 * (2 * C₀ * S.field.bound *
                ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1))
              _ = 8 * C₀ * S.field.bound *
                  ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by ring
              _ ≤ S.stateRadius / residualCauchyConstant S := hsmall
          calc 2 * C₀ * S.field.bound *
              ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)
            _ ≤ (S.stateRadius / residualCauchyConstant S) / 4 := by linarith
            _ = S.stateRadius / (residualCauchyConstant S * 4) := by ring
            _ = S.stateRadius / (2 * residualCauchyConstant S * 2) := by ring
        exact hle.trans this
      let u₀ := (u.filter (fun μ => ¬(residualRightPart μ = 0))).filter (fun μ => ∑ i, residualLeftPart μ i < N)
      have hsum_0 : (∑ μ ∈ u₀, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤ Z / 8 := by
        have hu₀_sub : u₀ ⊆ blockColInitialSet S n N := by
          intro μ hμ
          rw [Finset.mem_filter, Finset.mem_filter] at hμ
          have hright := (hu μ hμ.1.1).1
          exact mem_blockColInitialSet_of_conditions S n N μ hright hμ.1.2 hμ.2
        have hterm_u₀ : ∀ μ ∈ u₀, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤
            e * (y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).1) := by
          intro μ hμ
          have hmem := hu₀_sub hμ
          have hpos := sum_residualRightPart_pos_of_mem_blockColInitialSet S n N μ hmem
          have hw_le := blockWeights_prod_le_mul_y_col S e y he_pos.le he_le_one hy.le μ hpos
          have h1_nonneg := (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1
          calc (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1
            _ ≤ (e * y ^ (∑ i, residualLeftPart μ i)) * (residualRecursiveBound S J cauchy μ).1 :=
              mul_le_mul_of_nonneg_right hw_le h1_nonneg
            _ = e * (y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).1) := by ring
        have hsum_le_u₀ : (∑ μ ∈ u₀, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤
            ∑ μ ∈ u₀, e * (y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).1) :=
          Finset.sum_le_sum hterm_u₀
        have hnonneg_term_u₀ : ∀ μ, 0 ≤ e * (y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).1) := fun μ =>
          mul_nonneg he_pos.le (mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1)
        have hsum_sub : (∑ μ ∈ u₀, e * (y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).1)) ≤
            ∑ μ ∈ blockColInitialSet S n N, e * (y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hu₀_sub (fun μ _ _ => hnonneg_term_u₀ μ)
        have hsum_mul : (∑ μ ∈ blockColInitialSet S n N, e * (y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).1)) =
            e * K₀ := by
          dsimp [K₀]
          rw [← Finset.mul_sum]
        exact hsum_le_u₀.trans (hsum_sub.trans (hsum_mul.trans_le he_mul))
      let u_tail := (u.filter (fun μ => ¬(residualRightPart μ = 0))).filter (fun μ => ¬(∑ i, residualLeftPart μ i < N))
      have hsum_tail : (∑ μ ∈ u_tail, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤ Z / 8 := by
        have hterm_tail : ∀ μ ∈ u_tail, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤
            ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by
          intro μ hμ
          have hμ_u : μ ∈ u := (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).1
          have hle_term := hterm_le μ hμ_u
          have hJ_le : J μ ≤ ε := by
            have hright := (hu μ hμ_u).1
            have hleft_ge : N ≤ ∑ i, residualLeftPart μ i := by
              have := (Finset.mem_filter.mp hμ).2
              omega
            exact hN μ hright hleft_ge
          have hw_prod_nonneg : 0 ≤ ∏ i, w i ^ μ i :=
            Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
          have hinside_nonneg : 0 ≤ CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) := by
            refine add_nonneg ?_ ?_
            · exact mul_nonneg (compPoly_coeff_nonneg S L β hβ_nonneg _) hw_prod_nonneg
            · exact mul_nonneg hC₁'_nonneg (mul_nonneg (hdrift_coeff_nonneg _) hw_prod_nonneg)
          calc (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1
            _ ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := hle_term
            _ ≤ ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) :=
              mul_le_mul_of_nonneg_right hJ_le hinside_nonneg
        have hsum_le_tail : (∑ μ ∈ u_tail, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤
            ∑ μ ∈ u_tail, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) :=
          Finset.sum_le_sum hterm_tail
        have hsub_tail : u_tail ⊆ u := fun μ hμ => (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).1
        have hnonneg_tail : ∀ μ, 0 ≤ ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := fun μ => by
          have hw_prod_nonneg : 0 ≤ ∏ i, w i ^ μ i :=
            Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
          refine mul_nonneg hε_pos.le (add_nonneg ?_ ?_)
          · exact mul_nonneg (compPoly_coeff_nonneg S L β hβ_nonneg _) hw_prod_nonneg
          · exact mul_nonneg hC₁'_nonneg (mul_nonneg (hdrift_coeff_nonneg _) hw_prod_nonneg)
        have hsum_sub_tail : (∑ μ ∈ u_tail, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)))) ≤
            ∑ μ ∈ u, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_tail (fun μ _ _ => hnonneg_tail μ)
        have hsum_distrib : (∑ μ ∈ u, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)))) =
            ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) +
            (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) := by
          rw [← Finset.mul_sum]
          rw [Finset.sum_add_distrib]
          rw [← Finset.mul_sum]
          ring
        have hle_tail_const : ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) +
            (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) ≤
            ε * M_tail := by
          have h1 : ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) ≤ ε * M_comp :=
            mul_le_mul_of_nonneg_left hcomp_sum hε_pos.le
          have h2 : (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) ≤
              (ε * C₁') * (Z * (e * M_snd)) :=
            mul_le_mul_of_nonneg_left hdrift_sum (mul_nonneg hε_pos.le hC₁'_nonneg)
          have h3 : (ε * C₁') * (Z * (e * M_snd)) ≤ ε * (C₁' * Z * y * M_snd) := by
            have h_mid : (ε * C₁') * (Z * (e * M_snd)) = (ε * C₁' * Z * M_snd) * e := by ring
            have h_goal : ε * (C₁' * Z * y * M_snd) = (ε * C₁' * Z * M_snd) * y := by ring
            rw [h_mid, h_goal]
            have h_coeff : 0 ≤ ε * C₁' * Z * M_snd :=
              mul_nonneg (mul_nonneg (mul_nonneg hε_pos.le hC₁'_nonneg) hZ_nonneg) hM_snd_nonneg
            exact mul_le_mul_of_nonneg_left he_le_y h_coeff
          calc ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) +
              (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))
            _ ≤ ε * M_comp + (ε * C₁') * (Z * (e * M_snd)) := add_le_add h1 h2
            _ ≤ ε * M_comp + ε * (C₁' * Z * y * M_snd) := add_le_add le_rfl h3
            _ = ε * M_tail := by dsimp [M_tail]; ring
        exact hsum_le_tail.trans (hsum_sub_tail.trans (hsum_distrib.trans_le (hle_tail_const.trans hε_mul)))
      rw [hsplit1, hsplit2]
      change (∑ μ ∈ u_pure, _) + ((∑ μ ∈ u₀, _) + (∑ μ ∈ u_tail, _)) ≤ Z
      linarith [hsum_pure, hsum_0, hsum_tail]
  have hnonneg_term : ∀ m : Fin S.left.count → ℕ,
      0 ≤ y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 := fun m =>
    mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc _).1
  have hbound : ∀ u : Finset (Fin S.left.count → ℕ),
      ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 ≤
        Z / e ^ (∑ j, n j) := by
    intro u
    let u_idx := u.image (fun m => Fin.append m n)
    let L := (∑ m ∈ u, ∑ i, m i) + ∑ j, n j
    have hu_deg : ∀ μ ∈ u_idx, residualRightPart μ ≤ n ∧ additiveFastDegree μ ≤ L := by
      intro μ hμ
      rw [Finset.mem_image] at hμ
      rcases hμ with ⟨m, hm, rfl⟩
      refine ⟨fun j => ?_, ?_⟩
      · dsimp [residualRightPart]
        rw [Fin.append_right]
      · dsimp [additiveFastDegree, L]
        rw [Fin.sum_univ_add]
        have h1 : ∑ i : Fin S.left.count, Fin.append m n (Fin.castAdd S.right.count i) = ∑ i, m i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.append_left]
        have h2 : ∑ j : Fin S.right.count, Fin.append m n (Fin.natAdd S.left.count j) = ∑ j, n j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fin.append_right]
        rw [h1, h2]
        have : ∑ i, m i ≤ ∑ m' ∈ u, ∑ i, m' i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
        omega
    have hsum_le := hdeg L u_idx hu_deg
    have hinj_app : Set.InjOn (fun m => Fin.append m n) (↑u : Set (Fin S.left.count → ℕ)) := by
      intro m₁ _ m₂ _ heq
      dsimp at heq
      ext i
      have := congrFun heq (Fin.castAdd S.right.count i)
      rw [Fin.append_left, Fin.append_left] at this
      exact this
    have hterm_app : (∑ μ ∈ u_idx, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) =
        ∑ m ∈ u, (∏ i, w i ^ (Fin.append m n i)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 :=
      Finset.sum_image hinj_app
    rw [hterm_app] at hsum_le
    have hprod_app : ∀ m ∈ u, ∏ i, w i ^ (Fin.append m n i) = e ^ (∑ j, n j) * y ^ (∑ i, m i) := by
      intro m _
      rw [blockWeights_prod_append S y e m n, mul_comm]
    have hcongr_prod : (∑ m ∈ u, (∏ i, w i ^ (Fin.append m n i)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) =
        ∑ m ∈ u, (e ^ (∑ j, n j) * y ^ (∑ i, m i)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 :=
      Finset.sum_congr rfl (fun m hm => by rw [hprod_app m hm])
    rw [hcongr_prod] at hsum_le
    have hfactor : (∑ m ∈ u, (e ^ (∑ j, n j) * y ^ (∑ i, m i)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) =
        e ^ (∑ j, n j) * ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
    rw [hfactor] at hsum_le
    have he_pow_pos : 0 < e ^ (∑ j, n j) := pow_pos he_pos _
    rw [mul_comm] at hsum_le
    exact (le_div_iff₀ he_pow_pos).mpr hsum_le
  exact summable_of_sum_le hnonneg_term hbound

private theorem residual_column_sums (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀)
    (hJcol : ∀ (n : Fin S.right.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ,
      residualRightPart μ ≤ n → N ≤ ∑ i, residualLeftPart μ i → J μ ≤ ε)
    (hccol : ∀ n : Fin S.right.count → ℕ, ∃ C : ℝ, ∀ μ, residualRightPart μ ≤ n → cauchy μ ≤ C)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    (∀ n : Fin S.right.count → ℕ,
      Summable (fun m : Fin S.left.count → ℕ =>
        y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) ∧
      Summable (fun m : Fin S.left.count → ℕ =>
        y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).2)) ∧
    (∑' m : Fin S.left.count → ℕ,
        y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1) ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by
  refine ⟨fun n => ⟨?_, summable_snd_col S J cauchy y n⟩, ?_⟩
  · by_cases hn : n = 0
    · subst hn
      exact (pure_col_summable_and_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall).1
    · exact block_col_summable S J cauchy hJ hc C₀ hC₀ hJpure hJcol hccol y hy hyc hsmall n
  · exact (pure_col_summable_and_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall).2

/-! ### Comparison of `formalMajorantCoeffs` with `residualRecursiveBound` -/

open Classical in
private def J_formal (S : AdditiveBSpec) (μ : AdditiveFastIndex S) : ℝ :=
  if additiveImbalance S μ = 0 then 0 else 4 / |(additiveImbalance S μ : ℝ)|

private def cauchy_formal (S : AdditiveBSpec) (K : ℕ) (_ : AdditiveFastIndex S) : ℝ :=
  stateCauchyFactor S K

private lemma J_formal_nonneg (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    0 ≤ J_formal S μ := by
  dsimp [J_formal]
  split_ifs <;> positivity

private lemma cauchy_formal_nonneg (S : AdditiveBSpec) (K : ℕ) (μ : AdditiveFastIndex S) :
    0 ≤ cauchy_formal S K μ :=
  (stateCauchyFactor_pos S K).le

private lemma J_formal_le_four (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    J_formal S μ ≤ 4 := by
  dsimp [J_formal]
  split_ifs with himb
  · norm_num
  · have h1 : (1 : ℝ) ≤ |(additiveImbalance S μ : ℝ)| := by
      exact_mod_cast Int.one_le_abs himb
    exact div_le_self (by norm_num) h1

private theorem β_formal_le_residualRecursiveBound (S : AdditiveBSpec) (K J : ℕ)
    (μ : AdditiveFastIndex S) :
    β_formal S K J true μ ≤
      (residualRecursiveBound S (J_formal S) (cauchy_formal S K) μ).1 ∧
    β_formal S K J false μ ≤
      (residualRecursiveBound S (J_formal S) (cauchy_formal S K) μ).2 := by
  classical
  induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
  | h μ ih =>
    let β_prev : AdditiveFastIndex S → ℝ :=
      fun ν => if ν < μ then β_formal S K J true ν else 0
    let βc_prev : AdditiveFastIndex S → ℝ :=
      fun ν => if ν < μ then β_formal S K J false ν else 0
    let β_rec : AdditiveFastIndex S → ℝ :=
      fun ν => if ν < μ then (residualRecursiveBound S (J_formal S) (cauchy_formal S K) ν).1 else 0
    let βc_rec : AdditiveFastIndex S → ℝ :=
      fun ν => if ν < μ then (residualRecursiveBound S (J_formal S) (cauchy_formal S K) ν).2 else 0
    have hβ_prev0 : ∀ ν, 0 ≤ β_prev ν := by
      intro ν; dsimp [β_prev]; split_ifs
      · exact β_formal_nonneg S K J true ν
      · exact le_rfl
    have hβc_prev0 : ∀ ν, 0 ≤ βc_prev ν := by
      intro ν; dsimp [βc_prev]; split_ifs
      · exact β_formal_nonneg S K J false ν
      · exact le_rfl
    have hβ_mono : ∀ ν, β_prev ν ≤ β_rec ν := by
      intro ν; dsimp [β_prev, β_rec]; split_ifs with hlt
      · exact (ih ν hlt).1
      · exact le_rfl
    have hβc_mono : ∀ ν, βc_prev ν ≤ βc_rec ν := by
      intro ν; dsimp [βc_prev, βc_rec]; split_ifs with hlt
      · exact (ih ν hlt).2
      · exact le_rfl
    have hmono := residual_majorants_mono S β_prev β_rec βc_prev βc_rec
      hβ_prev0 hβ_mono hβc_prev0 hβc_mono μ (additiveFastDegree μ) le_rfl
    have hcomp_mono : ringCompositionCoefficient (residualFieldMajorant S) β_prev μ ≤
        residualCompositionMajorant S β_rec μ := hmono.1
    have hdrift_mono : ringConvolutionCoefficient β_prev βc_prev μ ≤
        residualDriftMajorant S β_rec βc_rec μ := hmono.2
    rw [residualRecursiveBound_eq S (J_formal S) (cauchy_formal S K) μ]
    dsimp only
    constructor
    · have htrue := β_formal_true_le S K J μ
      by_cases himb : additiveImbalance S μ = 0
      · simp [himb] at htrue ⊢
        exact htrue
      · simp only [himb, ne_eq, not_false_eq_true, ↓reduceIte] at htrue ⊢
        have hJ_eq : J_formal S μ = 4 / |(additiveImbalance S μ : ℝ)| := by
          simp [J_formal, himb]
        rw [hJ_eq]
        have hsc0 : 0 ≤ stateCauchyFactor S K := (stateCauchyFactor_pos S K).le
        have hJ0 : 0 ≤ 4 / |(additiveImbalance S μ : ℝ)| := by positivity
        exact htrue.trans (mul_le_mul_of_nonneg_left
          (add_le_add hcomp_mono (mul_le_mul_of_nonneg_left hdrift_mono hsc0)) hJ0)
    · have hfalse := β_formal_false_le S K J μ
      by_cases hcond : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
      · simp only [hcond, and_self, ↓reduceIte] at hfalse ⊢
        exact hfalse.trans hcomp_mono
      · simp [hcond] at hfalse ⊢
        exact hfalse

private lemma formalMajorantCoeffs_le_residualRecursiveBound (S : AdditiveBSpec)
    (K j : ℕ) (kind : Bool) (μ : AdditiveFastIndex S) :
    formalMajorantCoeffs S K kind μ j ≤
      (θ_formal S K)⁻¹ ^ j *
        (if kind then (residualRecursiveBound S (J_formal S) (cauchy_formal S K) μ).1
         else (residualRecursiveBound S (J_formal S) (cauchy_formal S K) μ).2) := by
  have hsingle : formalMajorantCoeffs S K kind μ j * (θ_formal S K) ^ j ≤
      β_formal S K j kind μ := by
    dsimp [β_formal]
    exact Finset.single_le_sum
      (fun i _ => mul_nonneg (formalMajorantCoeffs_nonneg S K i kind μ)
        (pow_nonneg (θ_formal_pos S K).le i))
      (Finset.mem_range.mpr (Nat.lt_succ_self j))
  have hθ_pos : 0 < (θ_formal S K) ^ j := pow_pos (θ_formal_pos S K) j
  have hle1 : formalMajorantCoeffs S K kind μ j ≤
      (θ_formal S K)⁻¹ ^ j * β_formal S K j kind μ := by
    rw [inv_pow]
    calc formalMajorantCoeffs S K kind μ j
        = ((θ_formal S K) ^ j)⁻¹ * (formalMajorantCoeffs S K kind μ j * (θ_formal S K) ^ j) := by
          rw [mul_comm (formalMajorantCoeffs S K kind μ j), inv_mul_cancel_left₀ hθ_pos.ne']
      _ ≤ ((θ_formal S K) ^ j)⁻¹ * β_formal S K j kind μ :=
          mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr hθ_pos.le)
  have hrec := β_formal_le_residualRecursiveBound S K j μ
  have hθ_inv0 : 0 ≤ (θ_formal S K)⁻¹ ^ j :=
    pow_nonneg (inv_nonneg.mpr (θ_formal_pos S K).le) j
  cases kind
  · exact hle1.trans (mul_le_mul_of_nonneg_left hrec.2 hθ_inv0)
  · exact hle1.trans (mul_le_mul_of_nonneg_left hrec.1 hθ_inv0)

private lemma J_formal_row_tail (S : AdditiveBSpec) (m : Fin S.left.count → ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ μ : AdditiveFastIndex S,
      residualLeftPart μ ≤ m → N ≤ ∑ j, residualRightPart μ j → J_formal S μ ≤ ε := by
  let A : ℕ := ∑ i, S.left.weight i * m i
  let M : ℕ := Nat.ceil (4 / ε) + 1
  refine ⟨A + M, fun μ hleft hright => ?_⟩
  have hleft_charge : additiveLeftCharge S μ ≤ A := by
    dsimp [additiveLeftCharge, A]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.mul_le_mul_left (S.left.weight i) (hleft i)
  have hright_charge : A + M ≤ additiveRightCharge S μ :=
    hright.trans (rightDeg_le_charge S μ)
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  have himb_ge : (M : ℤ) ≤ additiveImbalance S μ := by
    dsimp [additiveImbalance]
    omega
  have himb_ne : additiveImbalance S μ ≠ 0 := by omega
  have habs_ge : (M : ℝ) ≤ |(additiveImbalance S μ : ℝ)| := by
    have h1 : (M : ℝ) ≤ (additiveImbalance S μ : ℝ) := by exact_mod_cast himb_ge
    exact h1.trans (le_abs_self _)
  have hM_gt : 4 / ε < (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.le_ceil (4 / ε)]
  have h4_le : 4 / |(additiveImbalance S μ : ℝ)| ≤ ε := by
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have habs_pos : 0 < |(additiveImbalance S μ : ℝ)| := lt_of_lt_of_le hM_pos_r habs_ge
    rw [div_le_iff₀ habs_pos]
    have h2 : 4 ≤ ε * (M : ℝ) := by
      have := (div_lt_iff₀ hε).mp hM_gt
      linarith
    nlinarith
  dsimp [J_formal]
  rw [ite_eq_right himb_ne]
  exact h4_le

private lemma J_formal_col_tail (S : AdditiveBSpec) (n : Fin S.right.count → ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ μ : AdditiveFastIndex S,
      residualRightPart μ ≤ n → N ≤ ∑ i, residualLeftPart μ i → J_formal S μ ≤ ε := by
  let B : ℕ := ∑ j, S.right.weight j * n j
  let M : ℕ := Nat.ceil (4 / ε) + 1
  refine ⟨B + M, fun μ hright hleft => ?_⟩
  have hright_charge : additiveRightCharge S μ ≤ B := by
    dsimp [additiveRightCharge, B]
    refine Finset.sum_le_sum fun j _ => ?_
    exact Nat.mul_le_mul_left (S.right.weight j) (hright j)
  have hleft_charge : B + M ≤ additiveLeftCharge S μ :=
    hleft.trans (leftDeg_le_charge S μ)
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  have himb_le : additiveImbalance S μ ≤ -(M : ℤ) := by
    dsimp [additiveImbalance]
    omega
  have himb_ne : additiveImbalance S μ ≠ 0 := by omega
  have habs_ge : (M : ℝ) ≤ |(additiveImbalance S μ : ℝ)| := by
    have h1 : (M : ℝ) ≤ -(additiveImbalance S μ : ℝ) := by
      have : (additiveImbalance S μ : ℝ) ≤ -(M : ℝ) := by exact_mod_cast himb_le
      linarith
    exact h1.trans (neg_le_abs _)
  have hM_gt : 4 / ε < (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.le_ceil (4 / ε)]
  have h4_le : 4 / |(additiveImbalance S μ : ℝ)| ≤ ε := by
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have habs_pos : 0 < |(additiveImbalance S μ : ℝ)| := lt_of_lt_of_le hM_pos_r habs_ge
    rw [div_le_iff₀ habs_pos]
    have h2 : 4 ≤ ε * (M : ℝ) := by
      have := (div_lt_iff₀ hε).mp hM_gt
      linarith
    nlinarith
  dsimp [J_formal]
  rw [ite_eq_right himb_ne]
  exact h4_le

/-! ### Room constant `c_formal` and Bernoulli inequality -/

private lemma one_add_pow_sub_one_le (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (hku : 2 * (k : ℝ) * u ≤ 1) :
    (1 + u) ^ k - 1 ≤ 2 * (k : ℝ) * u := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hku' : 2 * (k : ℝ) * u ≤ 1 := by
      push_cast at hku
      linarith
    have hih := ih hku'
    have hpow_le : (1 + u) ^ k ≤ 2 := by linarith
    have hstep : (1 + u) ^ (k + 1) - 1 = ((1 + u) ^ k - 1) + (1 + u) ^ k * u := by
      rw [pow_succ]
      ring
    rw [hstep]
    have hmul : (1 + u) ^ k * u ≤ 2 * u := mul_le_mul_of_nonneg_right hpow_le hu0
    push_cast
    linarith

private lemma inv_one_sub_pow_sub_one_le (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs_half : s ≤ 1 / 2)
    (hks : 4 * (k : ℝ) * s ≤ 1) :
    (1 - s)⁻¹ ^ k - 1 ≤ 4 * (k : ℝ) * s := by
  let u : ℝ := (1 - s)⁻¹ - 1
  have hpos : 0 < 1 - s := by linarith
  have hinv_le : (1 - s)⁻¹ ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - s := by linarith
    have h2 := (inv_le_inv₀ hpos (by norm_num)).mpr h1
    norm_num at h2
    exact h2
  have hu_eq : u = s * (1 - s)⁻¹ := by
    dsimp [u]
    have hne : 1 - s ≠ 0 := hpos.ne'
    field_simp [hne]
    ring
  have hu0 : 0 ≤ u := by
    rw [hu_eq]
    exact mul_nonneg hs0 (inv_nonneg.mpr hpos.le)
  have hu_le : u ≤ 2 * s := by
    rw [hu_eq]
    nlinarith
  have hku_le : 2 * (k : ℝ) * u ≤ 4 * (k : ℝ) * s := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have h1u : 1 + u = (1 - s)⁻¹ := by dsimp [u]; ring
  rw [← h1u]
  exact (one_add_pow_sub_one_le k hu0 (hku_le.trans hks)).trans hku_le

private def c_cauchy_room (D : AdditiveBRoomData) : ℝ :=
  2 * Real.exp 1 * ((D.left.count + D.right.count + 1 : ℕ) : ℝ)

private def k_dim_room (D : AdditiveBRoomData) : ℝ :=
  ((D.left.count + D.right.count + 1 : ℕ) : ℝ)

private def β_ratio_room (D : AdditiveBRoomData) : ℝ :=
  max D.boundRatio 1

private def ε_room (D : AdditiveBRoomData) : ℝ :=
  min 1 (1 / (64 * c_cauchy_room D * β_ratio_room D))

private def c_formal (D : AdditiveBRoomData) : ℝ :=
  min (1 / 32) (ε_room D / (c_cauchy_room D * (4 * k_dim_room D + 4)))

private lemma k_dim_room_ge_one (D : AdditiveBRoomData) : 1 ≤ k_dim_room D := by
  dsimp [k_dim_room]
  have : 1 ≤ D.left.count + D.right.count + 1 := by omega
  exact_mod_cast this

private lemma c_cauchy_room_pos (D : AdditiveBRoomData) : 0 < c_cauchy_room D := by
  have hk := k_dim_room_ge_one D
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  dsimp [c_cauchy_room]
  change 0 < 2 * Real.exp 1 * k_dim_room D
  positivity

private lemma β_ratio_room_pos (D : AdditiveBRoomData) : 0 < β_ratio_room D :=
  lt_of_lt_of_le one_pos (le_max_right _ _)

private lemma ε_room_pos (D : AdditiveBRoomData) : 0 < ε_room D := by
  have hc := c_cauchy_room_pos D
  have hβ := β_ratio_room_pos D
  dsimp [ε_room]
  exact lt_min one_pos (by positivity)

private lemma c_formal_pos (D : AdditiveBRoomData) : 0 < c_formal D := by
  have hε := ε_room_pos D
  have hc := c_cauchy_room_pos D
  have hk := k_dim_room_ge_one D
  dsimp [c_formal]
  exact lt_min (by norm_num) (by positivity)

private lemma c_formal_le_inv32 (D : AdditiveBRoomData) : c_formal D ≤ 1 / 32 :=
  min_le_left _ _

private lemma c_formal_le_inv16 (D : AdditiveBRoomData) : c_formal D ≤ 1 / 16 :=
  (c_formal_le_inv32 D).trans (by norm_num)

private lemma c_formal_small_side (S : AdditiveBSpec) {k' : ℕ}
    (hk' : k' ≤ S.left.count + S.right.count) :
    let y := c_formal (additiveBRoomData S) * S.profileRadius
    2 * residualCauchyConstant S * y ≤ S.profileRadius ∧
    8 * 4 * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ k' - 1) ≤
        S.stateRadius / residualCauchyConstant S := by
  let D := additiveBRoomData S
  let y := c_formal D * S.profileRadius
  let s := residualCauchyConstant S * y / S.profileRadius
  have hρ_pos := S.profileRadius_positive
  have hc_eq : c_cauchy_room D = residualCauchyConstant S := rfl
  have hs_eq : s = c_cauchy_room D * c_formal D := by
    dsimp [s, y]
    rw [← hc_eq]
    have hρ_ne : S.profileRadius ≠ 0 := hρ_pos.ne'
    field_simp [hρ_ne]
  have hc_pos := c_cauchy_room_pos D
  have hcf_pos := c_formal_pos D
  have hs0 : 0 ≤ s := by
    rw [hs_eq]
    positivity
  have hk_ge1 := k_dim_room_ge_one D
  have hs_mul_le : s * (4 * k_dim_room D + 4) ≤ ε_room D := by
    rw [hs_eq]
    have hcf_le : c_formal D ≤ ε_room D / (c_cauchy_room D * (4 * k_dim_room D + 4)) :=
      min_le_right _ _
    have hdenom_pos : 0 < c_cauchy_room D * (4 * k_dim_room D + 4) := by positivity
    calc c_cauchy_room D * c_formal D * (4 * k_dim_room D + 4)
        = c_formal D * (c_cauchy_room D * (4 * k_dim_room D + 4)) := by ring
      _ ≤ ε_room D := (le_div_iff₀ hdenom_pos).mp hcf_le
  have hε_le_one : ε_room D ≤ 1 := min_le_left _ _
  have hs_le_inv8 : s ≤ 1 / 8 := by
    have h8 : 8 * s ≤ s * (4 * k_dim_room D + 4) := by nlinarith
    linarith
  have hs_half : s ≤ 1 / 2 := hs_le_inv8.trans (by norm_num)
  have hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius := by
    have h2s : 2 * s ≤ 1 := by linarith
    dsimp [s] at h2s
    have h1 := (div_le_iff₀ hρ_pos).mp (by linarith : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2)
    linarith
  have hk'_le : (k' : ℝ) ≤ k_dim_room D := by
    dsimp [k_dim_room, D, additiveBRoomData]
    have : k' ≤ S.left.count + S.right.count + 1 := by omega
    exact_mod_cast this
  have h4k's : 4 * (k' : ℝ) * s ≤ ε_room D := by
    have h1 : 4 * (k' : ℝ) * s ≤ s * (4 * k_dim_room D + 4) := by nlinarith
    exact h1.trans hs_mul_le
  have hphi : (1 - s)⁻¹ ^ k' - 1 ≤ ε_room D :=
    (inv_one_sub_pow_sub_one_le k' hs0 hs_half (h4k's.trans hε_le_one)).trans h4k's
  have hB_le : S.field.bound ≤ β_ratio_room D * S.stateRadius := by
    have hratio : S.field.bound / S.stateRadius ≤ β_ratio_room D := by
      change D.boundRatio ≤ β_ratio_room D
      exact le_max_left _ _
    exact (div_le_iff₀ S.stateRadius_positive).mp hratio
  have hε_bound : ε_room D ≤ 1 / (64 * c_cauchy_room D * β_ratio_room D) :=
    min_le_right _ _
  have hβ_pos := β_ratio_room_pos D
  have hsmall : 8 * 4 * S.field.bound * ((1 - s)⁻¹ ^ k' - 1) ≤
      S.stateRadius / residualCauchyConstant S := by
    have hphi0 : 0 ≤ (1 - s)⁻¹ ^ k' - 1 := by
      have hsub_pos : 0 < 1 - s := by linarith
      have hinv1 : 1 ≤ (1 - s)⁻¹ := one_le_inv₀ hsub_pos |>.mpr (by linarith)
      have hpow1 : 1 ≤ (1 - s)⁻¹ ^ k' := one_le_pow₀ hinv1
      linarith
    have hr_pos := S.stateRadius_positive
    have hβr_pos : 0 < β_ratio_room D * S.stateRadius := mul_pos hβ_pos hr_pos
    calc 8 * 4 * S.field.bound * ((1 - s)⁻¹ ^ k' - 1)
        ≤ 32 * (β_ratio_room D * S.stateRadius) * ε_room D := by
          have h1 : S.field.bound * ((1 - s)⁻¹ ^ k' - 1) ≤
              (β_ratio_room D * S.stateRadius) * ε_room D :=
            mul_le_mul hB_le hphi hphi0 hβr_pos.le
          linarith
      _ ≤ 32 * (β_ratio_room D * S.stateRadius) *
            (1 / (64 * c_cauchy_room D * β_ratio_room D)) :=
          mul_le_mul_of_nonneg_left hε_bound (by linarith)
      _ = (S.stateRadius / residualCauchyConstant S) / 2 := by
          rw [hc_eq]
          have hcc_ne := (residualCauchyConstant_pos S).ne'
          have hβ_ne := hβ_pos.ne'
          field_simp [hcc_ne, hβ_ne]
          ring
      _ ≤ S.stateRadius / residualCauchyConstant S := by
          have hpos : 0 ≤ S.stateRadius / residualCauchyConstant S :=
            div_nonneg hr_pos.le (residualCauchyConstant_pos S).le
          linarith
  exact ⟨hyc, hsmall⟩

private lemma formalBox_subset_eight_room (S : AdditiveBSpec) :
    additiveBFormalBox S
      (4 * (c_formal (additiveBRoomData S) * min 1 S.profileRadius))
      (4 * (c_formal (additiveBRoomData S) * min S.parameterRadius S.stateRadius)) ⊆
      formalRoom S (min S.profileRadius (1 / 2) / 2) (S.stateRadius / 8) S.parameterRadius := by
  let D := additiveBRoomData S
  have hcf_pos := (c_formal_pos D).le
  have hcf_le := c_formal_le_inv32 D
  have hP : 4 * (c_formal D * min 1 S.profileRadius) ≤ min S.profileRadius (1 / 2) / 2 := by
    have hmin0 : 0 ≤ min 1 S.profileRadius := le_min zero_le_one S.profileRadius_positive.le
    have h1 : 4 * (c_formal D * min 1 S.profileRadius) ≤ (1 / 8) * min 1 S.profileRadius := by
      nlinarith
    have h2 : (1 / 8) * min 1 S.profileRadius ≤ S.profileRadius / 2 := by
      have : min 1 S.profileRadius ≤ S.profileRadius := min_le_right _ _
      linarith [S.profileRadius_positive]
    have h3 : (1 / 8) * min 1 S.profileRadius ≤ (1 / 2 : ℝ) / 2 := by
      have : min 1 S.profileRadius ≤ 1 := min_le_left _ _
      linarith
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_min_iff]
    exact ⟨by linarith, by linarith⟩
  have hS : 4 * (c_formal D * min S.parameterRadius S.stateRadius) ≤ S.stateRadius / 8 := by
    have hmin0 : 0 ≤ min S.parameterRadius S.stateRadius :=
      le_min S.parameterRadius_positive.le S.stateRadius_positive.le
    have h1 : 4 * (c_formal D * min S.parameterRadius S.stateRadius) ≤
        (1 / 8) * min S.parameterRadius S.stateRadius := by nlinarith
    have h2 : min S.parameterRadius S.stateRadius ≤ S.stateRadius := min_le_right _ _
    linarith
  have hA : 4 * (c_formal D * min S.parameterRadius S.stateRadius) ≤ S.parameterRadius := by
    have hmin0 : 0 ≤ min S.parameterRadius S.stateRadius :=
      le_min S.parameterRadius_positive.le S.stateRadius_positive.le
    have h1 : 4 * (c_formal D * min S.parameterRadius S.stateRadius) ≤
        (1 / 8) * min S.parameterRadius S.stateRadius := by nlinarith
    have h2 : min S.parameterRadius S.stateRadius ≤ S.parameterRadius := min_le_left _ _
    linarith [S.parameterRadius_positive]
  exact (additiveBFormalBox_subset_formalRoom S _ _).trans (formalRoom_mono hP hS hA)

private lemma pow_succ_self_le_exp_mul_factorial (j : ℕ) :
    (j + 1 : ℝ) ^ j ≤ Real.exp 1 ^ (j + 1) * (j.factorial : ℝ) := by
  have hj1_pos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
  have hseries := Real.pow_div_factorial_le_exp (j + 1 : ℝ) hj1_pos.le j
  have hexp_pow : Real.exp (j + 1 : ℝ) = Real.exp 1 ^ (j + 1) := by
    have h1 : (j + 1 : ℝ) = ((j + 1 : ℕ) : ℝ) * 1 := by push_cast; ring
    rw [h1, Real.exp_nat_mul]
  rw [hexp_pow] at hseries
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  exact (div_le_iff₀ hfac_pos).mp hseries


/- Proof sketch (06-additive.tex:416–560). Write `P := min 1 S.profileRadius`,
`O := min S.parameterRadius S.stateRadius`, `ρ := c D · S.profileRadius` (the fast radius) and
`M j ν := sup` of the entry over the box (finite: the coefficients are analytic on the larger
field box, `residualFormalFieldBox S`, which contains the closure of the box when `c D ≤ 1/16`;
or any explicit majorant produced below).
Choice of `c D`: small against `1 / (1 + D.boundRatio)` and the Cauchy constants of the field
(fast Taylor coefficients `≤ bound · (C / S.profileRadius)^{|α_fast|} (C / S.stateRadius)^{α_last}`,
`residualFieldMajorant`), so that the formal pure sides at fast radius `ρ` stay in a quarter of the
state disk and the pure-side multiplier `A₀ = ∂_v G(X, 0, H, u + t₀(H))` has a finite weighted sum
`M_A` (06-additive.tex:357–364,416–431).
Induction (fixed request `r`, kind, state order `d`; close the request under smaller left
orders, opposite initial indices and lower state jets; finitely many blocks):
(i) Reservoirs: `η_k = c₁/(k+1)²`; profile and state disks `x_k = x_∞ + Σ_{h>k} η_h`,
`R_k = R_∞ + Σ_{h>k} η_h` between the box and the field box; at block `k` the formal disks
`x_{k,j}^{(J)} = x_k + η_k/4 + (η_k/4)(1 - j/(J+1))` (06-additive.tex:426–437,481–495).
(ii) Formal norm `‖F‖_{k,J} = Σ_{j ≤ J} θ^j Σ_n ρ^{|n|} sup_{|X| < x_{k,j}^{(J)}, |u - u_c| < R_k + η_k/4} |F_{jn}|`,
`θ = ε_k/(J+1)`; it is an algebra norm (nested disks), and by Cauchy
`‖h D_X‖ ≤ C ε_k/η_k`, `‖h² ∂_h‖ ≤ C ε_k`, `‖Δ⁻¹ h κ‖ ≤ C ε_k` on the high tail
(`(1 + |n|)/|Δ_{mn}| ≤ C` there, `|κ_{mn}| ≤ C (1 + |n|)`) (06-additive.tex:489–512).
(iii) The forcing of block `(k, v)` is a finite Taylor expression in lower blocks (composition
with the field majorant, drift with inherited Cauchy losses
`‖∂_u^d F‖_{R_k + η_k/4} ≤ d! (4/(3η_k))^d ‖F‖_{R_{k-1}}`): bounded by
`Φ_{k,v}(M_≺) = C_{k,v}(1 + η_k^{-d_k})(1 + M_≺)^{D_k}`, independent of `J`.
(iv) Dividing by the diagonal `Δ(1+Z)` (`residualFormalCoeffs_eq_next`, a sheet of this batch):
`M_{k,v} ≤ Φ_{k,v} + C_{k,v} ε_k (1 + η_k^{-1}) M_{k,v}` for an exceptional index, and with
`C M_A / N_k + C_k ε_k (1 + η_k^{-1})` for the high tail (indices `|n| ≥ N_k`, one sign of `Δ`).
Choose `N_k` with `C M_A / N_k ≤ 1/4`, then `ε_k` with the other coefficients `≤ 1/4`; absorb:
`M_{k,v} ≤ 2 Φ_{k,v}`, independent of `J`. At `J = j`: `Σ_n ρ^{|n|} sup|c_{jn}| ≤ C₀ ((j+1)/ε)^j
≤ K^{j+1} j!` (`j^j ≤ e^j j!`). State derivatives `d` on the reserved disks cost fixed Cauchy
constants. Shrinking `ρ` to `c D · S.profileRadius` keeps everything (sums decrease). -/
/-- Whole fixed-side tails of the formal residual coefficients, after any state derivative, have
coefficient majorants on a fixed fraction of the field's boxes whose weighted sums on a fixed
fraction of the profile box are Gevrey of order one in the slow order. The fraction depends only
on the room data. Source: `06-additive.tex:285–316,416–560`. -/
theorem residual_formal_tail_gevrey : ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D ∧ c D ≤ 1 / 16) ∧
    ∀ (S : AdditiveBSpec) (kind : Bool) (r : AdditiveBTailRequest S) (d : ℕ),
      ∃ (K : ℝ) (M : ℕ → (Fin r.dimension → ℕ) → ℝ), 0 < K ∧ (∀ j ν, 0 ≤ M j ν) ∧
        (∀ j ν x, x ∈ additiveBFormalBox S
            (4 * (c (additiveBRoomData S) * min 1 S.profileRadius))
            (4 * (c (additiveBRoomData S) * min S.parameterRadius S.stateRadius)) →
          ‖additiveBFormalEntry (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ j x‖ ≤ M j ν) ∧
        (∀ j, Summable (fun ν => M j ν *
          (c (additiveBRoomData S) * S.profileRadius) ^ additiveFastDegree ν)) ∧
        (∀ j, (∑' ν, M j ν * (c (additiveBRoomData S) * S.profileRadius) ^ additiveFastDegree ν) ≤
          K ^ (j + 1) * (j.factorial : ℝ)) := by
  refine ⟨c_formal, fun D => ⟨c_formal_pos D, c_formal_le_inv16 D⟩, ?_⟩
  intro S kind r d
  let D := additiveBRoomData S
  let y := c_formal D * S.profileRadius
  have hy_pos : 0 < y := mul_pos (c_formal_pos D) S.profileRadius_positive
  let K_deg : ℕ := match r with
    | .left m₀ => ∑ i, m₀ i
    | .right n₀ => ∑ j, n₀ j
  have hmin_le : ∀ ν : Fin r.dimension → ℕ, minSideDeg S (r.index ν) ≤ K_deg := by
    cases r with
    | left m₀ =>
      dsimp [AdditiveBTailRequest.dimension, AdditiveBTailRequest.index, K_deg, minSideDeg]
      intro ν
      refine (min_le_left _ _).trans ?_
      dsimp [leftDeg]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      exact Fin.append_left m₀ ν i
    | right n₀ =>
      dsimp [AdditiveBTailRequest.dimension, AdditiveBTailRequest.index, K_deg, minSideDeg]
      intro ν
      refine (min_le_right _ _).trans ?_
      dsimp [rightDeg]
      refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
      exact Fin.append_right ν n₀ j
  let b_val : (Fin r.dimension → ℕ) → ℝ := fun ν =>
    if kind then (residualRecursiveBound S (J_formal S) (cauchy_formal S K_deg) (r.index ν)).1
    else (residualRecursiveBound S (J_formal S) (cauchy_formal S K_deg) (r.index ν)).2
  have hb_nonneg : ∀ ν, 0 ≤ b_val ν := by
    intro ν
    dsimp [b_val]
    have hrec0 := residualRecursiveBound_nonneg S (J_formal S) (cauchy_formal S K_deg)
      (J_formal_nonneg S) (cauchy_formal_nonneg S K_deg) (r.index ν)
    split_ifs
    · exact hrec0.1
    · exact hrec0.2
  have h_summable_base : Summable (fun ν => b_val ν * y ^ additiveFastDegree ν) := by
    have h_comm : (fun ν => b_val ν * y ^ additiveFastDegree ν) =
        (fun ν => y ^ additiveFastDegree ν * b_val ν) :=
      funext fun ν => mul_comm _ _
    rw [h_comm]
    cases r with
    | left m₀ =>
      obtain ⟨hyc, hsmall⟩ := c_formal_small_side S (Nat.le_add_left S.right.count S.left.count)
      have hrow := (residual_row_sums S (J_formal S) (cauchy_formal S K_deg)
        (J_formal_nonneg S) (cauchy_formal_nonneg S K_deg) 4 (by norm_num)
        (fun μ _ => J_formal_le_four S μ)
        (fun m ε hε => J_formal_row_tail S m ε hε)
        (fun _ => ⟨stateCauchyFactor S K_deg, fun _ _ => le_rfl⟩)
        y hy_pos hyc hsmall).1 m₀
      dsimp [b_val, AdditiveBTailRequest.dimension, AdditiveBTailRequest.index, additiveFastDegree]
      cases kind
      · exact hrow.2
      · exact hrow.1
    | right n₀ =>
      obtain ⟨hyc, hsmall⟩ := c_formal_small_side S (Nat.le_add_right S.left.count S.right.count)
      have hcol := (residual_column_sums S (J_formal S) (cauchy_formal S K_deg)
        (J_formal_nonneg S) (cauchy_formal_nonneg S K_deg) 4 (by norm_num)
        (fun μ _ => J_formal_le_four S μ)
        (fun n ε hε => J_formal_col_tail S n ε hε)
        (fun _ => ⟨stateCauchyFactor S K_deg, fun _ _ => le_rfl⟩)
        y hy_pos hyc hsmall).1 n₀
      dsimp [b_val, AdditiveBTailRequest.dimension, AdditiveBTailRequest.index, additiveFastDegree]
      cases kind
      · exact hcol.2
      · exact hcol.1
  let δ : ℝ := S.stateRadius / 8
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [S.stateRadius_positive]
  let C_d : ℝ := ((d : ℝ) / δ) ^ d
  have hC_d_nonneg : 0 ≤ C_d := by dsimp [C_d]; positivity
  let S_sum : ℝ := ∑' ν, b_val ν * y ^ additiveFastDegree ν
  have hS_sum_nonneg : 0 ≤ S_sum :=
    tsum_nonneg fun ν => mul_nonneg (hb_nonneg ν) (pow_nonneg hy_pos.le _)
  let M : ℕ → (Fin r.dimension → ℕ) → ℝ := fun j ν =>
    (C_d * ((j + 1 : ℝ) * (θ_formal S K_deg)⁻¹) ^ j) * b_val ν
  let A_const : ℝ := max 1 (C_d * S_sum + 1)
  let B_base : ℝ := max 1 ((θ_formal S K_deg)⁻¹)
  let K : ℝ := A_const * Real.exp 1 * B_base
  have hA_ge1 : 1 ≤ A_const := le_max_left 1 _
  have hB_ge1 : 1 ≤ B_base := le_max_left 1 _
  have hK_pos : 0 < K := by
    dsimp [K]
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    positivity
  have hM_nonneg : ∀ j ν, 0 ≤ M j ν := by
    intro j ν
    dsimp [M]
    have hθ_pos := θ_formal_pos S K_deg
    exact mul_nonneg (mul_nonneg hC_d_nonneg (pow_nonneg (by positivity) j)) (hb_nonneg ν)
  refine ⟨K, M, hK_pos, hM_nonneg, ?_, ?_, ?_⟩
  · intro j ν x hx
    have hx_room := formalBox_subset_eight_room S hx
    let rProf := min S.profileRadius (1 / 2) / 2
    have hsub_full : formalRoom S rProf (δ + δ) S.parameterRadius ⊆
        formalRoom S (min S.profileRadius (1 / 2)) S.stateRadius S.parameterRadius := by
      refine formalRoom_mono ?_ ?_ le_rfl
      · dsimp [rProf]
        have : 0 < min S.profileRadius (1 / 2) := lt_min S.profileRadius_positive (by norm_num)
        linarith
      · dsimp [δ]
        linarith [S.stateRadius_positive]
    have hf_anal : AnalyticOnNhd ℂ (residualFormalCoeffs S kind (r.index ν) j)
        (formalRoom S rProf (δ + δ) S.parameterRadius) :=
      (analyticOnNhd_residualFormalCoeffs_of_room S j kind (r.index ν)).mono hsub_full
    have hB_room : ∀ z ∈ formalRoom S rProf (δ + δ) S.parameterRadius,
        ‖residualFormalCoeffs S kind (r.index ν) j z‖ ≤
          ((j + 1 : ℝ) * (θ_formal S K_deg)⁻¹) ^ j * b_val ν := by
      intro z hz
      have hν_deg := hmin_le ν
      have hρ_le := (ρ_prof_bounds S (le_rfl : j ≤ j)).1
      have hR_le : δ + δ ≤ R_state S K_deg (minSideDeg S (r.index ν)) := by
        have h1 := (R_state_bounds S hν_deg).1
        dsimp [δ]
        linarith
      have hz_res : z ∈ formalRoom S (ρ_prof S j j)
          (R_state S K_deg (minSideDeg S (r.index ν))) S.parameterRadius :=
        formalRoom_mono hρ_le hR_le le_rfl hz
      have h1 := norm_residualFormalCoeffs_le_formalMajorant S K_deg j j le_rfl
        kind (r.index ν) hν_deg z hz_res
      have h2 := formalMajorantCoeffs_le_residualRecursiveBound S K_deg j kind (r.index ν)
      have hj1_0 : 0 ≤ (j + 1 : ℝ) ^ j := by positivity
      calc ‖residualFormalCoeffs S kind (r.index ν) j z‖
          ≤ (j + 1 : ℝ) ^ j * formalMajorantCoeffs S K_deg kind (r.index ν) j := h1
        _ ≤ (j + 1 : ℝ) ^ j * ((θ_formal S K_deg)⁻¹ ^ j * b_val ν) :=
            mul_le_mul_of_nonneg_left h2 hj1_0
        _ = ((j + 1 : ℝ) * (θ_formal S K_deg)⁻¹) ^ j * b_val ν := by
            rw [mul_pow]
            ring
    have hentry := norm_additiveBFormalEntry_le_of_room S hδ_pos d hf_anal hB_room hx_room
    calc ‖additiveBFormalEntry (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ j x‖
        ≤ (((j + 1 : ℝ) * (θ_formal S K_deg)⁻¹) ^ j * b_val ν) * C_d := hentry
      _ = M j ν := by dsimp [M]; ring
  · intro j
    have heq : (fun ν => M j ν * y ^ additiveFastDegree ν) =
        (fun ν => (C_d * ((j + 1 : ℝ) * (θ_formal S K_deg)⁻¹) ^ j) *
          (b_val ν * y ^ additiveFastDegree ν)) := by
      funext ν
      dsimp [M]
      ring
    rw [heq]
    exact h_summable_base.mul_left _
  · intro j
    have heq : (fun ν => M j ν * y ^ additiveFastDegree ν) =
        (fun ν => (C_d * ((j + 1 : ℝ) * (θ_formal S K_deg)⁻¹) ^ j) *
          (b_val ν * y ^ additiveFastDegree ν)) := by
      funext ν
      dsimp [M]
      ring
    rw [heq, tsum_mul_left]
    have hA_bound : C_d * S_sum ≤ A_const ^ (j + 1) := by
      have h1 : C_d * S_sum ≤ A_const := by
        dsimp [A_const]
        exact (by linarith : C_d * S_sum ≤ C_d * S_sum + 1).trans (le_max_right 1 _)
      exact h1.trans (le_self_pow₀ hA_ge1 (Nat.succ_ne_zero j))
    have hθ_bound : (θ_formal S K_deg)⁻¹ ^ j ≤ B_base ^ (j + 1) := by
      have hθ0 : 0 ≤ (θ_formal S K_deg)⁻¹ := inv_nonneg.mpr (θ_formal_pos S K_deg).le
      have h1 : (θ_formal S K_deg)⁻¹ ^ j ≤ B_base ^ j :=
        pow_le_pow_left₀ hθ0 (le_max_right 1 _) j
      exact h1.trans (pow_le_pow_right₀ hB_ge1 (Nat.le_succ j))
    have hj_bound := pow_succ_self_le_exp_mul_factorial j
    have hθ_pow0 : 0 ≤ (θ_formal S K_deg)⁻¹ ^ j :=
      pow_nonneg (inv_nonneg.mpr (θ_formal_pos S K_deg).le) j
    have hj_pow0 : 0 ≤ (j + 1 : ℝ) ^ j := by positivity
    calc (C_d * ((j + 1 : ℝ) * (θ_formal S K_deg)⁻¹) ^ j) * S_sum
        = (C_d * S_sum) * ((j + 1 : ℝ) ^ j * (θ_formal S K_deg)⁻¹ ^ j) := by
          rw [mul_pow]; ring
      _ ≤ A_const ^ (j + 1) *
          ((Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) * B_base ^ (j + 1)) := by
          refine mul_le_mul hA_bound (mul_le_mul hj_bound hθ_bound hθ_pow0 (by positivity))
            (mul_nonneg hj_pow0 hθ_pow0) (by positivity)
      _ = K ^ (j + 1) * (j.factorial : ℝ) := by
          dsimp [K]
          rw [mul_pow, mul_pow]
          ring

end Hilbert16.AdditiveB
