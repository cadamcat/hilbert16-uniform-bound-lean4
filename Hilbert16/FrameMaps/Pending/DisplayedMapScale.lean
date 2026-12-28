import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundBound
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialOutputBounds
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.MonomialFormula
/-! # The displayed monomial map transports the factor bounds at every modulus

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A formula jet is determined by the lifted atoms of the formula near the point: two evaluations
of the same normalization formula on evaluations with the same lift have the same jets at every
point of both domains. -/
private theorem normalization_jet_eq_of_lift (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {O W : PacketRequest m n k b} {T₁ : PacketTest F n b O} {T₂ : PacketTest F n b W}
    (E₁ : PacketEvaluation C T₁)
    (E₂ : PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep) T₂)
    (hin : T₂.input = T₁.input) (hlift : E₂.lift = E₁.lift) (sign : Bool) (r : NormalizationRequest m)
    {D₁ D₂ : Set ℂ}
    (M : FormulaEvaluation E₂ (PacketFormula.normalization sign r.band r.exponent) D₂)
    (N : FormulaEvaluation E₁ (PacketFormula.normalization sign r.band r.exponent) D₁)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) :
    M.jet word z = N.jet word z := by
  obtain ⟨WM, vM, hWM_open, hxM, hM_atoms, -, hM_jet⟩ := M.local_formula z hz₂
  obtain ⟨WN, vN, hWN_open, hxN, hN_atoms, -, hN_jet⟩ := N.local_formula z hz₁
  let x₀ := T₁.input z
  have h_open : IsOpen (WM ∩ WN) := hWM_open.inter hWN_open
  have hx₀ : x₀ ∈ WM ∩ WN := by
    refine ⟨?_, hxN⟩
    have h := hxM
    rw [hin] at h
    exact h
  have heq : Set.EqOn
      ((PacketFormula.normalization sign r.band r.exponent).eval vM)
      ((PacketFormula.normalization sign r.band r.exponent).eval vN)
      (WM ∩ WN) := by
    intro w hw
    have hval : ∀ l : Fin m, vM (.logarithm sign r.band l) w = vN (.logarithm sign r.band l) w := by
      intro l
      have haM : (PacketAtom.logarithm sign r.band l : PacketAtom (displayedCore F C γ scaleCoeff scaleRep)) ∈
          (PacketFormula.normalization sign r.band r.exponent).atoms := by
        rw [normalization_atoms]
        exact ⟨l, rfl⟩
      have haN : (PacketAtom.logarithm sign r.band l : PacketAtom C) ∈
          (PacketFormula.normalization sign r.band r.exponent).atoms := by
        rw [normalization_atoms]
        exact ⟨l, rfl⟩
      obtain ⟨rM, htagM, hdomM, hvalM⟩ := hM_atoms _ haM
      obtain ⟨rN, htagN, hdomN, hvalN⟩ := hN_atoms _ haN
      have h1 : (C.logarithm sign r.band l).tag rM = E₁.lift sign r.band :=
        htagM.trans ((E₂.logarithm_lift sign r.band l).trans
          (congrFun (congrFun hlift sign) r.band))
      have h2 : (C.logarithm sign r.band l).tag rN = E₁.lift sign r.band :=
        htagN.trans (E₁.logarithm_lift sign r.band l)
      have htag : (C.logarithm sign r.band l).tag rM = (C.logarithm sign r.band l).tag rN :=
        h1.trans h2.symm
      have hoverlap := (C.logarithm sign r.band l).overlap rM rN htag
      have hw_dom : w ∈ (C.logarithm sign r.band l).domain rM ∩
          (C.logarithm sign r.band l).domain rN :=
        ⟨hdomM hw.1, hdomN hw.2⟩
      exact (hvalM hw.1).trans ((hoverlap hw_dom).trans (hvalN hw.2).symm)
    have hsum : (∑ l, (r.exponent l : ℂ) * Complex.exp (vM (.logarithm sign r.band l) w)) =
        (∑ l, (r.exponent l : ℂ) * Complex.exp (vN (.logarithm sign r.band l) w)) :=
      Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun l _ => congrArg (fun t : ℂ => (r.exponent l : ℂ) * Complex.exp t) (hval l))
    have hterm := congrArg Complex.exp hsum
    exact (normalization_eval sign r.band r.exponent vM w).trans
      (hterm.trans (normalization_eval sign r.band r.exponent vN w).symm)
  have hloc : Filter.EventuallyEq (nhds x₀)
      ((PacketFormula.normalization sign r.band r.exponent).eval vM)
      ((PacketFormula.normalization sign r.band r.exponent).eval vN) := by
    filter_upwards [h_open.mem_nhds hx₀] with y hy
    exact heq hy
  have hjet_eq := (complexIndependentJet_eventuallyEq hloc word).self_of_nhds
  rw [hM_jet word, hN_jet word, hin]
  exact hjet_eq

/-- The vanishing modulus `K (ℓ + ℓ')` with a nonnegative multiplier. -/
private def scaledSumModulus (K : ℝ) (hK : 0 ≤ K) (L L' : VanishingModulus) : VanishingModulus where
  value u := K * (L.value u + L'.value u)
  nonnegative u := mul_nonneg hK (add_nonneg (L.nonnegative u) (L'.nonnegative u))
  tends_zero := by
    simpa using (L.tends_zero.add L'.tends_zero).const_mul K

/-- The nonterminal estimate at a single displayed label. The request
constant dominates the Taylor constant for the label and the word.
Only the factors of this label and the zero prefixes are used.
Source: 04-calculus.tex:245–313,315–354,407–429. -/
private theorem displayed_band_budget (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) :
    ∃ K L : ℝ, 1 ≤ K ∧ 0 ≤ L ∧
      ∀ (i : ι) (s : Bool) (j : Fin m) (α : Space j.val)
        (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) (X : ℝ), 0 ≤ X →
      (A_base.test i).MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
        s ⟨j.castSucc, α⟩ z →
      w ∈ Q.derivatives →
      z ∈ ((A_base.test i).geometry.room s j).belowSide →
      z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).domain
        s ⟨j.castSucc, α⟩ →
      (∀ β l, RequestedBackgroundLabel Q s j β l → ∀ v ∈ Q.derivatives,
        (A_base.test i).BackgroundDemandAt Q l s ⟨j.castSucc, β⟩ z →
        z ∈ (E_base i).backgroundRawDomain l s ⟨j.castSucc, β⟩ →
        logPlusNorm (((E_base i).backgroundRaw l s ⟨j.castSucc, β⟩).jet v z) ≤ X) →
      (∀ l, j ≤ l →
        |(((A_base.test i).geometry.determination s j).scale l z).re| +
          logPlusNorm (((A_base.test i).geometry.determination s j).scale l z) ≤ X) →
      logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
        s ⟨j.castSucc, α⟩).jet w z) ≤ K * X + L := by
  classical
  let W := displayedMergeRequest F C γ scaleCoeff scaleRep R Q
  let D := displayedRequestConst F C γ (displayedFactorKeys W.labels W.domainUses).toFinset Q.derivatives
  let B : ℝ := (Q.taylorOrder + 2 : ℝ) * A_base.commonBound *
    (1 + A_base.commonBound ^ 2) ^ (Q.taylorOrder + 1)
  have hD : 0 ≤ D := displayedRequestConst_nonneg F C γ _ _
  have hB : 0 ≤ B := by
    have := A_base.commonBound_positive
    unfold B
    positivity
  refine ⟨1 + 2 * D, D * (B + 1), by linarith, by positivity, ?_⟩
  intro i s j α w z X hx main hw below hz raw scale
  have sub (v) (hv : v.Sublist w) := Q.derivatives_sublist w hw v hv
  have req {β l} (h : RequestedBackgroundLabel
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) s j β l) :
      RequestedBackgroundLabel Q s j β l := by
    obtain ⟨v, hv, e, f, g⟩ := h
    exact ⟨v, h_src.2.2.2.1 v hv, e, f, g⟩
  have requested (f : Fin m × Space j.val)
      (needed : f ∈ termFactors (displayedTerms C γ s j α) ∨ f.2 = 0) :
      RequestedBackgroundLabel Q s j f.2 f.1 :=
    req (displayedFactor_requested_of_occurrence F C γ scaleCoeff scaleRep main.requestedMainLabel needed)
  have region (f : Fin m × Space j.val)
      (needed : f ∈ termFactors (displayedTerms C γ s j α) ∨ f.2 = 0) :
      (A_base.test i).BackgroundDemandAt Q f.1 s ⟨j.castSucc, f.2⟩ z :=
    displayed_background_at_occurrence F C γ scaleCoeff scaleRep h_src (fun _ _ _ => Set.Subset.rfl) main needed
  have fac := displayed_factor_mem F C γ scaleCoeff scaleRep h_src (E_base i)
    (sign := s) (j := j) (α := α) hz
  have hy := add_nonneg hx hB
  have bound := displayedRaw_jet_le F C γ scaleCoeff scaleRep h_src (E_base i)
    s j α below.1 w hx hy
    (fun f hf v hv => norm_le_exp_of_logPlusNorm (raw f.2 f.1
      (requested f (Or.inl hf)) v (sub v hv) (region f (Or.inl hf)) (fac f hf)))
    (fun l v hv => by
      rw [← (E_base i).background_zero_value l s j v z below.1]
      exact norm_le_exp_of_logPlusNorm (raw 0 l
        (requested (l, 0) (Or.inr rfl)) v (sub v hv) (region (l, 0) (Or.inr rfl))
        ((E_base i).background_zero_prefix l s j below.1)))
    (fun l hl => norm_le_exp_of_logPlusNorm
      ((le_add_of_nonneg_left (abs_nonneg _)).trans ((scale l hl).trans (by linarith))))
    (fun _ _ l _ => (Complex.re_le_norm _).trans
      ((norm_band_background_le_room A_base i s j l below.1).trans (le_add_of_nonneg_left hx)))
    (fun l hl => (le_add_of_nonneg_right (logPlusNorm_nonneg _)).trans
      ((scale l hl).trans (le_add_of_nonneg_right hB)))
  have ht : displayedTermConst F C γ s j α w.length ≤ D :=
    displayedTermConst_le_request F C γ (List.mem_toFinset.mpr (mem_displayedFactorKeys main.requestedMainLabel)) hw
  have hsum : 0 ≤ X + (X + B) + 1 := by linarith
  have hlog := (bound.trans
    (taylorGrowthBound_le_displayedTermConst F C γ s j α w.length hx hy)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hsum))
  unfold logPlusNorm
  apply (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le (Real.one_le_exp (mul_nonneg hD hsum)) hlog)).trans
  rw [Real.log_exp]
  linarith

/-- At a cutoff, the sum of the background and scale budgets bounds
each input. Terminal labels use the bounded ordinary leaf instead.
Source: 03-separation.tex:174–205 and 04-calculus.tex:288–354,407–429. -/
private theorem displayed_cutoff_generic (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) :
    ∃ K K' : ℝ, 0 ≤ K ∧ 0 ≤ K' ∧
      ∀ (i : ι) (z : ℂ) (p q : ℝ), 0 ≤ p → 0 ≤ q →
        (∀ (sign' : Bool) (j' : Fin m) (α : Space j'.val) (l : Fin m),
          RequestedBackgroundLabel Q sign' j' α l → ∀ word, word ∈ Q.derivatives →
            (A_base.test i).BackgroundDemandAt Q l sign' ⟨j'.castSucc, α⟩ z →
            z ∈ (E_base i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ →
            logPlusNorm (((E_base i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet word z) ≤ p) →
        (∀ (sign' : Bool) (j' l : Fin m), j' ≤ l →
          z ∈ ((A_base.test i).geometry.room sign' j').domain →
            |(((A_base.test i).geometry.determination sign' j').scale l z).re| +
              logPlusNorm (((A_base.test i).geometry.determination sign' j').scale l z) ≤ q) →
        ∀ (sign' : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))),
          (A_base.test i).MainLossDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
            sign' α z →
          word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives →
          z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).lossDomain sign' α →
          logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
            sign' α).jet word z) ≤ K * (p + q) + K' := by
  obtain ⟨K, L, hk, hl, band⟩ :=
    displayed_band_budget F C γ scaleCoeff scaleRep h_src A_base E_base
  obtain ⟨M, _, leaf⟩ :=
    displayedLeafRaw_bounded F C γ scaleCoeff scaleRep h_src ι A_base E_base
  have ref := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  have hk0 := zero_le_one.trans hk
  refine ⟨K, max L M, hk0, hl.trans (le_max_left _ _), ?_⟩
  intro i z p q hp hq raw scale s a w demand hw hz
  obtain ⟨d, α⟩ := a
  by_cases hd : d.val < m
  · obtain ⟨j, rfl⟩ : ∃ j : Fin m, d = j.castSucc := ⟨⟨d.val, hd⟩, Fin.ext rfl⟩
    unfold PacketEvaluation.lossDomain at hz
    rw [dif_pos (show j.castSucc.val < m from j.isLt)] at hz
    apply le_trans _ (add_le_add_right (le_max_left L M) _)
    have below := (A_base.test i).ownerRegion_weaken_subset ref s j .band hz.1
    apply band i s j α w z (p + q) (add_nonneg hp hq)
      (demand.resolve_right fun terminal => (Nat.ne_of_lt j.isLt) terminal.1) (ref.2.2.1 hw) below hz.2
    · intro β l hb v hv huse hvz
      exact (raw s j β l hb v hv huse hvz).trans (le_add_of_nonneg_right hq)
    · exact fun l h => (scale s j l h below.1).trans (le_add_of_nonneg_left hp)
  · obtain rfl : d = Fin.last m := Fin.ext (by have := d.isLt; simp only [Fin.val_last]; omega)
    have h := leaf i s α demand.requestedMainLabel w hw z
      (PacketEvaluation.mem_domain_of_mem_lossDomain (Nat.lt_irrefl m) hz)
    exact h.trans ((le_max_right L M).trans
      (le_add_of_nonneg_left (mul_nonneg hk0 (add_nonneg hp hq))))

/-- Later joins use the same single-band bound. Each remaining factor
is an original background or scale, evaluated at that very point.
Source: 03-separation.tex:187–205 and 04-calculus.tex:315–354,407–429. -/
private theorem displayed_join_generic (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) :
    ∃ K K' : ℝ, 0 ≤ K ∧ 0 ≤ K' ∧
      ∀ (i : ι) (j : Fin m) (z : ℂ) (V : ℝ), JoinFactorsBoundedAt A_base E_base i j z V →
        JoinFactorsBoundedAt
          (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
          (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)) i j z
          (K * V + K') := by
  obtain ⟨K, L, hk, hl, band⟩ :=
    displayed_band_budget F C γ scaleCoeff scaleRep h_src A_base E_base
  have ref := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  refine ⟨K, L, zero_le_one.trans hk, hl, ?_⟩
  intro i j z V h
  have nonneg (s : Bool) (l : Fin m) (hjl : j < l)
      (hz : z ∈ ((A_base.test i).geometry.room s l).domain) : 0 ≤ V :=
    (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)).trans (h.2.2.2 s l l hjl le_rfl hz)
  have copy (s : Bool) (l : Fin m) (hjl : j < l)
      (hz : z ∈ ((A_base.test i).geometry.room s l).domain) : V ≤ K * V + L :=
    (le_mul_of_one_le_left (nonneg s l hjl hz) hk).trans (le_add_of_nonneg_right hl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s l α hjl used w hw hz hd
    have hz := (A_base.test i).weaken_domain_subset ref hz
    have used := PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset ref) used
    apply band i s l α w z V (nonneg s l hjl hz) used
      (ref.2.2.1 hw) (displayed_demand_below F used) hd
    · exact fun β k req v hv => h.2.1 s l β k hjl req v hv hz
    · exact fun k hlk => h.2.2.2 s l k hjl hlk hz
  · intro s l α k hjl req w hw hz used hd
    have hz := (A_base.test i).weaken_domain_subset ref hz
    obtain ⟨v, hv, hs, hb, he, ho, hvz⟩ :=
      PacketTest.backgroundDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset ref) used
    obtain ⟨u, hu, hus, hub, hue⟩ := req
    exact (h.2.1 s l α k hjl ⟨u, ref.2.2.2.1 u hu, hus, hub, hue⟩ w (ref.2.2.1 hw)
      hz ⟨v, ref.2.2.2.1 v hv, hs, hb, he, ho, hvz⟩ hd).trans (copy s l hjl hz)
  · intro s l k hjl w hw hz
    have hz := (A_base.test i).weaken_domain_subset ref hz
    exact (h.2.2.1 s l k hjl w (ref.2.2.1 hw) hz).trans (copy s l hjl hz)
  · intro s l k hjl hlk hz
    have hz := (A_base.test i).weaken_domain_subset ref hz
    exact (h.2.2.2 s l k hjl hlk hz).trans (copy s l hjl hz)

end Hilbert16.FrameMaps
