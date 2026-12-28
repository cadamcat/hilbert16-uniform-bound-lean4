import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Transitions of sum tails

Source: 04-calculus.tex:280–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)

private theorem complexIndependentJet_eqOn {d : ℕ}
    (word : List (ComplexDerivativeSlot d))
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hfg : Set.EqOn f g U) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = complexIndependentJet word g x := by
  induction word generalizing x with
  | nil => exact hfg hx
  | cons slot rest ih =>
    obtain ⟨j, imaginary⟩ := slot
    change fderiv ℝ (complexIndependentJet rest f) x
        (Pi.single j (if imaginary then Complex.I else 1)) =
      fderiv ℝ (complexIndependentJet rest g) x
        (Pi.single j (if imaginary then Complex.I else 1))
    have heq : complexIndependentJet rest f =ᶠ[𝓝 x]
        complexIndependentJet rest g := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    rw [Filter.EventuallyEq.fderiv_eq heq]

private lemma terminal_sum_summand_jet_bound
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {V : PacketAtlas Tag F n b} (hV : V ∈ [T₁.atlas, T₂.atlas])
    (hW : (sumLeafDemand T₁ T₂ R hR).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a))
    {S : PacketRequest m n k b} (L : ∀ a, TailEvalOn S V (E a))
    (sign : Bool) (ν : Space m)
    (hl : (sign, PacketLabel.leaf m ν) ∈ sumCutLabels T₁ T₂ R)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (i : ι) (j : Fin m) (sign' : Bool) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign' j).domain →
        z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
        logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ M := by
  obtain ⟨ρ, hρ, hball, hclosed⟩ :=
    leafRoomRequestSelected_terminal (Vs := [T₁.atlas, T₂.atlas]) hV
      (sumCutLabels T₁ T₂ R) (sumDemand T₁ T₂ R hR) sign ν hl
  let K := Metric.closedBall (germPoint b) (2 * ρ)
  have hK : IsCompact K := isCompact_closedBall (germPoint b) (2 * ρ)
  have hKA : K ⊆ (V.coefficient sign ν).domain := by
    intro x hx
    apply hclosed
    rw [Metric.mem_closedBall] at hx ⊢
    linarith
  obtain ⟨M₀, hM₀⟩ := ordinaryCoefficient_jet_bounded
    (V.coefficient sign ν) hK hKA word
  refine ⟨max 0 (Real.log (max 1 M₀)), le_max_left 0 _, ?_⟩
  intro i j sign' z hzRoom hzDomain
  obtain ⟨U, r, hUopen, hzU, htag, hlocal⟩ :=
    ((L i).raw sign (PacketLabel.leaf m ν)).locally_represented z hzDomain
  have hordinary := (A.test i).room_ordinary_range hzRoom |>.2
  rcases hW with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hWlarger, _⟩
  have hball' := hball (hWlarger hordinary)
  have hKval : (A.test i).ordinary.value z ∈ K := Metric.ball_subset_closedBall hball'
  have hinputK : ordinaryProjection ((A.test i).input z) ∈ K := by
    rw [ordinaryProjection_test_input]
    exact hKval
  have hinputCoeff : ordinaryProjection ((A.test i).input z) ∈
      (V.coefficient sign ν).domain := hKA hinputK
  have hinputRaw : (A.test i).input z ∈ (V.raw sign (PacketLabel.leaf m ν)).domain r :=
    (hlocal z ⟨hzU, hzDomain⟩).1
  let O := (V.raw sign (PacketLabel.leaf m ν)).domain r ∩
    ordinaryProjection ⁻¹' (V.coefficient sign ν).domain
  have hOopen : IsOpen O := IsOpen.inter
    ((V.raw sign (PacketLabel.leaf m ν)).domain_open r)
    ((V.coefficient sign ν).domain_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hinputO : (A.test i).input z ∈ O := ⟨hinputRaw, hinputCoeff⟩
  have heq : (V.raw sign (PacketLabel.leaf m ν)).value r =ᶠ[𝓝 ((A.test i).input z)]
      fun x => (V.coefficient sign ν).value (ordinaryProjection x) := by
    apply Filter.eventually_of_mem (hOopen.mem_nhds hinputO)
    intro x hx
    exact V.terminal_identity sign ν r x hx.1 hx.2
  have hjetEq := (complexIndependentJet_eventuallyEq heq word).self_of_nhds
  rw [(hlocal z ⟨hzU, hzDomain⟩).2 word, hjetEq]
  have hnorm := hM₀ ((A.test i).input z) hinputK
  have hle : max 1 ‖complexIndependentJet word
      (fun x => (V.coefficient sign ν).value (ordinaryProjection x)) ((A.test i).input z)‖ ≤
      max 1 M₀ := max_le_max le_rfl hnorm
  have hpos : 0 < max 1 ‖complexIndependentJet word
      (fun x => (V.coefficient sign ν).value (ordinaryProjection x)) ((A.test i).input z)‖ :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  unfold logPlusNorm
  exact le_trans (Real.log_le_log hpos hle) (le_max_right 0 _)

private def sumTransitionNeed (R : PacketRequest m n k b) (K : ℝ) : ℝ :=
  2 * (|T₁.growth (summandRequest T₁.atlas T₂.atlas R) K| +
    |T₂.growth (summandRequest T₁.atlas T₂.atlas R) K| + 1) / (1 / 4 : ℝ)

private theorem sumTransitionNeed_raiseSideWeight (R : PacketRequest m n k b) (W K : ℝ) :
    sumTransitionNeed T₁ T₂ (R.raiseSideWeight W) K = sumTransitionNeed T₁ T₂ R K := by
  unfold sumTransitionNeed
  have hreq := (summandSpec (p := p) (π := π) T₁.atlas T₂.atlas).raiseSideWeight R W
  rw [hreq, T₁.growth_raiseSideWeight _ W K, T₂.growth_raiseSideWeight _ W K]

private theorem summandRequest_sameShape_of_ceiling (V₁ V₂ : PacketAtlas Tag F n b) {R R' : PacketRequest m n k b}
    (h : R.SameBeforeCeiling R') : (summandRequest V₁ V₂ R).SameGrowthShape (summandRequest V₁ V₂ R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem sumTransitionNeed_beforeCeiling : NeedBeforeCeiling (sumTransitionNeed T₁ T₂) := by
  intro R R' h K
  unfold sumTransitionNeed
  have shape := summandRequest_sameShape_of_ceiling T₁.atlas T₂.atlas h
  rw [T₁.growth_sameShape _ _ shape K, T₂.growth_sameShape _ _ shape K]

private theorem weighted_child_jet_norm_le_of_bound
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (t : TransitionRequest m) (c : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    {η Kw Kc : ℝ} (hKw : 0 ≤ Kw) (hKc : 0 ≤ Kc)
    (hscale : 0 ≤ ((T.geometry.determination t.sign t.band).scale t.band z).re)
    (hmargin : t.budget + 2 * η ≤ c)
    (hweight : ∀ qp ∈ wordSplits word,
      ‖transitionWeightJet E t.sign t.band c qp.1 z‖ ≤
        Kw * Real.exp (-(c - η) *
          ((T.geometry.determination t.sign t.band).scale t.band z).re))
    (child : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (hchild : ∀ qp ∈ wordSplits word,
      ‖child qp.2‖ ≤ Kc * Real.exp (η *
        ((T.geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖((wordSplits word).map fun qp => transitionWeightJet E t.sign t.band c qp.1 z *
      child qp.2).sum‖ ≤
      ((2 : ℝ) ^ word.length * Kw * Kc) *
        Real.exp (-t.budget *
          ((T.geometry.determination t.sign t.band).scale t.band z).re) := by
  let S := ((T.geometry.determination t.sign t.band).scale t.band z).re
  have hterm : ∀ qp ∈ wordSplits word,
      ‖transitionWeightJet E t.sign t.band c qp.1 z * child qp.2‖ ≤
        Kw * Kc * Real.exp (-t.budget * S) := by
    intro qp hqp
    rw [norm_mul]
    calc
      _ ≤ (Kw * Real.exp (-(c - η) * S)) * (Kc * Real.exp (η * S)) :=
        mul_le_mul (hweight qp hqp) (hchild qp hqp) (norm_nonneg _)
          (mul_nonneg hKw (Real.exp_nonneg _))
      _ = Kw * Kc * Real.exp ((-c + 2 * η) * S) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Kw * Kc * Real.exp (-t.budget * S) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) hscale)) (mul_nonneg hKw hKc)
  refine (norm_list_sum_le_map _ _).trans ?_
  have h := list_sum_le_length_mul
    ((wordSplits word).map fun qp =>
      ‖transitionWeightJet E t.sign t.band c qp.1 z * child qp.2‖)
    (Kw * Kc * Real.exp (-t.budget * S)) (by
      intro x hx
      obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hx
      exact hterm qp hqp)
  simpa only [List.length_map, wordSplits_card, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    using h

private lemma outputSourceTerm_mem_summandTruncation
    (V₁ V₂ : PacketAtlas Tag F n b) (t : TransitionRequest m) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
      t.sign t.band t.prefixValues t.budget).terms)
    (hchild : a ∈ V₁.tree.children t.sign t.band t.prefixValues) :
    a ∈ (sourcePrefixTruncation V₁.tree t.sign t.band t.prefixValues
      (summandBudget t.budget)).terms := by
  have hout := ((sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
    t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha
  have hcutOut : (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
      t.sign t.band t.prefixValues t.budget).cutoff = summandBudget t.budget := by
    simp [sourcePrefixTruncation, summandBudget]
  rw [(sourcePrefixTruncation V₁.tree t.sign t.band t.prefixValues
    (summandBudget t.budget)).exact_terms]
  refine ⟨hchild, ?_⟩
  rw [hcutOut] at hout
  exact lt_trans hout.2
    (sourcePrefixTruncation V₁.tree t.sign t.band t.prefixValues
      (summandBudget t.budget)).deeper

private lemma summandTruncation_mem_sumSourceChildren
    (V₁ V₂ V : PacketAtlas Tag F n b) (t : TransitionRequest m) {a : ℝ}
    (hV : V = V₁ ∨ V = V₂)
    (hchild : a ∈ V.tree.children t.sign t.band t.prefixValues)
    (ha : a ∈ (sourcePrefixTruncation V.tree t.sign t.band t.prefixValues
      (summandBudget t.budget)).terms) :
    a ∈ sumSourceChildren V₁ V₂ t := by
  have hterms := ((sourcePrefixTruncation V.tree t.sign t.band t.prefixValues
    (summandBudget t.budget)).exact_terms a).mp ha
  rcases hV with hV | hV
  · rw [hV] at hchild hterms
    have hcut : (sourcePrefixTruncation V₁.tree t.sign t.band t.prefixValues
        (summandBudget t.budget)).cutoff = summandBudget t.budget + 1 := by
      have hκ : 0 ≤ summandBudget t.budget := by
        dsimp [summandBudget]
        positivity
      simp [sourcePrefixTruncation, hκ]
    rw [sumSourceChildren]
    rw [(sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree) t.sign t.band
      t.prefixValues (summandBudget t.budget)).exact_terms]
    refine ⟨?_, ?_⟩
    · simpa [addPacketTrees, unionTreeChildren] using Or.inl hchild
    · have hcutAdd : (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
          t.sign t.band t.prefixValues (summandBudget t.budget)).cutoff =
          summandBudget t.budget + 1 := by
        have hκ : 0 ≤ summandBudget t.budget := by
          dsimp [summandBudget]
          positivity
        simp [sourcePrefixTruncation, hκ]
      rw [hcut] at hterms
      rw [hcutAdd]
      exact hterms.2
  · rw [hV] at hchild hterms
    have hcut : (sourcePrefixTruncation V₂.tree t.sign t.band t.prefixValues
        (summandBudget t.budget)).cutoff = summandBudget t.budget + 1 := by
      have hκ : 0 ≤ summandBudget t.budget := by
        dsimp [summandBudget]
        positivity
      simp [sourcePrefixTruncation, hκ]
    rw [sumSourceChildren]
    rw [(sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree) t.sign t.band
      t.prefixValues (summandBudget t.budget)).exact_terms]
    refine ⟨?_, ?_⟩
    · simpa [addPacketTrees, unionTreeChildren] using Or.inr hchild
    · have hcutAdd : (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
          t.sign t.band t.prefixValues (summandBudget t.budget)).cutoff =
          summandBudget t.budget + 1 := by
        have hκ : 0 ≤ summandBudget t.budget := by
          dsimp [summandBudget]
          positivity
        simp [sourcePrefixTruncation, hκ]
      rw [hcut] at hterms
      rw [hcutAdd]
      exact hterms.2

private lemma summandExtra_term_large
    (V₁ V₂ V : PacketAtlas Tag F n b) (t : TransitionRequest m) {a : ℝ}
    (hV : V = V₁ ∨ V = V₂)
    (hchild : a ∈ V.tree.children t.sign t.band t.prefixValues)
    (ha : a ∈ (sourcePrefixTruncation V.tree t.sign t.band t.prefixValues
      (summandBudget t.budget)).terms)
    (hnot : a ∉ (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
      t.sign t.band t.prefixValues t.budget).terms) :
    t.budget + 1 ≤ a := by
  have hterms := ((sourcePrefixTruncation V.tree t.sign t.band t.prefixValues
    (summandBudget t.budget)).exact_terms a).mp ha
  obtain hV | hV := hV
  · rw [hV] at hchild hterms
    have hchildSum : a ∈ (addPacketTrees V₁.tree V₂.tree).children
        t.sign t.band t.prefixValues := by
      simpa [addPacketTrees, unionTreeChildren] using Or.inl hchild
    have hcutOut : (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
        t.sign t.band t.prefixValues t.budget).cutoff = summandBudget t.budget := by
      simp [sourcePrefixTruncation, summandBudget]
    have hnotlt : ¬ a < summandBudget t.budget := by
      intro hlt
      apply hnot
      rw [(sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree) t.sign t.band
        t.prefixValues t.budget).exact_terms]
      exact ⟨hchildSum, hcutOut ▸ hlt⟩
    have hlarge : summandBudget t.budget ≤ a := le_of_not_gt hnotlt
    dsimp [summandBudget] at hlarge
    have hM : t.budget ≤ max 0 t.budget := le_max_right _ _
    linarith
  · rw [hV] at hchild hterms
    have hchildSum : a ∈ (addPacketTrees V₁.tree V₂.tree).children
        t.sign t.band t.prefixValues := by
      simpa [addPacketTrees, unionTreeChildren] using Or.inr hchild
    have hcutOut : (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
        t.sign t.band t.prefixValues t.budget).cutoff = summandBudget t.budget := by
      simp [sourcePrefixTruncation, summandBudget]
    have hnotlt : ¬ a < summandBudget t.budget := by
      intro hlt
      apply hnot
      rw [(sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree) t.sign t.band
        t.prefixValues t.budget).exact_terms]
      exact ⟨hchildSum, hcutOut ▸ hlt⟩
    have hlarge : summandBudget t.budget ≤ a := le_of_not_gt hnotlt
    dsimp [summandBudget] at hlarge
    have hM : t.budget ≤ max 0 t.budget := le_max_right _ _
    linarith

private lemma outputTerm_mem_sumSourceChildren
    (V₁ V₂ : PacketAtlas Tag F n b) (t : TransitionRequest m) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
      t.sign t.band t.prefixValues t.budget).terms) :
    a ∈ sumSourceChildren V₁ V₂ t := by
  have hterm := ((sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
    t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha
  have hcutOut : (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
      t.sign t.band t.prefixValues t.budget).cutoff = max 0 t.budget + 1 := rfl
  rw [hcutOut] at hterm
  have hcut : max 0 (summandBudget t.budget) + 1 = max 0 t.budget + 2 := by
    dsimp [summandBudget]
    have hnonneg : 0 ≤ max 0 t.budget + 1 := by positivity
    rw [max_eq_right hnonneg]
    ring
  change a ∈ (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
    t.sign t.band t.prefixValues (summandBudget t.budget)).terms
  rw [(sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree)
    t.sign t.band t.prefixValues (summandBudget t.budget)).exact_terms]
  refine ⟨hterm.1, ?_⟩
  change a < max 0 (summandBudget t.budget) + 1
  rw [hcut]
  linarith

private lemma sumSourceChildUse_mem (V₁ V₂ : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {a : ℝ} (ha : a ∈ sumSourceChildren V₁ V₂ t) :
    (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
      (summandRequest V₁ V₂ R).domainUses := by
  apply List.mem_append_right
  simp only [summandChildUses, List.mem_flatMap, List.mem_map]
  exact ⟨t, ht, a, Finset.mem_toList.mpr ha, rfl⟩

private lemma sumChild_fringe_domain
    {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V₁ V₂ V : PacketAtlas Tag F n b) (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} {E : PacketEvaluation C T}
    (L : TailEvalOn (tailRequested p π (summandRequest V₁ V₂ R)) V E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) {a : ℝ}
    (ha : a ∈ sumSourceChildren V₁ V₂ t) (z : ℂ)
    (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (covered : ∀ sg label, T.MainDemandAt (tailRequested p π (summandRequest V₁ V₂ R))
      sg label z → z ∈ L.domain sg label) :
    z ∈ L.domain t.sign (PacketLabel.child t.band t.prefixValues a) := by
  let u : PacketDomainUse m :=
    ⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩
  have hu : u ∈ (tailRequested p π (summandRequest V₁ V₂ R)).domainUses :=
    sumSourceChildUse_mem V₁ V₂ R t ht ha
  have hguard : u.owner.val + 1 = u.label.1.val ∧ u.region = PacketRegion.fringe := by
    exact ⟨rfl, rfl⟩
  exact covered _ _ (Or.inr ⟨u, hu, rfl, rfl, rfl, Or.inr (Or.inl hguard), hz⟩)

private lemma sumSourceChild_mem_cut
    (V₁ V₂ : PacketAtlas Tag F n b) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) {a : ℝ}
    (ha : a ∈ sumSourceChildren V₁ V₂ t) :
    (t.sign, PacketLabel.child t.band t.prefixValues a) ∈
      R.labels ∪ summandChildLabels V₁ V₂ R := by
  simp only [Finset.mem_union]
  right
  simp only [summandChildLabels, List.mem_toFinset]
  refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
  simp only [List.mem_map]
  exact ⟨a, Finset.mem_toList.mpr ha, rfl⟩

private lemma packetChild_eq_leaf_of_last {j : Fin m} {α : Space j.val} {a : ℝ}
    (hlast : j.val + 1 = m) :
    PacketLabel.child j α a = PacketLabel.leaf m
      (Fin.snoc α a ∘ Fin.cast hlast.symm) := by
  obtain ⟨jv, hjv⟩ := j
  simp only [Fin.mk_val] at hlast
  subst m
  rfl

private lemma summandTransitionTerm_mem_sumSourceChildren
    (V₁ V₂ V : PacketAtlas Tag F n b) (t : TransitionRequest m)
    (hV : V = V₁ ∨ V = V₂)
    (P : PrefixTruncation V.tree t.sign t.band t.prefixValues (summandBudget t.budget))
    (hterms : ∀ a, a ∈ P.terms → a < max 0 (summandBudget t.budget) + 1)
    {a : ℝ} (ha : a ∈ P.terms) :
    a ∈ sumSourceChildren V₁ V₂ t := by
  have hchild := (P.exact_terms a).mp ha
  have hsource : a ∈ (sourcePrefixTruncation V.tree t.sign t.band t.prefixValues
      (summandBudget t.budget)).terms := by
    rw [(sourcePrefixTruncation V.tree t.sign t.band t.prefixValues
      (summandBudget t.budget)).exact_terms]
    refine ⟨hchild.1, ?_⟩
    have hcut : (sourcePrefixTruncation V.tree t.sign t.band t.prefixValues
        (summandBudget t.budget)).cutoff = max 0 (summandBudget t.budget) + 1 := rfl
    simpa [hcut] using hterms a ha
  exact summandTruncation_mem_sumSourceChildren V₁ V₂ V t hV hchild.1 hsource

private lemma tailEval_lifts_agree
    {C : PacketCore Tag F n b} {V₁ V₂ : PacketAtlas Tag F n b}
    {S₁ S₂ : PacketRequest m n k b}
    {W : PacketRequest m n k b} {T : PacketTest F n b W} {E : PacketEvaluation C T}
    (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (sign : Bool) (α : PacketLabel m) :
    (L₁.raw sign α).lift = (L₂.raw sign α).lift := by
  obtain ⟨j, ν⟩ := α
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · exact (L₁.lift sign j' ν).trans (L₂.lift sign j' ν).symm
  · exact (L₁.terminal_lift sign ν).trans (L₂.terminal_lift sign ν).symm

private lemma liftedFunction_domain_cast {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (h : f = g) (r : g.Representative) :
    f.domain (h.symm ▸ r) = g.domain r := by
  cases h
  rfl

private lemma liftedFunction_tag_cast {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (h : f = g) (r : g.Representative) :
    f.tag (h.symm ▸ r) = g.tag r := by
  cases h
  rfl

private lemma liftedFunction_value_cast {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (h : f = g) (r : g.Representative)
    (x : ComplexSpace d) :
    f.value (h.symm ▸ r) x = g.value r x := by
  cases h
  rfl

private lemma rateThreshold_ready_of_comparisons_subset {P : FreePath F}
    {H H' : RateThreshold m}
    (hsub : H'.comparisons ⊆ H.comparisons) {u : ℝ}
    (hready : H.Ready P u) : H'.Ready P u := by
  intro e he
  exact hready e (hsub he)

private lemma subtypeSum_eq_sum {α β : Type} [AddCommMonoid β] (s : Finset α)
    (f : {x // x ∈ s} → β) (g : α → β) (h : ∀ x, f x = g x.val) :
    (∑ x : {x // x ∈ s}, f x) = ∑ a ∈ s, g a := by
  rw [Finset.univ_eq_attach]
  calc
    _ = ∑ x ∈ s.attach, g x.val := Finset.sum_congr rfl fun x _ => h x
    _ = ∑ a ∈ s, g a := Finset.sum_attach s g

private lemma list_mem_le_sum {L : List ℝ} {x : ℝ}
    (hmem : x ∈ L) (hnonneg : ∀ y ∈ L, 0 ≤ y) : x ≤ L.sum := by
  induction L with
  | nil => simp at hmem
  | cons a L ih =>
    simp only [List.mem_cons] at hmem
    simp only [List.sum_cons]
    rcases hmem with rfl | hmem
    · exact le_add_of_nonneg_right (List.sum_nonneg fun y hy => hnonneg y (List.mem_cons_of_mem _ hy))
    · exact (ih hmem (fun y hy => hnonneg y (List.mem_cons_of_mem _ hy))).trans
        (le_add_of_nonneg_left (hnonneg a List.mem_cons_self))

private lemma sum_local_weight_jet {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    (sign : Bool) (band : Fin m) (c : ℝ) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign band).domain)
    (rate : (C.logarithm sign band band).Representative)
    (htag : (C.logarithm sign band band).tag rate = E.lift sign band)
    (hin : T.input z ∈ (C.logarithm sign band band).domain rate)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
        (fun x => Complex.exp (-(c : ℂ) * Complex.exp
          ((C.logarithm sign band band).value rate x))) (T.input z) =
      transitionWeightJet E sign band c word z := by
  obtain ⟨W, room, hWopen, hzW, hroomTag, hcoverage⟩ :=
    bandMonomial_local_coverage E sign band 0 z hz
  have hroomInput : T.input z ∈ room.domain := hcoverage z ⟨hzW, hz⟩
  have hlogRoomTag : (C.logarithm sign band band).tag (room.logarithm band) = E.lift sign band :=
    (room.logarithm_lift band).trans hroomTag
  have hlogTag : (C.logarithm sign band band).tag rate =
      (C.logarithm sign band band).tag (room.logarithm band) := htag.trans hlogRoomTag.symm
  let U := (C.logarithm sign band band).domain rate ∩ room.domain
  have hUopen : IsOpen U :=
    (C.logarithm sign band band).domain_open rate |>.inter room.domain_open
  have hinputU : T.input z ∈ U := ⟨hin, hroomInput⟩
  have hlogEq : Set.EqOn ((C.logarithm sign band band).value rate)
      ((C.logarithm sign band band).value (room.logarithm band)) U := by
    intro x hx
    exact (C.logarithm sign band band).overlap rate (room.logarithm band) hlogTag
      ⟨hx.1, ((room.mem_domain x).mp hx.2).1 band⟩
  have hweightEq : Set.EqOn
      (fun x => Complex.exp (-(c : ℂ) * Complex.exp
        ((C.logarithm sign band band).value rate x)))
      (fun x => Complex.exp (-(c : ℂ) * room.scaleValue band x)) U := by
    intro x hx
    change Complex.exp (-(c : ℂ) * Complex.exp
        ((C.logarithm sign band band).value rate x)) =
      Complex.exp (-(c : ℂ) * Complex.exp
        ((C.logarithm sign band band).value (room.logarithm band) x))
    rw [hlogEq (x := x) hx]
  calc
    _ = complexIndependentJet word
        (fun x => Complex.exp (-(c : ℂ) * room.scaleValue band x)) (T.input z) :=
      complexIndependentJet_eqOn word hUopen hweightEq hinputU
    _ = transitionWeightJet E sign band c word z :=
      transitionWeightJet_eq_complexIndependentJet E sign band c word hz room hroomInput hroomTag

private lemma sum_norm_le_exp_of_logPlusNorm {w : ℂ} {M : ℝ}
    (h : logPlusNorm w ≤ M) : ‖w‖ ≤ Real.exp M := by
  have hpos : 0 < max (1 : ℝ) ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc
    ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖w‖)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp M := Real.exp_le_exp.mpr h

/- Proof sketch (04-calculus.tex:280–313, "sums are simpler"). Constants:
`G := |T₁.growth (summandRequest … R) K| + |T₂.growth (summandRequest … R) K|`, `η := 1/4`,
`need R K := 2 * (G + 1) / η` (invariant by `growth_raiseSideWeight`,
`SummandSpec.raiseSideWeight`). Output truncation at `t` (band `j`, prefix `μ`, budget `M`):
`sourcePrefixTruncation (addPacketTrees …) t.sign j μ M` (cutoff `κ = max 0 M + 1`; the sum tree by
`sumAtlas_spec`), so `truncation_terms` holds. The summand transitions `TB_i.transition` at
`⟨t.sign, j, μ, summandBudget M⟩` (in the summand request) have cutoffs `> κ`, hence retain every
summand child below `κ`, and retain only children in `sumSourceChildren` (`truncation_terms`),
whose labels and fringe uses are requested. Sum children are `liftedAdd` of summand children
(absent summand children vanish, `absent_raw`). Remainder: `r₁ + r₂` (each `≤ K e^{-(M+1) Re Z}`,
`Re Z > 0`) plus the retained summand children `a ≥ κ ≥ M + 1`, bounded by
`weighted_child_jet_norm_le` with `transitionWeightJet_family_small_loss` and the child growth on
the fringe from `hG_i` and `next_phase_growth_at_margin` (`B.toUniformPacketBounds`, side weight
via `hside` and `hW`). Threshold: the summand thresholds, `B.threshold` and the margin and
weight-loss thresholds.
Terminal children (last band, `t.band.val + 1 = m`, children `⟨Fin.last m, Fin.snoc μ a⟩`):
`TailLabelGrowth` and `next_phase_growth_at_margin` do not reach them; their jets are bounded
by a constant instead. The child labels are in the concrete
`summandRequest … R`, hence in `sumCutLabels T₁ T₂ R`,
so `leafRoomRequestSelected_terminal` (with `T₁.atlas` or `T₂.atlas`) gives
`ρ > 0` with `(sumLeafDemand … R hR).ordinary.larger ⊆ ball (germPoint b) (2ρ)` and
`closedBall (germPoint b) (3ρ)` inside the coefficient domain. By `hW` (last conjunct of
`Refines`) and `PacketTest.full_ordinary_range`, the ordinary part of every test input lies in
the compact `closedBall (germPoint b) (2ρ)`; there the leaf raw is its coefficient
(`PacketAtlas.terminal_identity`), so `ordinaryCoefficient_jet_bounded`
(PacketCalculus/Pending/OrdinaryCoefficientJetBound.lean:114) bounds its jets for the finitely
many words of `W.derivatives` (as `leaf_bound_step`, Pending/BackgroundLabelBounds.lean:354–421).
A constant `M` is `≤ η Re Z_j + M` on the fringe, so the terminal children enter the same
estimate. -/
/-- The transitions of a sum tail from the summand transitions one budget deeper; the
summand children above the output cutoff are paid by the extra depth, their growth on the
owning fringe by the side weight `need`; terminal children are bounded on the ordinary room
cut into the summands' coefficient domains. Source: 04-calculus.tex:157–158,280–313. -/
theorem sumTransitions_canonical_backstep :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      (NeedBeforeCeiling need ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L₁ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas (E a))
        (L₂ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas (E a))
        (Ls : ∀ a, TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) (E a)),
        (∀ a, SumEvalSpec (L₁ a) (L₂ a) (Ls a)) →
        TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A E B L₁ →
        TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A E B L₂ →
        ∀ K : ℝ, PacketLabelGrowth A E (sumLeafDemand T₁ T₂ R hR) K →
          TailLabelGrowth (summandRequest T₁.atlas T₂.atlas R) (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A L₁
            (T₁.growth (summandRequest T₁.atlas T₂.atlas R) K) →
          TailLabelGrowth (summandRequest T₁.atlas T₂.atlas R) (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A L₂
            (T₂.growth (summandRequest T₁.atlas T₂.atlas R) K) →
          need R K ≤ R.minimumSideWeight →
          (sumLeafDemand T₁ T₂ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p π R).transitions,
              { tr : TailTransitionOn (tailRequested p π R)
                  (sumAtlas T₁.atlas T₂.atlas) A E Ls t H K' //
                tr.truncation = sourcePrefixTruncation (sumAtlas T₁.atlas T₂.atlas).tree
                  t.sign t.band t.prefixValues t.budget })) := by
  refine ⟨sumTransitionNeed T₁ T₂, sumTransitionNeed_raiseSideWeight T₁ T₂, ?_, sumTransitionNeed_beforeCeiling T₁ T₂, ?_⟩
  · intro R c hc K
    have shape : (summandRequest T₁.atlas T₂.atlas (R.withBackstep c hc)).SameGrowthShape
        (summandRequest T₁.atlas T₂.atlas R) := ⟨rfl, rfl, rfl, rfl⟩
    unfold sumTransitionNeed
    rw [T₁.growth_sameShape _ _ shape K, T₂.growth_sameShape _ _ shape K]
  intro R hR W ι A E B L₁ L₂ Ls hSum TB₁ TB₂ K hK hG₁ hG₂ hneed hW
  classical
  let G₁ := T₁.growth (summandRequest T₁.atlas T₂.atlas R) K
  let G₂ := T₂.growth (summandRequest T₁.atlas T₂.atlas R) K
  rcases hG₁ with ⟨HG₁, hHG₁, hg₁⟩
  rcases hG₂ with ⟨HG₂, hHG₂, hg₂⟩
  rcases hK with ⟨HK, hHK, hk⟩
  have hRtoLeaf :=
    (tailRequested_refines p π R).trans
      ((sumDemand_refines T₁ T₂ R hR).trans (sumDemand_refines_leaf T₁ T₂ R hR))
  have hLeafToW : (sumLeafDemand T₁ T₂ R hR).minimumSideWeight ≤ W.minimumSideWeight :=
    hW.2.2.2.2.1
  have hneedW : sumTransitionNeed T₁ T₂ R K ≤ W.minimumSideWeight :=
    hneed.trans (hRtoLeaf.2.2.2.2.1.trans hLeafToW)
  have hneed₁ : 2 * (|G₁| + 1) / (1 / 4 : ℝ) ≤ W.minimumSideWeight := by
    have hsmall : 2 * (|G₁| + 1) / (1 / 4 : ℝ) ≤ sumTransitionNeed T₁ T₂ R K := by
      dsimp [sumTransitionNeed, G₁, G₂]
      have hnonneg : 0 ≤ |T₂.growth (summandRequest T₁.atlas T₂.atlas R) K| := abs_nonneg _
      norm_num
      nlinarith
    exact hsmall.trans hneedW
  have hneed₂ : 2 * (|G₂| + 1) / (1 / 4 : ℝ) ≤ W.minimumSideWeight := by
    have hsmall : 2 * (|G₂| + 1) / (1 / 4 : ℝ) ≤ sumTransitionNeed T₁ T₂ R K := by
      dsimp [sumTransitionNeed, G₁, G₂]
      have hnonneg : 0 ≤ |T₁.growth (summandRequest T₁.atlas T₂.atlas R) K| := abs_nonneg _
      norm_num
      nlinarith
    exact hsmall.trans hneedW
  obtain ⟨Hphase₁, hphaseExpr₁, hphase₁⟩ :=
    Hilbert16.PacketCalculus.SourceAlgebra.next_phase_growth_at_margin
      B.toUniformPacketBounds |G₁| (abs_nonneg G₁) (1 / 4 : ℝ) (by norm_num) hneed₁
  obtain ⟨Hphase₂, hphaseExpr₂, hphase₂⟩ :=
    Hilbert16.PacketCalculus.SourceAlgebra.next_phase_growth_at_margin
      B.toUniformPacketBounds |G₂| (abs_nonneg G₂) (1 / 4 : ℝ) (by norm_num) hneed₂
  obtain ⟨Bw, hBw, hweight⟩ :=
    Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_family_small_loss
      B (1 / 4 : ℝ) (by norm_num)
  let Hweight := Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 4 : ℝ)
  let Htrans := TB₁.transitionThreshold.comparisons ++ TB₂.transitionThreshold.comparisons
  let Hgrowth := HG₁.comparisons ++ HG₂.comparisons
  let Hphase := Hphase₁.comparisons ++ Hphase₂.comparisons
  let Hprefix := ((Htrans ++ B.threshold.comparisons) ++ Hgrowth) ++ Hphase
  let H : RateThreshold m := ⟨Hprefix ++ Hweight.comparisons⟩
  have hHexpr : ∀ e ∈ H.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ Hprefix ++ Hweight.comparisons at he
    rcases List.mem_append.mp he with hp | hw
    · rcases List.mem_append.mp hp with hp | hphase'
      · rcases List.mem_append.mp hp with hbase | hgrowth'
        · rcases List.mem_append.mp hbase with htrans | hb
          · rcases List.mem_append.mp htrans with ht₁ | ht₂
            · exact TB₁.transitionThreshold_expressions e ht₁
            · exact TB₂.transitionThreshold_expressions e ht₂
          · exact B.threshold_expressions e hb
        · rcases List.mem_append.mp hgrowth' with hg₁' | hg₂'
          · exact hHG₁ e hg₁'
          · exact hHG₂ e hg₂'
      · rcases List.mem_append.mp hphase' with h₁ | h₂
        · exact hphaseExpr₁ e h₁
        · exact hphaseExpr₂ e h₂
    · exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold_expressions
        A (1 / 4 : ℝ) e hw
  have hTB₁sub : TB₁.transitionThreshold.comparisons ⊆ H.comparisons := by
    intro e he
    change e ∈ Hprefix ++ Hweight.comparisons
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ he))))
  have hTB₂sub : TB₂.transitionThreshold.comparisons ⊆ H.comparisons := by
    intro e he
    change e ∈ Hprefix ++ Hweight.comparisons
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ he))))
  have hBsub : B.threshold.comparisons ⊆ H.comparisons := by
    intro e he
    change e ∈ Hprefix ++ Hweight.comparisons
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ he)))
  have hG₁sub : HG₁.comparisons ⊆ H.comparisons := by
    intro e he
    change e ∈ Hprefix ++ Hweight.comparisons
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ he)))
  have hG₂sub : HG₂.comparisons ⊆ H.comparisons := by
    intro e he
    change e ∈ Hprefix ++ Hweight.comparisons
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ he)))
  have hPhase₁sub : Hphase₁.comparisons ⊆ H.comparisons := by
    intro e he
    change e ∈ Hprefix ++ Hweight.comparisons
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ he))
  have hPhase₂sub : Hphase₂.comparisons ⊆ H.comparisons := by
    intro e he
    change e ∈ Hprefix ++ Hweight.comparisons
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ he))
  have hWeightSub : Hweight.comparisons ⊆ H.comparisons := by
    intro e he
    change e ∈ Hprefix ++ Hweight.comparisons
    exact List.mem_append_right _ he
  have hRtoW := hRtoLeaf.trans hW
  have hV₁ : T₁.atlas ∈ [T₁.atlas, T₂.atlas] := by simp
  have hV₂ : T₂.atlas ∈ [T₁.atlas, T₂.atlas] := by simp
  let Itrans : Type := {u : TransitionRequest m // u ∈ R.transitions.toFinset}
  let ItransFinset : Finset Itrans := R.transitions.toFinset.attach
  let Iword : Type := {w : List (ComplexDerivativeSlot (n + k)) // w ∈ W.derivatives}
  let IwordFinset : Finset Iword := W.derivatives.attach
  let Ichild : Itrans → Type := fun u =>
    {a : ℝ // a ∈ sumSourceChildren T₁.atlas T₂.atlas (u.val : TransitionRequest m)}
  have hterminalWitness₁ : ∀ (u : Itrans) (a : Ichild u)
      (v : List (ComplexDerivativeSlot (n + k)))
      (hlast : (u.val : TransitionRequest m).band.val + 1 = m),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : ι) (j : Fin m) (sign' : Bool) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign' j).domain →
        z ∈ (L₁ i).domain (u.val : TransitionRequest m).sign
          (PacketLabel.leaf m (Fin.snoc (u.val : TransitionRequest m).prefixValues a.val ∘ Fin.cast hlast.symm)) →
        logPlusNorm (((L₁ i).raw (u.val : TransitionRequest m).sign
          (PacketLabel.leaf m (Fin.snoc (u.val : TransitionRequest m).prefixValues a.val ∘ Fin.cast hlast.symm))).jet v z) ≤ M := by
    intro u a v hlast
    have hu : u.val ∈ R.transitions := List.mem_toFinset.mp u.property
    let ut : TransitionRequest m := u.val
    have hchildLabel := packetChild_eq_leaf_of_last
      (j := ut.band) (α := ut.prefixValues) (a := a.val) hlast
    have hleaf : (ut.sign, PacketLabel.leaf m
        (Fin.snoc ut.prefixValues a.val ∘ Fin.cast hlast.symm)) ∈
        sumCutLabels T₁ T₂ R := by
      rw [← hchildLabel]
      exact sumSourceChild_mem_cut T₁.atlas T₂.atlas R ut hu a.property
    exact terminal_sum_summand_jet_bound T₁ T₂ hR hV₁ hW A E L₁ ut.sign
      (Fin.snoc ut.prefixValues a.val ∘ Fin.cast hlast.symm) hleaf v
  have hterminalWitness₂ : ∀ (u : Itrans) (a : Ichild u)
      (v : List (ComplexDerivativeSlot (n + k)))
      (hlast : (u.val : TransitionRequest m).band.val + 1 = m),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : ι) (j : Fin m) (sign' : Bool) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign' j).domain →
        z ∈ (L₂ i).domain (u.val : TransitionRequest m).sign
          (PacketLabel.leaf m (Fin.snoc (u.val : TransitionRequest m).prefixValues a.val ∘ Fin.cast hlast.symm)) →
        logPlusNorm (((L₂ i).raw (u.val : TransitionRequest m).sign
          (PacketLabel.leaf m (Fin.snoc (u.val : TransitionRequest m).prefixValues a.val ∘ Fin.cast hlast.symm))).jet v z) ≤ M := by
    intro u a v hlast
    have hu : u.val ∈ R.transitions := List.mem_toFinset.mp u.property
    let ut : TransitionRequest m := u.val
    have hchildLabel := packetChild_eq_leaf_of_last
      (j := ut.band) (α := ut.prefixValues) (a := a.val) hlast
    have hleaf : (ut.sign, PacketLabel.leaf m
        (Fin.snoc ut.prefixValues a.val ∘ Fin.cast hlast.symm)) ∈
        sumCutLabels T₁ T₂ R := by
      rw [← hchildLabel]
      exact sumSourceChild_mem_cut T₁.atlas T₂.atlas R ut hu a.property
    exact terminal_sum_summand_jet_bound T₁ T₂ hR hV₂ hW A E L₂ ut.sign
      (Fin.snoc ut.prefixValues a.val ∘ Fin.cast hlast.symm) hleaf v
  let terminalM₁ (u : Itrans) (a : Ichild u)
      (v : List (ComplexDerivativeSlot (n + k)))
      (hlast : (u.val : TransitionRequest m).band.val + 1 = m) : ℝ :=
    Classical.choose (hterminalWitness₁ u a v hlast)
  let terminalM₂ (u : Itrans) (a : Ichild u)
      (v : List (ComplexDerivativeSlot (n + k)))
      (hlast : (u.val : TransitionRequest m).band.val + 1 = m) : ℝ :=
    Classical.choose (hterminalWitness₂ u a v hlast)
  let weightMajorant (u : Itrans) (w : Iword) (a : Ichild u) : ℝ :=
    ((Hilbert16.PacketCalculus.wordSplits (w.val : List (ComplexDerivativeSlot (n + k)))).map
      (fun qp : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)) =>
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor
          F (u.val : TransitionRequest m).band qp.1 a.val Bw (((m : ℝ) + 1) * Real.exp 1))).sum
  let childMajorant₁ (u : Itrans) (w : Iword) (a : Ichild u) : ℝ :=
    if hlast : (u.val : TransitionRequest m).band.val + 1 = m then
      ((Hilbert16.PacketCalculus.wordSplits (w.val : List (ComplexDerivativeSlot (n + k)))).map
        (fun qp : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)) =>
          Real.exp (terminalM₁ u a qp.2 hlast))).sum
    else Real.exp |G₁|
  let childMajorant₂ (u : Itrans) (w : Iword) (a : Ichild u) : ℝ :=
    if hlast : (u.val : TransitionRequest m).band.val + 1 = m then
      ((Hilbert16.PacketCalculus.wordSplits (w.val : List (ComplexDerivativeSlot (n + k)))).map
        (fun qp : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)) =>
          Real.exp (terminalM₂ u a qp.2 hlast))).sum
    else Real.exp |G₂|
  let extraEntry₁ (u : Itrans) (w : Iword) (a : Ichild u) : ℝ :=
    (2 : ℝ) ^ w.val.length * weightMajorant u w a * childMajorant₁ u w a
  let extraEntry₂ (u : Itrans) (w : Iword) (a : Ichild u) : ℝ :=
    (2 : ℝ) ^ w.val.length * weightMajorant u w a * childMajorant₂ u w a
  have hweightMajorant_nonneg (u : Itrans) (w : Iword) (a : Ichild u) :
      0 ≤ weightMajorant u w a := by
    dsimp [weightMajorant]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hx
    exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg
      F (u.val : TransitionRequest m).band qp.1 a.val Bw (((m : ℝ) + 1) * Real.exp 1)
  have hchildMajorant₁_nonneg (u : Itrans) (w : Iword) (a : Ichild u) :
      0 ≤ childMajorant₁ u w a := by
    dsimp [childMajorant₁]
    split_ifs with hlast
    · apply List.sum_nonneg
      intro x hx
      obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hx
      exact (Real.exp_pos _).le
    · exact (Real.exp_pos _).le
  have hchildMajorant₂_nonneg (u : Itrans) (w : Iword) (a : Ichild u) :
      0 ≤ childMajorant₂ u w a := by
    dsimp [childMajorant₂]
    split_ifs with hlast
    · apply List.sum_nonneg
      intro x hx
      obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hx
      exact (Real.exp_pos _).le
    · exact (Real.exp_pos _).le
  have hextraEntry₁_nonneg (u : Itrans) (w : Iword) (a : Ichild u) :
      0 ≤ extraEntry₁ u w a := by
    dsimp [extraEntry₁]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (hweightMajorant_nonneg u w a))
      (hchildMajorant₁_nonneg u w a)
  have hextraEntry₂_nonneg (u : Itrans) (w : Iword) (a : Ichild u) :
      0 ≤ extraEntry₂ u w a := by
    dsimp [extraEntry₂]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (hweightMajorant_nonneg u w a))
      (hchildMajorant₂_nonneg u w a)
  let extraTotal₁ : ℝ := ItransFinset.sum fun u =>
    IwordFinset.sum fun w => (Finset.univ : Finset (Ichild u)).sum fun a => extraEntry₁ u w a
  let extraTotal₂ : ℝ := ItransFinset.sum fun u =>
    IwordFinset.sum fun w => (Finset.univ : Finset (Ichild u)).sum fun a => extraEntry₂ u w a
  have hextraTotal₁_nonneg : 0 ≤ extraTotal₁ := by
    dsimp [extraTotal₁]
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro w _
    apply Finset.sum_nonneg
    intro a _
    exact hextraEntry₁_nonneg u w a
  have hextraTotal₂_nonneg : 0 ≤ extraTotal₂ := by
    dsimp [extraTotal₂]
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro w _
    apply Finset.sum_nonneg
    intro a _
    exact hextraEntry₂_nonneg u w a
  let cut : RateThreshold m :=
    ⟨H.comparisons ++ (TB₁.threshold.comparisons ++ TB₂.threshold.comparisons)⟩
  have cutExpr : ∀ e ∈ cut.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHexpr e he
    rcases List.mem_append.mp he with he | he
    · exact TB₁.threshold_expressions e he
    · exact TB₂.threshold_expressions e he
  have old {P : FreePath F} {u : ℝ} (h : cut.Ready P u) : H.Ready P u :=
    fun e he => h e (List.mem_append_left _ he)
  refine ⟨cut, cutExpr, ?_⟩
  let Kout : ℝ := |TB₁.transitionConstant| + |TB₂.transitionConstant| +
    extraTotal₁ + extraTotal₂
  have hKout : 0 ≤ Kout := by
    dsimp [Kout]
    positivity
  refine ⟨Kout, ⟨?_⟩⟩
  intro t ht
  have htR : t ∈ R.transitions := by simpa [tailRequested] using ht
  let t' : TransitionRequest m :=
    ⟨t.sign, t.band, t.prefixValues, summandBudget t.budget⟩
  have hmap : t' ∈ R.transitions.map (fun u : TransitionRequest m =>
      (⟨u.sign, u.band, u.prefixValues, summandBudget u.budget⟩ : TransitionRequest m)) := by
    exact List.mem_map.mpr ⟨t, htR, rfl⟩
  have ht' : t' ∈
      (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)).transitions := by
    simpa [tailRequested, summandRequest] using hmap
  let tr₁ := TB₁.transition t' ht'
  let tr₂ := TB₂.transition t' ht'
  let τ : PrefixTruncation (sumAtlas T₁.atlas T₂.atlas).tree
      t.sign t.band t.prefixValues t.budget :=
    sourcePrefixTruncation (sumAtlas T₁.atlas T₂.atlas).tree
      t.sign t.band t.prefixValues t.budget
  let admitted (i : ι) :=
    ((A.test i).onTail (tailRequested p π R) (Ls i).room).admittedRegion cut t.sign t.band .fringe
  have covered₁ (i : ι) (z : ℂ) (hp : z ∈ admitted i) :=
    fun sg label => TB₁.coverage i sg label z
      ⟨hp.2.1, fun e he => hp.2.2 e (List.mem_append_right _ (List.mem_append_left _ he))⟩
  have covered₂ (i : ι) (z : ℂ) (hp : z ∈ admitted i) :=
    fun sg label => TB₂.coverage i sg label z
      ⟨hp.2.1, fun e he => hp.2.2 e (List.mem_append_right _ (List.mem_append_right _ he))⟩
  have hLocal₁ := fun (i : ι) (z : ℂ)
      (hz : z ∈ admitted i) =>
    tr₁.local_remainder i z ⟨hz.1, hz.2.1,
      rateThreshold_ready_of_comparisons_subset hTB₁sub (old hz.2.2)⟩
  choose localWin₁ localParent₁ localChild₁ localRate₁ localOpen₁ localMem₁
    localParentDom₁ localParentTag₁ localChildSpec₁ localLogDom₁ localLogTag₁
    localRem₁ using hLocal₁
  have hLocal₂ := fun (i : ι) (z : ℂ)
      (hz : z ∈ admitted i) =>
    tr₂.local_remainder i z ⟨hz.1, hz.2.1,
      rateThreshold_ready_of_comparisons_subset hTB₂sub (old hz.2.2)⟩
  choose localWin₂ localParent₂ localChild₂ localRate₂ localOpen₂ localMem₂
    localParentDom₂ localParentTag₂ localChildSpec₂ localLogDom₂ localLogTag₂
    localRem₂ using hLocal₂
  let remFun : ι → List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ :=
    fun i word z => if hz : z ∈ admitted i then
      tr₁.remainder i word z + tr₂.remainder i word z +
        (tr₁.truncation.terms.filter (fun a => a ∉ τ.terms)).sum (fun a =>
          complexIndependentJet word (fun x => if h : a ∈ tr₁.truncation.terms then
            Complex.exp (-(a : ℂ) * Complex.exp
              ((C.logarithm t'.sign t'.band t'.band).value (localRate₁ i z hz) x)) *
            (T₁.atlas.raw t'.sign
              (PacketLabel.child t'.band t'.prefixValues a)).value
                (localChild₁ i z hz ⟨a, h⟩) x else 0) ((A.test i).input z)) +
        (tr₂.truncation.terms.filter (fun a => a ∉ τ.terms)).sum (fun a =>
          complexIndependentJet word (fun x => if h : a ∈ tr₂.truncation.terms then
            Complex.exp (-(a : ℂ) * Complex.exp
              ((C.logarithm t'.sign t'.band t'.band).value (localRate₂ i z hz) x)) *
            (T₂.atlas.raw t'.sign
              (PacketLabel.child t'.band t'.prefixValues a)).value
                (localChild₂ i z hz ⟨a, h⟩) x else 0) ((A.test i).input z))
      else 0
  refine ⟨{
    truncation := τ
    truncation_terms := ?_
    remainder := remFun
    local_remainder := by
      intro i z hp
      change z ∈ admitted i at hp
      have hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe :=
        (A.test i).ownerRegion_onTail_subset (Ls i).room t.sign t.band .fringe hp.1
      let W₁ := localWin₁ i z hp
      let parent₁ := localParent₁ i z hp
      let child₁ := localChild₁ i z hp
      let rate₁ := localRate₁ i z hp
      have hopen₁ := localOpen₁ i z hp
      have hmem₁ := localMem₁ i z hp
      have hparentDomain₁ := localParentDom₁ i z hp
      have hparentTag₁ := localParentTag₁ i z hp
      have hchild₁ := localChildSpec₁ i z hp
      have hlogDomain₁ := localLogDom₁ i z hp
      have hlogTag₁ := localLogTag₁ i z hp
      have hrem₁ := localRem₁ i z hp
      let W₂ := localWin₂ i z hp
      let parent₂ := localParent₂ i z hp
      let child₂ := localChild₂ i z hp
      let rate₂ := localRate₂ i z hp
      have hopen₂ := localOpen₂ i z hp
      have hmem₂ := localMem₂ i z hp
      have hparentDomain₂ := localParentDom₂ i z hp
      have hparentTag₂ := localParentTag₂ i z hp
      have hchild₂ := localChildSpec₂ i z hp
      have hlogDomain₂ := localLogDom₂ i z hp
      have hlogTag₂ := localLogTag₂ i z hp
      have hrem₂ := localRem₂ i z hp
      let parentLabel : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
      have hTree := (sumAtlas_spec T₁.atlas T₂.atlas).1
      have hOutputChild : ∀ a : τ.terms,
          a.val ∈ (addPacketTrees T₁.atlas.tree T₂.atlas.tree).children
            t.sign t.band t.prefixValues ∧ a.val < max 0 t.budget + 1 := by
        intro a
        have ha := (τ.exact_terms a.val).mp a.property
        constructor
        · rw [← hTree]
          exact ha.1
        · have hcutτ : τ.cutoff = max 0 t.budget + 1 := rfl
          simpa [hcutτ] using ha.2
      have hSumSource : ∀ a : τ.terms, a.val ∈ sumSourceChildren T₁.atlas T₂.atlas t := by
        intro a
        apply outputTerm_mem_sumSourceChildren T₁.atlas T₂.atlas
        rw [(sourcePrefixTruncation (addPacketTrees T₁.atlas.tree T₂.atlas.tree)
          t.sign t.band t.prefixValues t.budget).exact_terms]
        exact hOutputChild a
      have hChildDomain₁ : ∀ a : τ.terms,
          z ∈ (L₁ i).domain t.sign (PacketLabel.child t.band t.prefixValues a.val) := by
        intro a
        exact sumChild_fringe_domain T₁.atlas T₂.atlas T₁.atlas R (L₁ i) t htR
          (hSumSource a) z hz (covered₁ i z hp)
      have hChildDomain₂ : ∀ a : τ.terms,
          z ∈ (L₂ i).domain t.sign (PacketLabel.child t.band t.prefixValues a.val) := by
        intro a
        exact sumChild_fringe_domain T₁.atlas T₂.atlas T₂.atlas R (L₂ i) t htR
          (hSumSource a) z hz (covered₂ i z hp)
      have hChildDomainS : ∀ a : τ.terms,
          z ∈ (Ls i).domain t.sign (PacketLabel.child t.band t.prefixValues a.val) := by
        intro a
        rw [(hSum i).1 t.sign (PacketLabel.child t.band t.prefixValues a.val)]
        exact ⟨hChildDomain₁ a, hChildDomain₂ a⟩
      have hChildLocal : ∀ a : τ.terms,
          ∃ r : ((sumAtlas T₁.atlas T₂.atlas).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).Representative,
            (A.test i).input z ∈ ((sumAtlas T₁.atlas T₂.atlas).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).domain r ∧
            ((sumAtlas T₁.atlas T₂.atlas).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).tag r =
                ((Ls i).raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).lift := by
        intro a
        obtain ⟨U, r, hU, hzU, htag, hlocal⟩ :=
          ((Ls i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).locally_represented
            z (hChildDomainS a)
        exact ⟨r, (hlocal z ⟨hzU, hChildDomainS a⟩).1, htag⟩
      choose child childDomain childTag using hChildLocal
      let Wloc : Set (ComplexSpace (n + k)) :=
        W₁ ∩ W₂ ∩ Set.iInter (fun a : τ.terms =>
          ((sumAtlas T₁.atlas T₂.atlas).raw t.sign
            (PacketLabel.child t.band t.prefixValues a.val)).domain (child a))
      have hrawChild (a : τ.terms) :=
        (sumAtlas_spec T₁.atlas T₂.atlas).2 t.sign
          (PacketLabel.child t.band t.prefixValues a.val)
      let childAdd (a : τ.terms) :
          (liftedAdd (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val))
            (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val))).Representative :=
        hrawChild a ▸ child a
      have hLiftS₁ : ∀ a : τ.terms,
          ((Ls i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift =
            ((L₁ i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift := by
        intro a
        exact tailEval_lifts_agree (Ls i) (L₁ i) t.sign
          (PacketLabel.child t.band t.prefixValues a.val)
      have hChildTag₁ (a : τ.terms) :
          (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag
              (childAdd a).repF =
            ((L₁ i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift := by
        calc
          _ = (liftedAdd (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val))
                (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val))).tag
                (childAdd a) := (childAdd a).coherentF
          _ = ((sumAtlas T₁.atlas T₂.atlas).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) := by
              simpa [childAdd] using
                (liftedFunction_tag_cast (hrawChild a).symm (child a))
          _ = ((Ls i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift :=
                childTag a
          _ = ((L₁ i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift :=
                hLiftS₁ a
      have hLiftS₂ : ∀ a : τ.terms,
          ((Ls i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift =
            ((L₂ i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift := by
        intro a
        exact tailEval_lifts_agree (Ls i) (L₂ i) t.sign
          (PacketLabel.child t.band t.prefixValues a.val)
      have hChildTag₂ (a : τ.terms) :
          (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag
              (childAdd a).repG =
            ((L₂ i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift := by
        calc
          _ = (liftedAdd (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val))
                (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val))).tag
                (childAdd a) := (childAdd a).coherentG
          _ = ((sumAtlas T₁.atlas T₂.atlas).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) := by
              simpa [childAdd] using
                (liftedFunction_tag_cast (hrawChild a).symm (child a))
          _ = ((Ls i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift :=
                childTag a
          _ = ((L₂ i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift :=
                hLiftS₂ a
      have hChildDomainAdd (a : τ.terms) :
          Wloc ⊆ (liftedAdd (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val))
            (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val))).domain
              (childAdd a) := by
        rw [liftedFunction_domain_cast (hrawChild a).symm (child a)]
        intro x hx
        exact (Set.mem_iInter.mp hx.2) a
      have hChildDomainAdd₁ (a : τ.terms) :
          Wloc ⊆ (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain
              (childAdd a).repF := by
        intro x hx
        exact (hChildDomainAdd a hx).1
      have hChildDomainAdd₂ (a : τ.terms) :
          Wloc ⊆ (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain
              (childAdd a).repG := by
        intro x hx
        exact (hChildDomainAdd a hx).2
      have hChildSumValue (a : τ.terms) (x : ComplexSpace (n + k)) :
          ((sumAtlas T₁.atlas T₂.atlas).raw t.sign
            (PacketLabel.child t.band t.prefixValues a.val)).value (child a) x =
          (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
              (childAdd a).repF x +
            (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
              (childAdd a).repG x := by
        calc
          _ = (liftedAdd (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val))
                (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val))).value
                (childAdd a) x :=
              (liftedFunction_value_cast (hrawChild a).symm (child a) x).symm
          _ = _ := rfl
      let parentAdd : (liftedAdd (T₁.atlas.raw t.sign parentLabel)
          (T₂.atlas.raw t.sign parentLabel)).Representative :=
        ⟨(E i).lift t.sign t.band, parent₁, parent₂, hparentTag₁, hparentTag₂⟩
      have hrawParent := (sumAtlas_spec T₁.atlas T₂.atlas).2 t.sign parentLabel
      let parent : ((sumAtlas T₁.atlas T₂.atlas).raw t.sign parentLabel).Representative :=
        hrawParent.symm ▸ parentAdd
      have hopenLoc : IsOpen Wloc := by
        dsimp [Wloc]
        exact (hopen₁.inter hopen₂).inter
          (isOpen_iInter_of_finite fun a =>
            ((sumAtlas T₁.atlas T₂.atlas).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).domain_open (child a))
      have hmemLoc : (A.test i).input z ∈ Wloc := by
        exact ⟨⟨hmem₁, hmem₂⟩, Set.mem_iInter.mpr childDomain⟩
      have hparentDomain : Wloc ⊆
          ((sumAtlas T₁.atlas T₂.atlas).raw t.sign parentLabel).domain parent := by
        change Wloc ⊆ ((sumAtlas T₁.atlas T₂.atlas).raw t.sign parentLabel).domain
          (hrawParent.symm ▸ parentAdd)
        rw [liftedFunction_domain_cast hrawParent parentAdd]
        intro x hx
        exact ⟨hparentDomain₁ hx.1.1, hparentDomain₂ hx.1.2⟩
      have hparentTag :
          ((sumAtlas T₁.atlas T₂.atlas).raw t.sign parentLabel).tag parent =
            (E i).lift t.sign t.band := by
        change ((sumAtlas T₁.atlas T₂.atlas).raw t.sign parentLabel).tag
          (hrawParent.symm ▸ parentAdd) = _
        rw [liftedFunction_tag_cast hrawParent parentAdd]
        rfl
      have hlogDomain : Wloc ⊆ (C.logarithm t.sign t.band t.band).domain rate₁ := by
        intro x hx
        exact hlogDomain₁ hx.1.1
      have hRateValues (x : ComplexSpace (n + k)) (hx : x ∈ Wloc) :
          (C.logarithm t.sign t.band t.band).value rate₁ x =
            (C.logarithm t.sign t.band t.band).value rate₂ x := by
        apply (C.logarithm t.sign t.band t.band).overlap rate₁ rate₂
          (hlogTag₁.trans hlogTag₂.symm)
        exact ⟨hlogDomain₁ hx.1.1, hlogDomain₂ hx.1.2⟩
      have hParentValue (x : ComplexSpace (n + k)) :
          ((sumAtlas T₁.atlas T₂.atlas).raw t.sign parentLabel).value parent x =
            (T₁.atlas.raw t.sign parentLabel).value parent₁ x +
              (T₂.atlas.raw t.sign parentLabel).value parent₂ x := by
        calc
          _ = (liftedAdd (T₁.atlas.raw t.sign parentLabel)
                (T₂.atlas.raw t.sign parentLabel)).value parentAdd x :=
              liftedFunction_value_cast hrawParent parentAdd x
          _ = _ := rfl
      let weight₁ : ℝ → ComplexSpace (n + k) → ℂ := fun a x =>
        Complex.exp (-(a : ℂ) * Complex.exp
          ((C.logarithm t'.sign t'.band t'.band).value rate₁ x))
      let weight₂ : ℝ → ComplexSpace (n + k) → ℂ := fun a x =>
        Complex.exp (-(a : ℂ) * Complex.exp
          ((C.logarithm t'.sign t'.band t'.band).value rate₂ x))
      have hweightEq (a : ℝ) (x : ComplexSpace (n + k)) (hx : x ∈ Wloc) :
          weight₁ a x = weight₂ a x := by
        simp only [weight₁, weight₂]
        rw [hRateValues x hx]
      let term₁ (a : tr₁.truncation.terms) : ComplexSpace (n + k) → ℂ := fun x =>
        weight₁ a.val x *
          (T₁.atlas.raw t'.sign (PacketLabel.child t'.band t'.prefixValues a.val)).value
            (localChild₁ i z hp a) x
      let term₂ (a : tr₂.truncation.terms) : ComplexSpace (n + k) → ℂ := fun x =>
        weight₂ a.val x *
          (T₂.atlas.raw t'.sign (PacketLabel.child t'.band t'.prefixValues a.val)).value
            (localChild₂ i z hp a) x
      let outputTerm₁ (a : τ.terms) : ComplexSpace (n + k) → ℂ := fun x =>
        weight₁ a.val x *
          (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
            (childAdd a).repF x
      let outputTerm₂ (a : τ.terms) : ComplexSpace (n + k) → ℂ := fun x =>
        weight₁ a.val x *
          (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
            (childAdd a).repG x
      let q₁ (a : ℝ) (x : ComplexSpace (n + k)) :=
        if ha : a ∈ tr₁.truncation.terms then term₁ ⟨a, ha⟩ x else 0
      let q₂ (a : ℝ) (x : ComplexSpace (n + k)) :=
        if ha : a ∈ tr₂.truncation.terms then term₂ ⟨a, ha⟩ x else 0
      let o₁ (a : ℝ) (x : ComplexSpace (n + k)) :=
        if ha : a ∈ τ.terms then outputTerm₁ ⟨a, ha⟩ x else 0
      let o₂ (a : ℝ) (x : ComplexSpace (n + k)) :=
        if ha : a ∈ τ.terms then outputTerm₂ ⟨a, ha⟩ x else 0
      let f₁ : ComplexSpace (n + k) → ℂ := fun x =>
        (T₁.atlas.raw t'.sign ⟨t'.band.castSucc, t'.prefixValues⟩).value parent₁ x -
          ∑ a : tr₁.truncation.terms, term₁ a x
      let f₂ : ComplexSpace (n + k) → ℂ := fun x =>
        (T₂.atlas.raw t'.sign ⟨t'.band.castSucc, t'.prefixValues⟩).value parent₂ x -
          ∑ a : tr₂.truncation.terms, term₂ a x
      let extra₁ : ComplexSpace (n + k) → ℂ := fun x =>
        (tr₁.truncation.terms.filter fun a => a ∉ τ.terms).sum fun a => q₁ a x
      let extra₂ : ComplexSpace (n + k) → ℂ := fun x =>
        (tr₂.truncation.terms.filter fun a => a ∉ τ.terms).sum fun a => q₂ a x
      let fout : ComplexSpace (n + k) → ℂ := fun x =>
        ((sumAtlas T₁.atlas T₂.atlas).raw t.sign parentLabel).value parent x -
          ∑ a : τ.terms, (outputTerm₁ a x + outputTerm₂ a x)
      let foutTarget : ComplexSpace (n + k) → ℂ := fun x =>
        ((sumAtlas T₁.atlas T₂.atlas).raw t.sign parentLabel).value parent x -
          ∑ a : τ.terms,
            Complex.exp (-(a.val : ℂ) * Complex.exp
              ((C.logarithm t.sign t.band t.band).value rate₁ x)) *
              ((sumAtlas T₁.atlas T₂.atlas).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).value (child a) x
      have hChildCmp₁ (a : τ.terms) (ha : a.val ∈ tr₁.truncation.terms)
          (x : ComplexSpace (n + k)) (hx : x ∈ Wloc) :
          (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
              (childAdd a).repF x =
            (T₁.atlas.raw t'.sign
              (PacketLabel.child t'.band t'.prefixValues a.val)).value
              (localChild₁ i z hp ⟨a.val, ha⟩) x := by
        apply (T₁.atlas.raw t.sign
          (PacketLabel.child t.band t.prefixValues a.val)).overlap
        · exact (hChildTag₁ a).trans
            (hchild₁ ⟨a.val, ha⟩).2.symm
        · exact ⟨hChildDomainAdd₁ a hx,
            (hchild₁ ⟨a.val, ha⟩).1 hx.1.1⟩
      have hChildCmp₂ (a : τ.terms) (ha : a.val ∈ tr₂.truncation.terms)
          (x : ComplexSpace (n + k)) (hx : x ∈ Wloc) :
          (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
              (childAdd a).repG x =
            (T₂.atlas.raw t'.sign
              (PacketLabel.child t'.band t'.prefixValues a.val)).value
              (localChild₂ i z hp ⟨a.val, ha⟩) x := by
        apply (T₂.atlas.raw t.sign
          (PacketLabel.child t.band t.prefixValues a.val)).overlap
        · exact (hChildTag₂ a).trans
            (hchild₂ ⟨a.val, ha⟩).2.symm
        · exact ⟨hChildDomainAdd₂ a hx,
            (hchild₂ ⟨a.val, ha⟩).1 hx.1.2⟩
      have hnotChild₁ (a : τ.terms) (ha : a.val ∉ tr₁.truncation.terms) :
          a.val ∉ T₁.atlas.tree.children t.sign t.band t.prefixValues := by
        intro hchild
        apply ha
        apply (tr₁.truncation.exact_terms a.val).mpr
        refine ⟨hchild, ?_⟩
        have hlt : a.val < summandBudget t.budget := by
          simpa [summandBudget] using (hOutputChild a).2
        exact lt_trans hlt tr₁.truncation.deeper
      have hnotChild₂ (a : τ.terms) (ha : a.val ∉ tr₂.truncation.terms) :
          a.val ∉ T₂.atlas.tree.children t.sign t.band t.prefixValues := by
        intro hchild
        apply ha
        apply (tr₂.truncation.exact_terms a.val).mpr
        refine ⟨hchild, ?_⟩
        have hlt : a.val < summandBudget t.budget := by
          simpa [summandBudget] using (hOutputChild a).2
        exact lt_trans hlt tr₂.truncation.deeper
      have hChildZero₁ (a : τ.terms) (ha : a.val ∉ tr₁.truncation.terms)
          (x : ComplexSpace (n + k)) (hx : x ∈ Wloc) :
          (T₁.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
              (childAdd a).repF x = 0 :=
        T₁.atlas.absent_raw t.sign t.band t.prefixValues a.val (hnotChild₁ a ha)
          (childAdd a).repF x (hChildDomainAdd₁ a hx)
      have hChildZero₂ (a : τ.terms) (ha : a.val ∉ tr₂.truncation.terms)
          (x : ComplexSpace (n + k)) (hx : x ∈ Wloc) :
          (T₂.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
              (childAdd a).repG x = 0 :=
        T₂.atlas.absent_raw t.sign t.band t.prefixValues a.val (hnotChild₂ a ha)
          (childAdd a).repG x (hChildDomainAdd₂ a hx)
      have hOutputTerm₁ (a : τ.terms) (x : ComplexSpace (n + k)) (hx : x ∈ Wloc) :
          outputTerm₁ a x = q₁ a.val x := by
        by_cases ha : a.val ∈ tr₁.truncation.terms
        · simp only [outputTerm₁, q₁, term₁, dif_pos a.property, dif_pos ha]
          exact congrArg (fun v => weight₁ a.val x * v) (hChildCmp₁ a ha x hx)
        · simp only [outputTerm₁, q₁, term₁, dif_pos a.property, dif_neg ha]
          rw [hChildZero₁ a ha x hx]
          simp
      have hOutputTerm₂ (a : τ.terms) (x : ComplexSpace (n + k)) (hx : x ∈ Wloc) :
          outputTerm₂ a x = q₂ a.val x := by
        by_cases ha : a.val ∈ tr₂.truncation.terms
        · simp only [outputTerm₂, q₂, term₂, dif_pos a.property, dif_pos ha]
          rw [hweightEq a.val x hx]
          exact congrArg (fun v => weight₂ a.val x * v) (hChildCmp₂ a ha x hx)
        · simp only [outputTerm₂, q₂, term₂, dif_pos a.property, dif_neg ha]
          rw [hChildZero₂ a ha x hx]
          simp
      have hQsum₁ (x : ComplexSpace (n + k)) :
          (∑ a ∈ tr₁.truncation.terms.attach, term₁ a x) =
            ∑ a ∈ tr₁.truncation.terms, q₁ a x := by
        calc
          _ = ∑ a ∈ tr₁.truncation.terms.attach, q₁ a.val x := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            simp [q₁]
          _ = _ := Finset.sum_attach tr₁.truncation.terms (fun a => q₁ a x)
      have hQsum₂ (x : ComplexSpace (n + k)) :
          (∑ a ∈ tr₂.truncation.terms.attach, term₂ a x) =
            ∑ a ∈ tr₂.truncation.terms, q₂ a x := by
        calc
          _ = ∑ a ∈ tr₂.truncation.terms.attach, q₂ a.val x := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            simp [q₂]
          _ = _ := Finset.sum_attach tr₂.truncation.terms (fun a => q₂ a x)
      have hQsplit₁ (x : ComplexSpace (n + k)) :
          (∑ a ∈ tr₁.truncation.terms, q₁ a x) =
            (∑ a ∈ tr₁.truncation.terms.filter (fun a => a ∈ τ.terms), q₁ a x) +
              extra₁ x := by
        simpa [extra₁] using
          (Finset.sum_filter_add_sum_filter_not tr₁.truncation.terms
            (fun a => a ∈ τ.terms) (fun a => q₁ a x)).symm
      have hQsplit₂ (x : ComplexSpace (n + k)) :
          (∑ a ∈ tr₂.truncation.terms, q₂ a x) =
            (∑ a ∈ tr₂.truncation.terms.filter (fun a => a ∈ τ.terms), q₂ a x) +
              extra₂ x := by
        simpa [extra₂] using
          (Finset.sum_filter_add_sum_filter_not tr₂.truncation.terms
            (fun a => a ∈ τ.terms) (fun a => q₂ a x)).symm
      have hOutputSum₁ (x : ComplexSpace (n + k)) (hx : x ∈ Wloc) :
          (∑ a : τ.terms, outputTerm₁ a x) =
            ∑ a ∈ tr₁.truncation.terms.filter (fun a => a ∈ τ.terms), q₁ a x := by
        have hzero :
            (∑ a ∈ τ.terms.filter (fun a => a ∉ tr₁.truncation.terms), o₁ a x) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          have hpa := (Finset.mem_filter.mp ha).1
          have hnot := (Finset.mem_filter.mp ha).2
          simpa [o₁, hpa, q₁, hnot] using hOutputTerm₁ ⟨a, hpa⟩ x hx
        have hcomm :
            τ.terms.filter (fun a => a ∈ tr₁.truncation.terms) =
              tr₁.truncation.terms.filter (fun a => a ∈ τ.terms) := by
          ext a
          simp [and_comm]
        calc
          (∑ a : τ.terms, outputTerm₁ a x) = ∑ a ∈ τ.terms, o₁ a x :=
            subtypeSum_eq_sum τ.terms (fun a => outputTerm₁ a x)
              (fun a => o₁ a x) (by intro a; simp [o₁])
          _ = (∑ a ∈ τ.terms.filter (fun a => a ∈ tr₁.truncation.terms), o₁ a x) +
              ∑ a ∈ τ.terms.filter (fun a => a ∉ tr₁.truncation.terms), o₁ a x :=
            (Finset.sum_filter_add_sum_filter_not τ.terms
              (fun a => a ∈ tr₁.truncation.terms) (fun a => o₁ a x)).symm
          _ = ∑ a ∈ τ.terms.filter (fun a => a ∈ tr₁.truncation.terms), o₁ a x := by
            rw [hzero, add_zero]
          _ = ∑ a ∈ tr₁.truncation.terms.filter (fun a => a ∈ τ.terms), q₁ a x := by
            rw [hcomm]
            refine Finset.sum_congr rfl ?_
            intro a ha
            have hpa := (Finset.mem_filter.mp ha).2
            have hout := hOutputTerm₁ ⟨a, hpa⟩ x hx
            simpa [o₁, hpa] using hout
      have hOutputSum₂ (x : ComplexSpace (n + k)) (hx : x ∈ Wloc) :
          (∑ a : τ.terms, outputTerm₂ a x) =
            ∑ a ∈ tr₂.truncation.terms.filter (fun a => a ∈ τ.terms), q₂ a x := by
        have hzero :
            (∑ a ∈ τ.terms.filter (fun a => a ∉ tr₂.truncation.terms), o₂ a x) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          have hpa := (Finset.mem_filter.mp ha).1
          have hnot := (Finset.mem_filter.mp ha).2
          simpa [o₂, hpa, q₂, hnot] using hOutputTerm₂ ⟨a, hpa⟩ x hx
        have hcomm :
            τ.terms.filter (fun a => a ∈ tr₂.truncation.terms) =
              tr₂.truncation.terms.filter (fun a => a ∈ τ.terms) := by
          ext a
          simp [and_comm]
        calc
          (∑ a : τ.terms, outputTerm₂ a x) = ∑ a ∈ τ.terms, o₂ a x :=
            subtypeSum_eq_sum τ.terms (fun a => outputTerm₂ a x)
              (fun a => o₂ a x) (by intro a; simp [o₂])
          _ = (∑ a ∈ τ.terms.filter (fun a => a ∈ tr₂.truncation.terms), o₂ a x) +
              ∑ a ∈ τ.terms.filter (fun a => a ∉ tr₂.truncation.terms), o₂ a x :=
            (Finset.sum_filter_add_sum_filter_not τ.terms
              (fun a => a ∈ tr₂.truncation.terms) (fun a => o₂ a x)).symm
          _ = ∑ a ∈ τ.terms.filter (fun a => a ∈ tr₂.truncation.terms), o₂ a x := by
            rw [hzero, add_zero]
          _ = ∑ a ∈ tr₂.truncation.terms.filter (fun a => a ∈ τ.terms), q₂ a x := by
            rw [hcomm]
            refine Finset.sum_congr rfl ?_
            intro a ha
            have hpa := (Finset.mem_filter.mp ha).2
            have hout := hOutputTerm₂ ⟨a, hpa⟩ x hx
            simpa [o₂, hpa] using hout
      have hFoutTargetEq : Set.EqOn foutTarget fout Wloc := by
        intro x hx
        dsimp [foutTarget, fout, weight₁]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [hChildSumValue a x]
        dsimp [outputTerm₁, outputTerm₂]
        ring
      have hlogSmooth₁ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => (C.logarithm t'.sign t'.band t'.band).value rate₁ x) Wloc :=
        (C.logarithm t'.sign t'.band t'.band).smooth rate₁ |>.mono hlogDomain
      have hlogSmooth₂ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => (C.logarithm t'.sign t'.band t'.band).value rate₂ x) Wloc := by
        have hdom₂ : Wloc ⊆ (C.logarithm t'.sign t'.band t'.band).domain rate₂ := by
          intro x hx
          exact hlogDomain₂ hx.1.2
        exact ((C.logarithm t'.sign t'.band t'.band).smooth rate₂).mono hdom₂
      have hweightSmooth₁ (a : ℝ) :
          ContDiffOn ℝ (⊤ : ℕ∞) (weight₁ a) Wloc := by
        dsimp [weight₁]
        exact ((contDiffOn_const.mul hlogSmooth₁.cexp).cexp)
      have hweightSmooth₂ (a : ℝ) :
          ContDiffOn ℝ (⊤ : ℕ∞) (weight₂ a) Wloc := by
        dsimp [weight₂]
        exact ((contDiffOn_const.mul hlogSmooth₂.cexp).cexp)
      have htermSmooth₁ (a : tr₁.truncation.terms) :
          ContDiffOn ℝ (⊤ : ℕ∞) (term₁ a) Wloc := by
        dsimp [term₁]
        exact (hweightSmooth₁ a.val).mul
          (((T₁.atlas.raw t'.sign
            (PacketLabel.child t'.band t'.prefixValues a.val)).smooth
              (localChild₁ i z hp a)).mono (fun x hx => (hchild₁ a).1 hx.1.1))
      have htermSmooth₂ (a : tr₂.truncation.terms) :
          ContDiffOn ℝ (⊤ : ℕ∞) (term₂ a) Wloc := by
        dsimp [term₂]
        exact (hweightSmooth₂ a.val).mul
          (((T₂.atlas.raw t'.sign
            (PacketLabel.child t'.band t'.prefixValues a.val)).smooth
              (localChild₂ i z hp a)).mono (fun x hx => (hchild₂ a).1 hx.1.2))
      have htermSumSmooth₁ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => ∑ a : tr₁.truncation.terms, term₁ a x) Wloc := by
        change ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => ∑ a ∈ (Finset.univ : Finset tr₁.truncation.terms), term₁ a x) Wloc
        exact ContDiffOn.sum fun a _ => htermSmooth₁ a
      have htermSumSmooth₂ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => ∑ a : tr₂.truncation.terms, term₂ a x) Wloc := by
        change ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => ∑ a ∈ (Finset.univ : Finset tr₂.truncation.terms), term₂ a x) Wloc
        exact ContDiffOn.sum fun a _ => htermSmooth₂ a
      have hparentSmooth₁ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => (T₁.atlas.raw t'.sign ⟨t'.band.castSucc, t'.prefixValues⟩).value parent₁ x)
          Wloc :=
        ((T₁.atlas.raw t'.sign ⟨t'.band.castSucc, t'.prefixValues⟩).smooth parent₁).mono
          (fun x hx => hparentDomain₁ hx.1.1)
      have hparentSmooth₂ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => (T₂.atlas.raw t'.sign ⟨t'.band.castSucc, t'.prefixValues⟩).value parent₂ x)
          Wloc :=
        ((T₂.atlas.raw t'.sign ⟨t'.band.castSucc, t'.prefixValues⟩).smooth parent₂).mono
          (fun x hx => hparentDomain₂ hx.1.2)
      have hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ Wloc := by
        dsimp [f₁]
        exact hparentSmooth₁.sub htermSumSmooth₁
      have hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ Wloc := by
        dsimp [f₂]
        exact hparentSmooth₂.sub htermSumSmooth₂
      have hqSmooth₁ (a : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (q₁ a) Wloc := by
        by_cases ha : a ∈ tr₁.truncation.terms
        · simpa [q₁, ha] using htermSmooth₁ ⟨a, ha⟩
        · simpa [q₁, ha] using
            (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ComplexSpace (n + k) => (0 : ℂ)) Wloc)
      have hqSmooth₂ (a : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (q₂ a) Wloc := by
        by_cases ha : a ∈ tr₂.truncation.terms
        · simpa [q₂, ha] using htermSmooth₂ ⟨a, ha⟩
        · simpa [q₂, ha] using
            (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ComplexSpace (n + k) => (0 : ℂ)) Wloc)
      have hextraSmooth₁ : ContDiffOn ℝ (⊤ : ℕ∞) extra₁ Wloc := by
        dsimp [extra₁]
        exact ContDiffOn.sum fun a ha => hqSmooth₁ a
      have hextraSmooth₂ : ContDiffOn ℝ (⊤ : ℕ∞) extra₂ Wloc := by
        dsimp [extra₂]
        exact ContDiffOn.sum fun a ha => hqSmooth₂ a
      have hExtraJet₁ (word : List (ComplexDerivativeSlot (n + k))) :
          (tr₁.truncation.terms.filter (fun a => a ∉ τ.terms)).sum
              (fun a => complexIndependentJet word (q₁ a) ((A.test i).input z)) =
            complexIndependentJet word extra₁ ((A.test i).input z) := by
        have hdiff : ∀ a ∈ tr₁.truncation.terms.filter (fun a => a ∉ τ.terms),
            ∀ u y, y ∈ Wloc → DifferentiableAt ℝ (complexIndependentJet u (q₁ a)) y := by
          intro a ha u y hy
          exact ((independentJet_smooth hopenLoc (hqSmooth₁ a) u).contDiffAt
            (hopenLoc.mem_nhds hy)).differentiableAt (by simp)
        have h := complexIndependentJet_finsum
          (tr₁.truncation.terms.filter (fun a => a ∉ τ.terms)) q₁ Wloc hopenLoc hdiff
          word ((A.test i).input z) hmemLoc
        simpa [extra₁] using h.symm
      have hExtraJet₂ (word : List (ComplexDerivativeSlot (n + k))) :
          (tr₂.truncation.terms.filter (fun a => a ∉ τ.terms)).sum
              (fun a => complexIndependentJet word (q₂ a) ((A.test i).input z)) =
            complexIndependentJet word extra₂ ((A.test i).input z) := by
        have hdiff : ∀ a ∈ tr₂.truncation.terms.filter (fun a => a ∉ τ.terms),
            ∀ u y, y ∈ Wloc → DifferentiableAt ℝ (complexIndependentJet u (q₂ a)) y := by
          intro a ha u y hy
          exact ((independentJet_smooth hopenLoc (hqSmooth₂ a) u).contDiffAt
            (hopenLoc.mem_nhds hy)).differentiableAt (by simp)
        have h := complexIndependentJet_finsum
          (tr₂.truncation.terms.filter (fun a => a ∉ τ.terms)) q₂ Wloc hopenLoc hdiff
          word ((A.test i).input z) hmemLoc
        simpa [extra₂] using h.symm
      have hEqFun : Set.EqOn fout
          (fun x => f₁ x + f₂ x + extra₁ x + extra₂ x) Wloc := by
        intro x hx
        calc
          fout x =
              ((T₁.atlas.raw t'.sign ⟨t'.band.castSucc, t'.prefixValues⟩).value parent₁ x +
                (T₂.atlas.raw t'.sign ⟨t'.band.castSucc, t'.prefixValues⟩).value parent₂ x) -
                ((∑ a : τ.terms, outputTerm₁ a x) +
                  ∑ a : τ.terms, outputTerm₂ a x) := by
            dsimp [fout]
            rw [hParentValue x, Finset.sum_add_distrib]
          _ =
              ((T₁.atlas.raw t'.sign ⟨t'.band.castSucc, t'.prefixValues⟩).value parent₁ x +
                (T₂.atlas.raw t'.sign ⟨t'.band.castSucc, t'.prefixValues⟩).value parent₂ x) -
                ((∑ a ∈ tr₁.truncation.terms.filter (fun a => a ∈ τ.terms), q₁ a x) +
                  ∑ a ∈ tr₂.truncation.terms.filter (fun a => a ∈ τ.terms), q₂ a x) := by
            rw [hOutputSum₁ x hx, hOutputSum₂ x hx]
          _ = f₁ x + f₂ x + extra₁ x + extra₂ x := by
            dsimp [f₁, f₂]
            rw [hQsum₁ x, hQsum₂ x, hQsplit₁ x, hQsplit₂ x]
            ring
      have hF₁₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f₁ x + f₂ x) Wloc :=
        hf₁.add hf₂
      have hF₁₂₃ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => f₁ x + f₂ x + extra₁ x) Wloc := hF₁₂.add hextraSmooth₁
      have hJetCombined (word : List (ComplexDerivativeSlot (n + k))) :
          complexIndependentJet word (fun x => f₁ x + f₂ x + extra₁ x + extra₂ x)
              ((A.test i).input z) =
            complexIndependentJet word f₁ ((A.test i).input z) +
              complexIndependentJet word f₂ ((A.test i).input z) +
                complexIndependentJet word extra₁ ((A.test i).input z) +
                  complexIndependentJet word extra₂ ((A.test i).input z) := by
        rw [independentJet_add hopenLoc hF₁₂₃ hextraSmooth₂ word hmemLoc]
        rw [independentJet_add hopenLoc hF₁₂ hextraSmooth₁ word hmemLoc]
        rw [independentJet_add hopenLoc hf₁ hf₂ word hmemLoc]
      refine ⟨Wloc, parent, child, rate₁, hopenLoc, hmemLoc, hparentDomain,
        hparentTag, ?_, hlogDomain, hlogTag₁, ?_⟩
      · intro a
        exact ⟨fun x hx => (Set.mem_iInter.mp hx.2) a, childTag a⟩
      · intro word
        have hjetEq := complexIndependentJet_eqOn word hopenLoc hEqFun hmemLoc
        have hjetFout := complexIndependentJet_eqOn word hopenLoc hFoutTargetEq hmemLoc
        change remFun i word z =
          complexIndependentJet word foutTarget ((A.test i).input z)
        calc
          remFun i word z = tr₁.remainder i word z + tr₂.remainder i word z +
              (tr₁.truncation.terms.filter (fun a => a ∉ τ.terms)).sum
                (fun a => complexIndependentJet word (q₁ a) ((A.test i).input z)) +
              (tr₂.truncation.terms.filter (fun a => a ∉ τ.terms)).sum
                (fun a => complexIndependentJet word (q₂ a) ((A.test i).input z)) := by
            simp [remFun, dif_pos hp, q₁, q₂, term₁, term₂, weight₁, weight₂, rate₁, rate₂]
          _ = complexIndependentJet word f₁ ((A.test i).input z) +
                complexIndependentJet word f₂ ((A.test i).input z) +
                  complexIndependentJet word extra₁ ((A.test i).input z) +
                    complexIndependentJet word extra₂ ((A.test i).input z) := by
              rw [← hrem₁ word, ← hrem₂ word, ← hExtraJet₁ word, ← hExtraJet₂ word]
          _ = complexIndependentJet word
                (fun x => f₁ x + f₂ x + extra₁ x + extra₂ x) ((A.test i).input z) :=
              (hJetCombined word).symm
          _ = complexIndependentJet word fout ((A.test i).input z) := hjetEq.symm
          _ = complexIndependentJet word foutTarget ((A.test i).input z) := hjetFout.symm
    estimate := by
      intro i word hw z hp
      change z ∈ admitted i at hp
      have hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe :=
        (A.test i).ownerRegion_onTail_subset (Ls i).room t.sign t.band .fringe hp.1
      have hready := old hp.2.2
      let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
      have hzdom : z ∈ ((A.test i).geometry.room t.sign t.band).domain :=
        BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ hz)
      have hS : 0 ≤ S := by
        dsimp [S]
        exact ((A.test i).geometry.scale_re_positive le_rfl hzdom).le
      have hready₁ := rateThreshold_ready_of_comparisons_subset hTB₁sub hready
      have hready₂ := rateThreshold_ready_of_comparisons_subset hTB₂sub hready
      have hreadyB := rateThreshold_ready_of_comparisons_subset hBsub hready
      have hreadyG₁ := rateThreshold_ready_of_comparisons_subset hG₁sub hready
      have hreadyG₂ := rateThreshold_ready_of_comparisons_subset hG₂sub hready
      have hreadyPhase₁ := rateThreshold_ready_of_comparisons_subset hPhase₁sub hready
      have hreadyPhase₂ := rateThreshold_ready_of_comparisons_subset hPhase₂sub hready
      have hreadyWeight := rateThreshold_ready_of_comparisons_subset hWeightSub hready
      have hwR : word ∈ R.derivatives := by simpa [tailRequested] using hw
      have hwW : word ∈ W.derivatives := hRtoW.2.2.1 hwR
      have hwS₁ : word ∈
          (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)).derivatives := by
        simpa [tailRequested, summandRequest] using hwR
      have hwS₂ : word ∈
          (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)).derivatives := hwS₁
      let uIndex : Itrans := ⟨t, List.mem_toFinset.mpr htR⟩
      have huIndex : uIndex ∈ ItransFinset := by
        change uIndex ∈ R.transitions.toFinset.attach
        exact Finset.mem_attach R.transitions.toFinset uIndex
      let wIndex : Iword := ⟨word, hwW⟩
      have hscaleReal : 0 ≤ S := hS
      have hbudget : t.budget ≤ t'.budget := by
        dsimp [t', summandBudget]
        linarith [le_max_right (0 : ℝ) t.budget]
      have hexpMono : Real.exp (-t'.budget * S) ≤ Real.exp (-t.budget * S) :=
        Real.exp_le_exp.mpr (by nlinarith [hbudget, hS])
      have hrem₁ := tr₁.estimate i word hwS₁ z ⟨hp.1, hp.2.1, hready₁⟩
      have hrem₂ := tr₂.estimate i word hwS₂ z ⟨hp.1, hp.2.1, hready₂⟩
      have hremBound₁ : ‖tr₁.remainder i word z‖ ≤
          |TB₁.transitionConstant| * Real.exp (-t.budget * S) := by
        calc
          _ ≤ TB₁.transitionConstant * Real.exp (-t'.budget * S) := hrem₁
          _ ≤ |TB₁.transitionConstant| * Real.exp (-t'.budget * S) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)
          _ ≤ |TB₁.transitionConstant| * Real.exp (-t.budget * S) :=
            mul_le_mul_of_nonneg_left hexpMono (abs_nonneg _)
      have hremBound₂ : ‖tr₂.remainder i word z‖ ≤
          |TB₂.transitionConstant| * Real.exp (-t.budget * S) := by
        calc
          _ ≤ TB₂.transitionConstant * Real.exp (-t'.budget * S) := hrem₂
          _ ≤ |TB₂.transitionConstant| * Real.exp (-t'.budget * S) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)
          _ ≤ |TB₂.transitionConstant| * Real.exp (-t.budget * S) :=
            mul_le_mul_of_nonneg_left hexpMono (abs_nonneg _)
      have hRemPair : ‖tr₁.remainder i word z + tr₂.remainder i word z‖ ≤
          (|TB₁.transitionConstant| + |TB₂.transitionConstant|) *
            Real.exp (-t.budget * S) := by
        calc
          _ ≤ ‖tr₁.remainder i word z‖ + ‖tr₂.remainder i word z‖ := norm_add_le _ _
          _ ≤ |TB₁.transitionConstant| * Real.exp (-t.budget * S) +
                |TB₂.transitionConstant| * Real.exp (-t.budget * S) :=
              add_le_add hremBound₁ hremBound₂
          _ = _ := by ring
      have hTermSource₁ (a : ℝ) (ha : a ∈ tr₁.truncation.terms) :
          a ∈ sumSourceChildren T₁.atlas T₂.atlas t := by
        apply summandTransitionTerm_mem_sumSourceChildren T₁.atlas T₂.atlas T₁.atlas t
          (Or.inl rfl) tr₁.truncation (by
            intro c hc
            simpa [t', summandBudget] using tr₁.truncation_terms c hc) ha
      have hTermSource₂ (a : ℝ) (ha : a ∈ tr₂.truncation.terms) :
          a ∈ sumSourceChildren T₁.atlas T₂.atlas t := by
        apply summandTransitionTerm_mem_sumSourceChildren T₁.atlas T₂.atlas T₂.atlas t
          (Or.inr rfl) tr₂.truncation (by
            intro c hc
            simpa [t', summandBudget] using tr₂.truncation_terms c hc) ha
      have hτadd : τ.terms =
          (sourcePrefixTruncation (addPacketTrees T₁.atlas.tree T₂.atlas.tree)
            t.sign t.band t.prefixValues t.budget).terms := by
        dsimp [τ]
        rw [(sumAtlas_spec T₁.atlas T₂.atlas).1]
      have hChildDomL₁ (a : ℝ) (ha : a ∈ tr₁.truncation.terms) :
          z ∈ (L₁ i).domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
        sumChild_fringe_domain T₁.atlas T₂.atlas T₁.atlas R (L₁ i) t htR
          (hTermSource₁ a ha) z hz (covered₁ i z hp)
      have hChildDomL₂ (a : ℝ) (ha : a ∈ tr₂.truncation.terms) :
          z ∈ (L₂ i).domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
        sumChild_fringe_domain T₁.atlas T₂.atlas T₂.atlas R (L₂ i) t htR
          (hTermSource₂ a ha) z hz (covered₂ i z hp)
      have hRemExtra₁ : ∀ (a : ℝ)
          (ha : a ∈ tr₁.truncation.terms.filter (fun a => a ∉ τ.terms)),
          ‖complexIndependentJet word
            (fun x => if h : a ∈ tr₁.truncation.terms then
              Complex.exp (-(a : ℂ) * Complex.exp
                ((C.logarithm t'.sign t'.band t'.band).value (localRate₁ i z hp) x)) *
              (T₁.atlas.raw t'.sign (PacketLabel.child t'.band t'.prefixValues a)).value
                (localChild₁ i z hp ⟨a, h⟩) x else 0)
            ((A.test i).input z)‖ ≤
            extraEntry₁ uIndex wIndex ⟨a, hTermSource₁ a (Finset.mem_filter.mp ha).1⟩ *
              Real.exp (-t.budget * S) := by
        intro a ha
        have ha₁ : a ∈ tr₁.truncation.terms := (Finset.mem_filter.mp ha).1
        have hnotτ : a ∉ τ.terms := (Finset.mem_filter.mp ha).2
        have hchild₁ : a ∈ T₁.atlas.tree.children t.sign t.band t.prefixValues := by
          exact ((tr₁.truncation.exact_terms a).mp ha₁).1
        have hsource₁ : a ∈ (sourcePrefixTruncation T₁.atlas.tree t.sign t.band
            t.prefixValues (summandBudget t.budget)).terms := by
          rw [(sourcePrefixTruncation T₁.atlas.tree t.sign t.band t.prefixValues
            (summandBudget t.budget)).exact_terms]
          refine ⟨hchild₁, ?_⟩
          change a < max 0 (summandBudget t.budget) + 1
          have hlt := tr₁.truncation_terms a ha₁
          simpa [t', summandBudget] using hlt
        have hnotOutput : a ∉ (sourcePrefixTruncation
            (addPacketTrees T₁.atlas.tree T₂.atlas.tree) t.sign t.band
              t.prefixValues t.budget).terms := by
          simpa [hτadd] using hnotτ
        have hlarge := summandExtra_term_large T₁.atlas T₂.atlas T₁.atlas t
          (Or.inl rfl) hchild₁ hsource₁ hnotOutput
        have hmargin : t.budget + 2 * (1 / 4 : ℝ) ≤ a := by linarith [hlarge]
        have haSource := hTermSource₁ a ha₁
        let aIndex : Ichild uIndex := ⟨a, haSource⟩
        have hweightFor : ∀ qp ∈ wordSplits word,
            ‖transitionWeightJet (E i) t.sign t.band a qp.1 z‖ ≤
              weightMajorant uIndex wIndex aIndex * Real.exp (-(a - 1 / 4) * S) := by
          intro qp hqp
          let factor (q : List (ComplexDerivativeSlot (n + k)) ×
              List (ComplexDerivativeSlot (n + k))) :=
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor
              F t.band q.1 a Bw (((m : ℝ) + 1) * Real.exp 1)
          have hfactorNonneg : ∀ q ∈ wordSplits word, 0 ≤ factor q := by
            intro q hq
            dsimp [factor]
            exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg
              F t.band q.1 a Bw (((m : ℝ) + 1) * Real.exp 1)
          have hfactorMem : factor qp ∈ (wordSplits word).map factor :=
            List.mem_map.mpr ⟨qp, hqp, rfl⟩
          have hfactorMappedNonneg : ∀ q ∈ (wordSplits word).map factor, 0 ≤ q := by
            intro q hq
            obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
            exact hfactorNonneg q' hq'
          have hfactorLe : factor qp ≤ ((wordSplits word).map factor).sum :=
            list_mem_le_sum hfactorMem hfactorMappedNonneg
          have hqpSub := wordSplits_sublist word qp hqp
          have hweightWord : qp.1 ∈ W.derivatives :=
            W.derivatives_sublist word hwW qp.1 hqpSub.1
          have hwt := hweight i t.sign t.band a qp.1 hweightWord z
            (BandRoom.fringe_subset_belowSide _ hz) hreadyB hreadyWeight
          have hKwEq : weightMajorant uIndex wIndex aIndex =
              ((wordSplits word).map factor).sum := by
            simp [weightMajorant, uIndex, wIndex, aIndex, factor]
          rw [hKwEq]
          calc
            _ ≤ factor qp * Real.exp (-(a - 1 / 4) * S) := by
              simpa [factor, S] using hwt
            _ ≤ ((wordSplits word).map factor).sum *
                Real.exp (-(a - 1 / 4) * S) :=
              mul_le_mul_of_nonneg_right hfactorLe (Real.exp_nonneg _)
        have hchildNorm : ∀ qp ∈ wordSplits word,
            ‖((L₁ i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ ≤
              childMajorant₁ uIndex wIndex aIndex * Real.exp ((1 / 4 : ℝ) * S) := by
          intro qp hqp
          have hEvalDom := hChildDomL₁ a ha₁
          by_cases hlast : t.band.val + 1 = m
          · have hchildLeafEq := packetChild_eq_leaf_of_last
              (j := t.band) (α := t.prefixValues) (a := a) hlast
            have hEvalDomLeaf : z ∈ (L₁ i).domain t.sign
                (PacketLabel.leaf m (Fin.snoc t.prefixValues a ∘ Fin.cast hlast.symm)) := by
              rw [← hchildLeafEq]
              exact hEvalDom
            have hMs := Classical.choose_spec
              (hterminalWitness₁ uIndex aIndex qp.2 hlast)
            have hlogLeaf := hMs.2 i t.band t.sign z hzdom hEvalDomLeaf
            have hlogChild : logPlusNorm
                (((L₁ i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z) ≤
                  terminalM₁ uIndex aIndex qp.2 hlast := by
              rw [hchildLeafEq]
              simpa [uIndex, aIndex, terminalM₁] using hlogLeaf
            have hnorm : ‖((L₁ i).raw t.sign
                (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ ≤
                  Real.exp (terminalM₁ uIndex aIndex qp.2 hlast) :=
              sum_norm_le_exp_of_logPlusNorm hlogChild
            have hmajorantEq : childMajorant₁ uIndex wIndex aIndex =
                ((wordSplits word).map
                  (fun q => Real.exp (terminalM₁ uIndex aIndex q.2 hlast))).sum := by
              simp [childMajorant₁, terminalM₁, uIndex, wIndex, aIndex, hlast]
            have hmapNonneg : ∀ x ∈ (wordSplits word).map
                (fun q => Real.exp (terminalM₁ uIndex aIndex q.2 hlast)), 0 ≤ x := by
              intro x hx
              rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
              exact (Real.exp_pos _).le
            have hmapMem : Real.exp (terminalM₁ uIndex aIndex qp.2 hlast) ∈
                (wordSplits word).map (fun q => Real.exp (terminalM₁ uIndex aIndex q.2 hlast)) :=
              List.mem_map.mpr ⟨qp, hqp, rfl⟩
            have hsingle : Real.exp (terminalM₁ uIndex aIndex qp.2 hlast) ≤
                childMajorant₁ uIndex wIndex aIndex := by
              calc
                _ ≤ ((wordSplits word).map
                    (fun q => Real.exp (terminalM₁ uIndex aIndex q.2 hlast))).sum :=
                  list_mem_le_sum hmapMem hmapNonneg
                _ = _ := hmajorantEq.symm
            have hExpEta : 1 ≤ Real.exp ((1 / 4 : ℝ) * S) := by
              rw [← Real.exp_zero]
              exact Real.exp_le_exp.mpr (by positivity)
            calc
              _ = ‖((L₁ i).raw t.sign
                    (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ := rfl
              _ ≤ Real.exp (terminalM₁ uIndex aIndex qp.2 hlast) := hnorm
              _ ≤ childMajorant₁ uIndex wIndex aIndex *
                    Real.exp ((1 / 4 : ℝ) * S) := by
                calc
                  _ ≤ childMajorant₁ uIndex wIndex aIndex := by simpa [hmajorantEq] using hsingle
                  _ ≤ childMajorant₁ uIndex wIndex aIndex *
                        Real.exp ((1 / 4 : ℝ) * S) :=
                    by simpa using (mul_le_mul_of_nonneg_left hExpEta
                      (hchildMajorant₁_nonneg uIndex wIndex aIndex))
          · have hnext : t.band.val + 1 < m := by omega
            let jnext : Fin m := ⟨t.band.val + 1, hnext⟩
            have hchildLabelEq : PacketLabel.child t.band t.prefixValues a =
                ⟨jnext.castSucc, Fin.snoc t.prefixValues a⟩ := rfl
            have hqpSub := wordSplits_sublist word qp hqp
            have hqpWordR : qp.2 ∈ R.derivatives :=
              R.derivatives_sublist word hwR qp.2 hqpSub.2
            have hqpWordSummand : qp.2 ∈
                (summandRequest T₁.atlas T₂.atlas R).derivatives := by
              simpa [summandRequest] using hqpWordR
            have hzNext := (A.test i).geometry.fringe_overlap t.sign t.band hnext hz
            have hzStart : (A.test i).geometry.commonStart < z.re := by
              rw [← (A.test i).geometry.common_start t.sign t.band]
              exact hz.1.1
            have hzNextStart : (A.test i).geometry.commonStart < z.re := hzStart
            have hcontour := (A.test i).geometry.contours_nested t.sign t.band hnext z.re hzStart
            let parentRoom := (A.test i).geometry.room t.sign t.band
            let nextRoom := (A.test i).geometry.room t.sign jnext
            have hparentWidth := parentRoom.side_positive
              z.re (by rw [(A.test i).geometry.common_start]; exact hzStart)
            have hnextOrdered := nextRoom.ordered z.re
              (by rw [(A.test i).geometry.common_start]; exact hzNextStart)
            have hnextCollar := nextRoom.collar_positive z.re
              (by rw [(A.test i).geometry.common_start]; exact hzNextStart)
            have hnextWidth := nextRoom.side_positive z.re
              (by rw [(A.test i).geometry.common_start]; exact hzNextStart)
            have hgoodLtNextSide :
                nextRoom.good z.re - nextRoom.collarWidth z.re < nextRoom.side z.re := by
              rcases hnextOrdered with ⟨_, hgoodSide, _⟩
              linarith
            have hzBelowNext : z ∈ ((A.test i).geometry.room t.sign jnext).belowSide := by
              refine ⟨hzNext, ?_⟩
              have hparentSide : parentRoom.side z.re <
                  nextRoom.good z.re - nextRoom.collarWidth z.re := by
                linarith
              change signedHeight t.sign z ≤ nextRoom.side z.re
              exact (hz.2.2).trans_lt (hparentSide.trans hgoodLtNextSide) |>.le
            have hcut := ((A.test i).onTail _ (Ls i).room).cut_lt_re_of_mem_room hp.1.1
            have hzTail := (A.test i).mem_ownerRegion_onTail (L₁ i).room t.sign jnext .band
              hcut hzBelowNext
            have hzFringe := (A.test i).mem_ownerRegion_onTail (L₁ i).room t.sign t.band .fringe
              hcut hz
            let u : PacketDomainUse m :=
              ⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩
            have hu : u ∈ (summandRequest T₁.atlas T₂.atlas R).domainUses :=
              sumSourceChildUse_mem T₁.atlas T₂.atlas R t htR (hTermSource₁ a ha₁)
            have hrawGrowth := hg₁.1 i t.sign jnext (Fin.snoc t.prefixValues a)
              qp.2 hqpWordSummand z ⟨⟨hzTail, hp.2.1, hreadyG₁⟩,
                Or.inr ⟨u, hu, rfl, rfl, hchildLabelEq, Or.inr (Or.inl ⟨rfl, rfl⟩), hzFringe⟩⟩
            have hnextScale : 0 ≤
                (((A.test i).geometry.determination t.sign jnext).scale jnext z).re := by
              exact ((A.test i).geometry.scale_re_positive le_rfl hzNext).le
            have hexceptional : 0 ≤ (A.test i).path.enteringExceptional jnext :=
              (A.test i).path.enteringExceptional_nonnegative jnext
            have hrawGrowthAbs : logPlusNorm (((L₁ i).raw t.sign
                (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z) ≤
                |G₁| * (((A.test i).geometry.determination t.sign jnext).scale jnext z).re +
                  |G₁| * (A.test i).path.enteringExceptional jnext := by
              simpa [hchildLabelEq, G₁] using
                (calc
                  logPlusNorm (((L₁ i).raw t.sign
                    (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z)
                    ≤ G₁ * (((A.test i).geometry.determination t.sign jnext).scale jnext z).re +
                        G₁ * (A.test i).path.enteringExceptional jnext := hrawGrowth
                  _ ≤ |G₁| * (((A.test i).geometry.determination t.sign jnext).scale jnext z).re +
                        |G₁| * (A.test i).path.enteringExceptional jnext :=
                      add_le_add
                        (mul_le_mul_of_nonneg_right (le_abs_self G₁) hnextScale)
                        (mul_le_mul_of_nonneg_right (le_abs_self G₁) hexceptional))
            have hchildLog := hphase₁ i t.sign t.band hnext z hz hreadyB hreadyPhase₁
              (((L₁ i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z)
              hrawGrowthAbs
            have hnorm := sum_norm_le_exp_of_logPlusNorm hchildLog
            have hExpRewrite :
                Real.exp ((1 / 4 : ℝ) * S + |G₁|) =
                  childMajorant₁ uIndex wIndex aIndex * Real.exp ((1 / 4 : ℝ) * S) := by
              simp [childMajorant₁, uIndex, wIndex, aIndex, hlast, Real.exp_add, mul_comm]
            calc
              _ = ‖((L₁ i).raw t.sign
                    (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ := rfl
              _ ≤ Real.exp ((1 / 4 : ℝ) * S + |G₁|) := hnorm
              _ = childMajorant₁ uIndex wIndex aIndex *
                    Real.exp ((1 / 4 : ℝ) * S) := hExpRewrite
        have hweighted := weighted_child_jet_norm_le_of_bound (E i) t a word z
          (hweightMajorant_nonneg uIndex wIndex aIndex)
          (hchildMajorant₁_nonneg uIndex wIndex aIndex)
          hS hmargin hweightFor
          (fun v => ((L₁ i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet v z)
          hchildNorm
        let childLabel₁ : PacketLabel m := PacketLabel.child t.band t.prefixValues a
        let childRep₁ := localChild₁ i z hp ⟨a, ha₁⟩
        have hchildInput₁ : (A.test i).input z ∈
            (T₁.atlas.raw t'.sign
              (PacketLabel.child t'.band t'.prefixValues a)).domain childRep₁ := by
          exact (localChildSpec₁ i z hp ⟨a, ha₁⟩).1 (localMem₁ i z hp)
        have hchildTag₁ : (T₁.atlas.raw t'.sign
            (PacketLabel.child t'.band t'.prefixValues a)).tag childRep₁ =
              ((L₁ i).raw t.sign childLabel₁).lift := by
          simpa [childLabel₁, t'] using (localChildSpec₁ i z hp ⟨a, ha₁⟩).2
        have hchildEvalJet₁ (v : List (ComplexDerivativeSlot (n + k))) :
            ((L₁ i).raw t.sign childLabel₁).jet v z =
              complexIndependentJet v
                (fun x => (T₁.atlas.raw t'.sign
                  (PacketLabel.child t'.band t'.prefixValues a)).value childRep₁ x)
                ((A.test i).input z) := by
          exact evaluation_jet_at_representative ((L₁ i).raw t.sign childLabel₁)
            (hChildDomL₁ a ha₁) ⟨childRep₁, hchildInput₁, by simpa [t'] using hchildTag₁⟩ v
        let weightFun₁ : ComplexSpace (n + k) → ℂ := fun x =>
          Complex.exp (-(a : ℂ) * Complex.exp
            ((C.logarithm t'.sign t'.band t'.band).value (localRate₁ i z hp) x))
        let childFun₁ : ComplexSpace (n + k) → ℂ := fun x =>
          (T₁.atlas.raw t'.sign (PacketLabel.child t'.band t'.prefixValues a)).value childRep₁ x
        have hlogSmooth₁ : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun x => (C.logarithm t'.sign t'.band t'.band).value (localRate₁ i z hp) x)
            (localWin₁ i z hp) :=
          ((C.logarithm t'.sign t'.band t'.band).smooth (localRate₁ i z hp)).mono
            (localLogDom₁ i z hp)
        have hweightSmooth₁ : ContDiffOn ℝ (⊤ : ℕ∞) weightFun₁ (localWin₁ i z hp) := by
          dsimp [weightFun₁]
          exact ((contDiffOn_const.mul hlogSmooth₁.cexp).cexp)
        have hchildSmooth₁ : ContDiffOn ℝ (⊤ : ℕ∞) childFun₁ (localWin₁ i z hp) := by
          dsimp [childFun₁]
          exact ((T₁.atlas.raw t'.sign
            (PacketLabel.child t'.band t'.prefixValues a)).smooth childRep₁).mono
              (localChildSpec₁ i z hp ⟨a, ha₁⟩).1
        have hweightJet₁ (v : List (ComplexDerivativeSlot (n + k))) :
            complexIndependentJet v weightFun₁ ((A.test i).input z) =
              transitionWeightJet (E i) t.sign t.band a v z := by
          apply sum_local_weight_jet (E := E i) t.sign t.band a z hzdom
            (localRate₁ i z hp) ?_ ?_ v
          · simpa [t'] using localLogTag₁ i z hp
          · exact localLogDom₁ i z hp (localMem₁ i z hp)
        have hprod₁ := complexIndependentJet_mul_all_explicit word weightFun₁ childFun₁
          (localWin₁ i z hp) (localOpen₁ i z hp)
          (fun v x hx => ((independentJet_smooth (localOpen₁ i z hp) hweightSmooth₁ v).contDiffAt
            ((localOpen₁ i z hp).mem_nhds hx)).differentiableAt (by simp))
          (fun v x hx => ((independentJet_smooth (localOpen₁ i z hp) hchildSmooth₁ v).contDiffAt
            ((localOpen₁ i z hp).mem_nhds hx)).differentiableAt (by simp))
          ((A.test i).input z) (localMem₁ i z hp)
        have hprodJet₁ :
            complexIndependentJet word (fun x => weightFun₁ x * childFun₁ x)
              ((A.test i).input z) =
            ((wordSplits word).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a qp.1 z *
                ((L₁ i).raw t.sign childLabel₁).jet qp.2 z).sum := by
          rw [hprod₁]
          apply congrArg List.sum
          apply List.map_congr_left
          intro qp hqp
          rw [hweightJet₁ qp.1, ← hchildEvalJet₁ qp.2]
        have htermFun₁ :
            (fun x => if hh : a ∈ tr₁.truncation.terms then
              Complex.exp (-(a : ℂ) * Complex.exp
                ((C.logarithm t'.sign t'.band t'.band).value (localRate₁ i z hp) x)) *
              (T₁.atlas.raw t'.sign (PacketLabel.child t'.band t'.prefixValues a)).value
                (localChild₁ i z hp ⟨a, hh⟩) x else 0) = fun x => weightFun₁ x * childFun₁ x := by
          funext x
          simp [ha₁, weightFun₁, childFun₁, childRep₁]
        rw [htermFun₁, hprodJet₁]
        simpa [extraEntry₁, uIndex, wIndex, aIndex] using hweighted
      have hRemExtra₂ : ∀ (a : ℝ)
          (ha : a ∈ tr₂.truncation.terms.filter (fun a => a ∉ τ.terms)),
          ‖complexIndependentJet word
            (fun x => if h : a ∈ tr₂.truncation.terms then
              Complex.exp (-(a : ℂ) * Complex.exp
                ((C.logarithm t'.sign t'.band t'.band).value (localRate₂ i z hp) x)) *
              (T₂.atlas.raw t'.sign (PacketLabel.child t'.band t'.prefixValues a)).value
                (localChild₂ i z hp ⟨a, h⟩) x else 0)
            ((A.test i).input z)‖ ≤
            extraEntry₂ uIndex wIndex ⟨a, hTermSource₂ a (Finset.mem_filter.mp ha).1⟩ *
              Real.exp (-t.budget * S) := by
        intro a ha
        have ha₂ : a ∈ tr₂.truncation.terms := (Finset.mem_filter.mp ha).1
        have hnotτ : a ∉ τ.terms := (Finset.mem_filter.mp ha).2
        have hchild₂ : a ∈ T₂.atlas.tree.children t.sign t.band t.prefixValues := by
          exact ((tr₂.truncation.exact_terms a).mp ha₂).1
        have hsource₂ : a ∈ (sourcePrefixTruncation T₂.atlas.tree t.sign t.band
            t.prefixValues (summandBudget t.budget)).terms := by
          rw [(sourcePrefixTruncation T₂.atlas.tree t.sign t.band t.prefixValues
            (summandBudget t.budget)).exact_terms]
          refine ⟨hchild₂, ?_⟩
          change a < max 0 (summandBudget t.budget) + 1
          have hlt := tr₂.truncation_terms a ha₂
          simpa [t', summandBudget] using hlt
        have hnotOutput : a ∉ (sourcePrefixTruncation
            (addPacketTrees T₁.atlas.tree T₂.atlas.tree) t.sign t.band
              t.prefixValues t.budget).terms := by
          simpa [hτadd] using hnotτ
        have hlarge := summandExtra_term_large T₁.atlas T₂.atlas T₂.atlas t
          (Or.inr rfl) hchild₂ hsource₂ hnotOutput
        have hmargin : t.budget + 2 * (1 / 4 : ℝ) ≤ a := by linarith [hlarge]
        have haSource := hTermSource₂ a ha₂
        let aIndex : Ichild uIndex := ⟨a, haSource⟩
        have hweightFor : ∀ qp ∈ wordSplits word,
            ‖transitionWeightJet (E i) t.sign t.band a qp.1 z‖ ≤
              weightMajorant uIndex wIndex aIndex * Real.exp (-(a - 1 / 4) * S) := by
          intro qp hqp
          let factor (q : List (ComplexDerivativeSlot (n + k)) ×
              List (ComplexDerivativeSlot (n + k))) :=
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor
              F t.band q.1 a Bw (((m : ℝ) + 1) * Real.exp 1)
          have hfactorNonneg : ∀ q ∈ wordSplits word, 0 ≤ factor q := by
            intro q hq
            dsimp [factor]
            exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg
              F t.band q.1 a Bw (((m : ℝ) + 1) * Real.exp 1)
          have hfactorMem : factor qp ∈ (wordSplits word).map factor :=
            List.mem_map.mpr ⟨qp, hqp, rfl⟩
          have hfactorMappedNonneg : ∀ q ∈ (wordSplits word).map factor, 0 ≤ q := by
            intro q hq
            obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
            exact hfactorNonneg q' hq'
          have hfactorLe : factor qp ≤ ((wordSplits word).map factor).sum :=
            list_mem_le_sum hfactorMem hfactorMappedNonneg
          have hqpSub := wordSplits_sublist word qp hqp
          have hweightWord : qp.1 ∈ W.derivatives :=
            W.derivatives_sublist word hwW qp.1 hqpSub.1
          have hwt := hweight i t.sign t.band a qp.1 hweightWord z
            (BandRoom.fringe_subset_belowSide _ hz) hreadyB hreadyWeight
          have hKwEq : weightMajorant uIndex wIndex aIndex =
              ((wordSplits word).map factor).sum := by
            simp [weightMajorant, uIndex, wIndex, aIndex, factor]
          rw [hKwEq]
          calc
            _ ≤ factor qp * Real.exp (-(a - 1 / 4) * S) := by
              simpa [factor, S] using hwt
            _ ≤ ((wordSplits word).map factor).sum *
                Real.exp (-(a - 1 / 4) * S) :=
              mul_le_mul_of_nonneg_right hfactorLe (Real.exp_nonneg _)
        have hchildNorm : ∀ qp ∈ wordSplits word,
            ‖((L₂ i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ ≤
              childMajorant₂ uIndex wIndex aIndex * Real.exp ((1 / 4 : ℝ) * S) := by
          intro qp hqp
          have hEvalDom := hChildDomL₂ a ha₂
          by_cases hlast : t.band.val + 1 = m
          · have hchildLeafEq := packetChild_eq_leaf_of_last
              (j := t.band) (α := t.prefixValues) (a := a) hlast
            have hEvalDomLeaf : z ∈ (L₂ i).domain t.sign
                (PacketLabel.leaf m (Fin.snoc t.prefixValues a ∘ Fin.cast hlast.symm)) := by
              rw [← hchildLeafEq]
              exact hEvalDom
            have hMs := Classical.choose_spec
              (hterminalWitness₂ uIndex aIndex qp.2 hlast)
            have hlogLeaf := hMs.2 i t.band t.sign z hzdom hEvalDomLeaf
            have hlogChild : logPlusNorm
                (((L₂ i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z) ≤
                  terminalM₂ uIndex aIndex qp.2 hlast := by
              rw [hchildLeafEq]
              simpa [uIndex, aIndex, terminalM₂] using hlogLeaf
            have hnorm : ‖((L₂ i).raw t.sign
                (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ ≤
                  Real.exp (terminalM₂ uIndex aIndex qp.2 hlast) :=
              sum_norm_le_exp_of_logPlusNorm hlogChild
            have hmajorantEq : childMajorant₂ uIndex wIndex aIndex =
                ((wordSplits word).map
                  (fun q => Real.exp (terminalM₂ uIndex aIndex q.2 hlast))).sum := by
              simp [childMajorant₂, terminalM₂, uIndex, wIndex, aIndex, hlast]
            have hmapNonneg : ∀ x ∈ (wordSplits word).map
                (fun q => Real.exp (terminalM₂ uIndex aIndex q.2 hlast)), 0 ≤ x := by
              intro x hx
              rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
              exact (Real.exp_pos _).le
            have hmapMem : Real.exp (terminalM₂ uIndex aIndex qp.2 hlast) ∈
                (wordSplits word).map (fun q => Real.exp (terminalM₂ uIndex aIndex q.2 hlast)) :=
              List.mem_map.mpr ⟨qp, hqp, rfl⟩
            have hsingle : Real.exp (terminalM₂ uIndex aIndex qp.2 hlast) ≤
                childMajorant₂ uIndex wIndex aIndex := by
              calc
                _ ≤ ((wordSplits word).map
                    (fun q => Real.exp (terminalM₂ uIndex aIndex q.2 hlast))).sum :=
                  list_mem_le_sum hmapMem hmapNonneg
                _ = _ := hmajorantEq.symm
            have hExpEta : 1 ≤ Real.exp ((1 / 4 : ℝ) * S) := by
              rw [← Real.exp_zero]
              exact Real.exp_le_exp.mpr (by positivity)
            calc
              _ = ‖((L₂ i).raw t.sign
                    (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ := rfl
              _ ≤ Real.exp (terminalM₂ uIndex aIndex qp.2 hlast) := hnorm
              _ ≤ childMajorant₂ uIndex wIndex aIndex *
                    Real.exp ((1 / 4 : ℝ) * S) := by
                calc
                  _ ≤ childMajorant₂ uIndex wIndex aIndex := by simpa [hmajorantEq] using hsingle
                  _ ≤ childMajorant₂ uIndex wIndex aIndex *
                        Real.exp ((1 / 4 : ℝ) * S) :=
                    by simpa using (mul_le_mul_of_nonneg_left hExpEta
                      (hchildMajorant₂_nonneg uIndex wIndex aIndex))
          · have hnext : t.band.val + 1 < m := by omega
            let jnext : Fin m := ⟨t.band.val + 1, hnext⟩
            have hchildLabelEq : PacketLabel.child t.band t.prefixValues a =
                ⟨jnext.castSucc, Fin.snoc t.prefixValues a⟩ := rfl
            have hqpSub := wordSplits_sublist word qp hqp
            have hqpWordR : qp.2 ∈ R.derivatives :=
              R.derivatives_sublist word hwR qp.2 hqpSub.2
            have hqpWordSummand : qp.2 ∈
                (summandRequest T₁.atlas T₂.atlas R).derivatives := by
              simpa [summandRequest] using hqpWordR
            have hzNext := (A.test i).geometry.fringe_overlap t.sign t.band hnext hz
            have hzStart : (A.test i).geometry.commonStart < z.re := by
              rw [← (A.test i).geometry.common_start t.sign t.band]
              exact hz.1.1
            have hzNextStart : (A.test i).geometry.commonStart < z.re := hzStart
            have hcontour := (A.test i).geometry.contours_nested t.sign t.band hnext z.re hzStart
            let parentRoom := (A.test i).geometry.room t.sign t.band
            let nextRoom := (A.test i).geometry.room t.sign jnext
            have hparentWidth := parentRoom.side_positive
              z.re (by rw [(A.test i).geometry.common_start]; exact hzStart)
            have hnextOrdered := nextRoom.ordered z.re
              (by rw [(A.test i).geometry.common_start]; exact hzNextStart)
            have hnextCollar := nextRoom.collar_positive z.re
              (by rw [(A.test i).geometry.common_start]; exact hzNextStart)
            have hnextWidth := nextRoom.side_positive z.re
              (by rw [(A.test i).geometry.common_start]; exact hzNextStart)
            have hgoodLtNextSide :
                nextRoom.good z.re - nextRoom.collarWidth z.re < nextRoom.side z.re := by
              rcases hnextOrdered with ⟨_, hgoodSide, _⟩
              linarith
            have hzBelowNext : z ∈ ((A.test i).geometry.room t.sign jnext).belowSide := by
              refine ⟨hzNext, ?_⟩
              have hparentSide : parentRoom.side z.re <
                  nextRoom.good z.re - nextRoom.collarWidth z.re := by
                linarith
              change signedHeight t.sign z ≤ nextRoom.side z.re
              exact (hz.2.2).trans_lt (hparentSide.trans hgoodLtNextSide) |>.le
            have hcut := ((A.test i).onTail _ (Ls i).room).cut_lt_re_of_mem_room hp.1.1
            have hzTail := (A.test i).mem_ownerRegion_onTail (L₂ i).room t.sign jnext .band
              hcut hzBelowNext
            have hzFringe := (A.test i).mem_ownerRegion_onTail (L₂ i).room t.sign t.band .fringe
              hcut hz
            let u : PacketDomainUse m :=
              ⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩
            have hu : u ∈ (summandRequest T₁.atlas T₂.atlas R).domainUses :=
              sumSourceChildUse_mem T₁.atlas T₂.atlas R t htR (hTermSource₂ a ha₂)
            have hrawGrowth := hg₂.1 i t.sign jnext (Fin.snoc t.prefixValues a)
              qp.2 hqpWordSummand z ⟨⟨hzTail, hp.2.1, hreadyG₂⟩,
                Or.inr ⟨u, hu, rfl, rfl, hchildLabelEq, Or.inr (Or.inl ⟨rfl, rfl⟩), hzFringe⟩⟩
            have hnextScale : 0 ≤
                (((A.test i).geometry.determination t.sign jnext).scale jnext z).re := by
              exact ((A.test i).geometry.scale_re_positive le_rfl hzNext).le
            have hexceptional : 0 ≤ (A.test i).path.enteringExceptional jnext :=
              (A.test i).path.enteringExceptional_nonnegative jnext
            have hrawGrowthAbs : logPlusNorm (((L₂ i).raw t.sign
                (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z) ≤
                |G₂| * (((A.test i).geometry.determination t.sign jnext).scale jnext z).re +
                  |G₂| * (A.test i).path.enteringExceptional jnext := by
              simpa [hchildLabelEq, G₂] using
                (calc
                  logPlusNorm (((L₂ i).raw t.sign
                    (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z)
                    ≤ G₂ * (((A.test i).geometry.determination t.sign jnext).scale jnext z).re +
                        G₂ * (A.test i).path.enteringExceptional jnext := hrawGrowth
                  _ ≤ |G₂| * (((A.test i).geometry.determination t.sign jnext).scale jnext z).re +
                        |G₂| * (A.test i).path.enteringExceptional jnext :=
                      add_le_add
                        (mul_le_mul_of_nonneg_right (le_abs_self G₂) hnextScale)
                        (mul_le_mul_of_nonneg_right (le_abs_self G₂) hexceptional))
            have hchildLog := hphase₂ i t.sign t.band hnext z hz hreadyB hreadyPhase₂
              (((L₂ i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z)
              hrawGrowthAbs
            have hnorm := sum_norm_le_exp_of_logPlusNorm hchildLog
            have hExpRewrite :
                Real.exp ((1 / 4 : ℝ) * S + |G₂|) =
                  childMajorant₂ uIndex wIndex aIndex * Real.exp ((1 / 4 : ℝ) * S) := by
              simp [childMajorant₂, uIndex, wIndex, aIndex, hlast, Real.exp_add, mul_comm]
            calc
              _ = ‖((L₂ i).raw t.sign
                    (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ := rfl
              _ ≤ Real.exp ((1 / 4 : ℝ) * S + |G₂|) := hnorm
              _ = childMajorant₂ uIndex wIndex aIndex *
                    Real.exp ((1 / 4 : ℝ) * S) := hExpRewrite
        have hweighted := weighted_child_jet_norm_le_of_bound (E i) t a word z
          (hweightMajorant_nonneg uIndex wIndex aIndex)
          (hchildMajorant₂_nonneg uIndex wIndex aIndex)
          hS hmargin hweightFor
          (fun v => ((L₂ i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet v z)
          hchildNorm
        let childLabel₂ : PacketLabel m := PacketLabel.child t.band t.prefixValues a
        let childRep₂ := localChild₂ i z hp ⟨a, ha₂⟩
        have hchildInput₂ : (A.test i).input z ∈
            (T₂.atlas.raw t'.sign
              (PacketLabel.child t'.band t'.prefixValues a)).domain childRep₂ := by
          exact (localChildSpec₂ i z hp ⟨a, ha₂⟩).1 (localMem₂ i z hp)
        have hchildTag₂ : (T₂.atlas.raw t'.sign
            (PacketLabel.child t'.band t'.prefixValues a)).tag childRep₂ =
              ((L₂ i).raw t.sign childLabel₂).lift := by
          simpa [childLabel₂, t'] using (localChildSpec₂ i z hp ⟨a, ha₂⟩).2
        have hchildEvalJet₂ (v : List (ComplexDerivativeSlot (n + k))) :
            ((L₂ i).raw t.sign childLabel₂).jet v z =
              complexIndependentJet v
                (fun x => (T₂.atlas.raw t'.sign
                  (PacketLabel.child t'.band t'.prefixValues a)).value childRep₂ x)
                ((A.test i).input z) := by
          exact evaluation_jet_at_representative ((L₂ i).raw t.sign childLabel₂)
            (hChildDomL₂ a ha₂) ⟨childRep₂, hchildInput₂, by simpa [t'] using hchildTag₂⟩ v
        let weightFun₂ : ComplexSpace (n + k) → ℂ := fun x =>
          Complex.exp (-(a : ℂ) * Complex.exp
            ((C.logarithm t'.sign t'.band t'.band).value (localRate₂ i z hp) x))
        let childFun₂ : ComplexSpace (n + k) → ℂ := fun x =>
          (T₂.atlas.raw t'.sign (PacketLabel.child t'.band t'.prefixValues a)).value childRep₂ x
        have hlogSmooth₂ : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun x => (C.logarithm t'.sign t'.band t'.band).value (localRate₂ i z hp) x)
            (localWin₂ i z hp) :=
          ((C.logarithm t'.sign t'.band t'.band).smooth (localRate₂ i z hp)).mono
            (localLogDom₂ i z hp)
        have hweightSmooth₂ : ContDiffOn ℝ (⊤ : ℕ∞) weightFun₂ (localWin₂ i z hp) := by
          dsimp [weightFun₂]
          exact ((contDiffOn_const.mul hlogSmooth₂.cexp).cexp)
        have hchildSmooth₂ : ContDiffOn ℝ (⊤ : ℕ∞) childFun₂ (localWin₂ i z hp) := by
          dsimp [childFun₂]
          exact ((T₂.atlas.raw t'.sign
            (PacketLabel.child t'.band t'.prefixValues a)).smooth childRep₂).mono
              (localChildSpec₂ i z hp ⟨a, ha₂⟩).1
        have hweightJet₂ (v : List (ComplexDerivativeSlot (n + k))) :
            complexIndependentJet v weightFun₂ ((A.test i).input z) =
              transitionWeightJet (E i) t.sign t.band a v z := by
          apply sum_local_weight_jet (E := E i) t.sign t.band a z hzdom
            (localRate₂ i z hp) ?_ ?_ v
          · simpa [t'] using localLogTag₂ i z hp
          · exact localLogDom₂ i z hp (localMem₂ i z hp)
        have hprod₂ := complexIndependentJet_mul_all_explicit word weightFun₂ childFun₂
          (localWin₂ i z hp) (localOpen₂ i z hp)
          (fun v x hx => ((independentJet_smooth (localOpen₂ i z hp) hweightSmooth₂ v).contDiffAt
            ((localOpen₂ i z hp).mem_nhds hx)).differentiableAt (by simp))
          (fun v x hx => ((independentJet_smooth (localOpen₂ i z hp) hchildSmooth₂ v).contDiffAt
            ((localOpen₂ i z hp).mem_nhds hx)).differentiableAt (by simp))
          ((A.test i).input z) (localMem₂ i z hp)
        have hprodJet₂ :
            complexIndependentJet word (fun x => weightFun₂ x * childFun₂ x)
              ((A.test i).input z) =
            ((wordSplits word).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a qp.1 z *
                ((L₂ i).raw t.sign childLabel₂).jet qp.2 z).sum := by
          rw [hprod₂]
          apply congrArg List.sum
          apply List.map_congr_left
          intro qp hqp
          rw [hweightJet₂ qp.1, ← hchildEvalJet₂ qp.2]
        have htermFun₂ :
            (fun x => if hh : a ∈ tr₂.truncation.terms then
              Complex.exp (-(a : ℂ) * Complex.exp
                ((C.logarithm t'.sign t'.band t'.band).value (localRate₂ i z hp) x)) *
              (T₂.atlas.raw t'.sign (PacketLabel.child t'.band t'.prefixValues a)).value
                (localChild₂ i z hp ⟨a, hh⟩) x else 0) = fun x => weightFun₂ x * childFun₂ x := by
          funext x
          simp [ha₂, weightFun₂, childFun₂, childRep₂]
        rw [htermFun₂, hprodJet₂]
        simpa [extraEntry₂, uIndex, wIndex, aIndex] using hweighted
      have hwIndex : wIndex ∈ IwordFinset := by
        change wIndex ∈ W.derivatives.attach
        exact Finset.mem_attach _ _
      have hGlobalExtra₁ :
          (∑ a : Ichild uIndex, extraEntry₁ uIndex wIndex a) ≤ extraTotal₁ := by
        have hword := Finset.single_le_sum
          (f := fun w : Iword =>
            (Finset.univ : Finset (Ichild uIndex)).sum fun a => extraEntry₁ uIndex w a)
          (fun w _ => Finset.sum_nonneg fun a _ => hextraEntry₁_nonneg uIndex w a)
          hwIndex
        have houter := Finset.single_le_sum
          (f := fun u : Itrans => IwordFinset.sum fun w =>
            (Finset.univ : Finset (Ichild u)).sum fun a => extraEntry₁ u w a)
          (fun u _ => Finset.sum_nonneg fun w _ =>
            Finset.sum_nonneg fun a _ => hextraEntry₁_nonneg u w a) huIndex
        dsimp [extraTotal₁]
        exact hword.trans houter
      have hGlobalExtra₂ :
          (∑ a : Ichild uIndex, extraEntry₂ uIndex wIndex a) ≤ extraTotal₂ := by
        have hword := Finset.single_le_sum
          (f := fun w : Iword =>
            (Finset.univ : Finset (Ichild uIndex)).sum fun a => extraEntry₂ uIndex w a)
          (fun w _ => Finset.sum_nonneg fun a _ => hextraEntry₂_nonneg uIndex w a)
          hwIndex
        have houter := Finset.single_le_sum
          (f := fun u : Itrans => IwordFinset.sum fun w =>
            (Finset.univ : Finset (Ichild u)).sum fun a => extraEntry₂ u w a)
          (fun u _ => Finset.sum_nonneg fun w _ =>
            Finset.sum_nonneg fun a _ => hextraEntry₂_nonneg u w a) huIndex
        dsimp [extraTotal₂]
        exact hword.trans houter
      let extraSet₁ := tr₁.truncation.terms.filter (fun a => a ∉ τ.terms)
      let extraSet₂ := tr₂.truncation.terms.filter (fun a => a ∉ τ.terms)
      let sourceWeight₁ : ℝ → ℝ := fun a =>
        if h : a ∈ sumSourceChildren T₁.atlas T₂.atlas t then
          extraEntry₁ uIndex wIndex ⟨a, h⟩ else 0
      let sourceWeight₂ : ℝ → ℝ := fun a =>
        if h : a ∈ sumSourceChildren T₁.atlas T₂.atlas t then
          extraEntry₂ uIndex wIndex ⟨a, h⟩ else 0
      let extraTerm₁ (a : ℝ) : ℂ := complexIndependentJet word
        (fun x => if h : a ∈ tr₁.truncation.terms then
          Complex.exp (-(a : ℂ) * Complex.exp
            ((C.logarithm t'.sign t'.band t'.band).value (localRate₁ i z hp) x)) *
          (T₁.atlas.raw t'.sign (PacketLabel.child t'.band t'.prefixValues a)).value
            (localChild₁ i z hp ⟨a, h⟩) x else 0) ((A.test i).input z)
      let extraTerm₂ (a : ℝ) : ℂ := complexIndependentJet word
        (fun x => if h : a ∈ tr₂.truncation.terms then
          Complex.exp (-(a : ℂ) * Complex.exp
            ((C.logarithm t'.sign t'.band t'.band).value (localRate₂ i z hp) x)) *
          (T₂.atlas.raw t'.sign (PacketLabel.child t'.band t'.prefixValues a)).value
            (localChild₂ i z hp ⟨a, h⟩) x else 0) ((A.test i).input z)
      have hsourceSubset₁ : extraSet₁ ⊆ sumSourceChildren T₁.atlas T₂.atlas t := by
        intro a ha
        exact hTermSource₁ a (Finset.mem_filter.mp ha).1
      have hsourceSubset₂ : extraSet₂ ⊆ sumSourceChildren T₁.atlas T₂.atlas t := by
        intro a ha
        exact hTermSource₂ a (Finset.mem_filter.mp ha).1
      have hsourceWeight₁_nonneg (a : ℝ) : 0 ≤ sourceWeight₁ a := by
        by_cases ha : a ∈ sumSourceChildren T₁.atlas T₂.atlas t
        · simpa [sourceWeight₁, ha] using
            (hextraEntry₁_nonneg uIndex wIndex ⟨a, ha⟩)
        · simp [sourceWeight₁, ha]
      have hsourceWeight₂_nonneg (a : ℝ) : 0 ≤ sourceWeight₂ a := by
        by_cases ha : a ∈ sumSourceChildren T₁.atlas T₂.atlas t
        · simpa [sourceWeight₂, ha] using
            (hextraEntry₂_nonneg uIndex wIndex ⟨a, ha⟩)
        · simp [sourceWeight₂, ha]
      have hsourceSum₁ :
          (∑ a ∈ sumSourceChildren T₁.atlas T₂.atlas t, sourceWeight₁ a) =
            ∑ a : Ichild uIndex, extraEntry₁ uIndex wIndex a := by
        symm
        exact subtypeSum_eq_sum (sumSourceChildren T₁.atlas T₂.atlas t)
          (fun a : Ichild uIndex => extraEntry₁ uIndex wIndex a) sourceWeight₁
          (by intro a; simp [sourceWeight₁])
      have hsourceSum₂ :
          (∑ a ∈ sumSourceChildren T₁.atlas T₂.atlas t, sourceWeight₂ a) =
            ∑ a : Ichild uIndex, extraEntry₂ uIndex wIndex a := by
        symm
        exact subtypeSum_eq_sum (sumSourceChildren T₁.atlas T₂.atlas t)
          (fun a : Ichild uIndex => extraEntry₂ uIndex wIndex a) sourceWeight₂
          (by intro a; simp [sourceWeight₂])
      have hsourceSubsetSum₁ :
          (∑ a ∈ extraSet₁, sourceWeight₁ a) ≤
            ∑ a ∈ sumSourceChildren T₁.atlas T₂.atlas t, sourceWeight₁ a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsourceSubset₁
          (fun a _ _ => hsourceWeight₁_nonneg a)
      have hsourceSubsetSum₂ :
          (∑ a ∈ extraSet₂, sourceWeight₂ a) ≤
            ∑ a ∈ sumSourceChildren T₁.atlas T₂.atlas t, sourceWeight₂ a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsourceSubset₂
          (fun a _ _ => hsourceWeight₂_nonneg a)
      have hentry₁ (a : ℝ) (ha : a ∈ extraSet₁) :
          extraEntry₁ uIndex wIndex
            ⟨a, hTermSource₁ a (Finset.mem_filter.mp ha).1⟩ = sourceWeight₁ a := by
        simp [sourceWeight₁, hsourceSubset₁ ha]
      have hentry₂ (a : ℝ) (ha : a ∈ extraSet₂) :
          extraEntry₂ uIndex wIndex
            ⟨a, hTermSource₂ a (Finset.mem_filter.mp ha).1⟩ = sourceWeight₂ a := by
        simp [sourceWeight₂, hsourceSubset₂ ha]
      have htermBound₁ (a : ℝ) (ha : a ∈ extraSet₁) :
          ‖extraTerm₁ a‖ ≤ sourceWeight₁ a * Real.exp (-t.budget * S) := by
        calc
          _ ≤ extraEntry₁ uIndex wIndex
              ⟨a, hTermSource₁ a (Finset.mem_filter.mp ha).1⟩ *
                Real.exp (-t.budget * S) := by
                  simpa [extraTerm₁, extraSet₁] using hRemExtra₁ a ha
          _ = _ := by rw [hentry₁ a ha]
      have htermBound₂ (a : ℝ) (ha : a ∈ extraSet₂) :
          ‖extraTerm₂ a‖ ≤ sourceWeight₂ a * Real.exp (-t.budget * S) := by
        calc
          _ ≤ extraEntry₂ uIndex wIndex
              ⟨a, hTermSource₂ a (Finset.mem_filter.mp ha).1⟩ *
                Real.exp (-t.budget * S) := by
                  simpa [extraTerm₂, extraSet₂] using hRemExtra₂ a ha
          _ = _ := by rw [hentry₂ a ha]
      have hNormExtra₁ : ‖extraSet₁.sum extraTerm₁‖ ≤ extraTotal₁ *
          Real.exp (-t.budget * S) := by
        calc
          _ ≤ ∑ a ∈ extraSet₁, ‖extraTerm₁ a‖ := norm_sum_le _ _
          _ ≤ ∑ a ∈ extraSet₁, sourceWeight₁ a * Real.exp (-t.budget * S) :=
            Finset.sum_le_sum fun a ha => htermBound₁ a ha
          _ = (∑ a ∈ extraSet₁, sourceWeight₁ a) * Real.exp (-t.budget * S) := by
            rw [← Finset.sum_mul]
          _ ≤ (∑ a ∈ sumSourceChildren T₁.atlas T₂.atlas t, sourceWeight₁ a) *
              Real.exp (-t.budget * S) :=
            mul_le_mul_of_nonneg_right hsourceSubsetSum₁ (Real.exp_nonneg _)
          _ = (∑ a : Ichild uIndex, extraEntry₁ uIndex wIndex a) *
              Real.exp (-t.budget * S) := by rw [hsourceSum₁]
          _ ≤ extraTotal₁ * Real.exp (-t.budget * S) :=
            mul_le_mul_of_nonneg_right hGlobalExtra₁ (Real.exp_nonneg _)
      have hNormExtra₂ : ‖extraSet₂.sum extraTerm₂‖ ≤ extraTotal₂ *
          Real.exp (-t.budget * S) := by
        calc
          _ ≤ ∑ a ∈ extraSet₂, ‖extraTerm₂ a‖ := norm_sum_le _ _
          _ ≤ ∑ a ∈ extraSet₂, sourceWeight₂ a * Real.exp (-t.budget * S) :=
            Finset.sum_le_sum fun a ha => htermBound₂ a ha
          _ = (∑ a ∈ extraSet₂, sourceWeight₂ a) * Real.exp (-t.budget * S) := by
            rw [← Finset.sum_mul]
          _ ≤ (∑ a ∈ sumSourceChildren T₁.atlas T₂.atlas t, sourceWeight₂ a) *
              Real.exp (-t.budget * S) :=
            mul_le_mul_of_nonneg_right hsourceSubsetSum₂ (Real.exp_nonneg _)
          _ = (∑ a : Ichild uIndex, extraEntry₂ uIndex wIndex a) *
              Real.exp (-t.budget * S) := by rw [hsourceSum₂]
          _ ≤ extraTotal₂ * Real.exp (-t.budget * S) :=
            mul_le_mul_of_nonneg_right hGlobalExtra₂ (Real.exp_nonneg _)
      have hremEq : remFun i word z = tr₁.remainder i word z + tr₂.remainder i word z +
          extraSet₁.sum extraTerm₁ + extraSet₂.sum extraTerm₂ := by
        simp [remFun, dif_pos hp, extraSet₁, extraSet₂, extraTerm₁, extraTerm₂]
      rw [hremEq]
      calc
        _ ≤ ‖tr₁.remainder i word z + tr₂.remainder i word z +
              extraSet₁.sum extraTerm₁‖ + ‖extraSet₂.sum extraTerm₂‖ := norm_add_le _ _
        _ ≤ (‖tr₁.remainder i word z + tr₂.remainder i word z‖ +
              ‖extraSet₁.sum extraTerm₁‖) + ‖extraSet₂.sum extraTerm₂‖ := by
            calc
              _ = ‖extraSet₂.sum extraTerm₂‖ +
                    ‖tr₁.remainder i word z + tr₂.remainder i word z +
                      extraSet₁.sum extraTerm₁‖ := by ring
              _ ≤ ‖extraSet₂.sum extraTerm₂‖ +
                    (‖tr₁.remainder i word z + tr₂.remainder i word z‖ +
                      ‖extraSet₁.sum extraTerm₁‖) :=
                by
                  have htriangle :
                      ‖tr₁.remainder i word z + tr₂.remainder i word z +
                          extraSet₁.sum extraTerm₁‖ ≤
                        ‖tr₁.remainder i word z + tr₂.remainder i word z‖ +
                          ‖extraSet₁.sum extraTerm₁‖ := norm_add_le _ _
                  nlinarith
              _ = _ := by ring
        _ ≤ ((|TB₁.transitionConstant| + |TB₂.transitionConstant|) *
              Real.exp (-t.budget * S) + extraTotal₁ * Real.exp (-t.budget * S)) +
                extraTotal₂ * Real.exp (-t.budget * S) := by
            exact add_le_add (add_le_add hRemPair hNormExtra₁) hNormExtra₂
        _ = Kout * Real.exp (-t.budget * S) := by
            dsimp [Kout, S]
            ring
  }, rfl⟩
  intro a ha
  exact ((τ.exact_terms a).mp ha).2

/-- Project the transition estimate for the fixed finite request.
Source: 04-calculus.tex:245–313. -/
theorem sumTransitions_with_canonical_exists :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L₁ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas (E a))
        (L₂ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas (E a))
        (Ls : ∀ a, TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) (E a)),
        (∀ a, SumEvalSpec (L₁ a) (L₂ a) (Ls a)) →
        TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A E B L₁ →
        TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A E B L₂ →
        ∀ K : ℝ, PacketLabelGrowth A E (sumLeafDemand T₁ T₂ R hR) K →
          TailLabelGrowth (summandRequest T₁.atlas T₂.atlas R) (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A L₁
            (T₁.growth (summandRequest T₁.atlas T₂.atlas R) K) →
          TailLabelGrowth (summandRequest T₁.atlas T₂.atlas R) (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A L₂
            (T₂.growth (summandRequest T₁.atlas T₂.atlas R) K) →
          need R K ≤ R.minimumSideWeight →
          (sumLeafDemand T₁ T₂ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p π R).transitions,
              { tr : TailTransitionOn (tailRequested p π R)
                  (sumAtlas T₁.atlas T₂.atlas) A E Ls t H K' //
                tr.truncation = sourcePrefixTruncation (sumAtlas T₁.atlas T₂.atlas).tree
                  t.sign t.band t.prefixValues t.budget }) := by
  obtain ⟨need, raised, _, -, transitions⟩ := sumTransitions_canonical_backstep T₁ T₂
  exact ⟨need, raised, transitions⟩

/-- The sum transition estimate obtained by forgetting only the stored canonical
truncation identity. Source: 04-calculus.tex:280–313. -/
theorem sumTransitions_backstep :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      (NeedBeforeCeiling need ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L₁ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas (E a))
        (L₂ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas (E a))
        (Ls : ∀ a, TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) (E a)),
        (∀ a, SumEvalSpec (L₁ a) (L₂ a) (Ls a)) →
        TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A E B L₁ →
        TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A E B L₂ →
        ∀ K : ℝ, PacketLabelGrowth A E (sumLeafDemand T₁ T₂ R hR) K →
          TailLabelGrowth (summandRequest T₁.atlas T₂.atlas R) (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A L₁
            (T₁.growth (summandRequest T₁.atlas T₂.atlas R) K) →
          TailLabelGrowth (summandRequest T₁.atlas T₂.atlas R) (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A L₂
            (T₂.growth (summandRequest T₁.atlas T₂.atlas R) K) →
          need R K ≤ R.minimumSideWeight →
          (sumLeafDemand T₁ T₂ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p π R).transitions,
              TailTransitionOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) A E Ls t H K')) := by
  obtain ⟨need, hneed, hback, hceil, supply⟩ := sumTransitions_canonical_backstep T₁ T₂
  refine ⟨need, hneed, hback, hceil, ?_⟩
  intro R hR W ι A E B L₁ L₂ Ls hSum TB₁ TB₂ K hK hG₁ hG₂ hside hW
  obtain ⟨H, hH, K', ⟨tr⟩⟩ := supply R hR A E B L₁ L₂ Ls hSum
    TB₁ TB₂ K hK hG₁ hG₂ hside hW
  exact ⟨H, hH, K', ⟨fun t ht => (tr t ht).val⟩⟩

/-- Project the transition estimate for the fixed finite request.
Source: 04-calculus.tex:245–313. -/
theorem sumTransitions_exists :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L₁ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas (E a))
        (L₂ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas (E a))
        (Ls : ∀ a, TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) (E a)),
        (∀ a, SumEvalSpec (L₁ a) (L₂ a) (Ls a)) →
        TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A E B L₁ →
        TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A E B L₂ →
        ∀ K : ℝ, PacketLabelGrowth A E (sumLeafDemand T₁ T₂ R hR) K →
          TailLabelGrowth (summandRequest T₁.atlas T₂.atlas R) (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A L₁
            (T₁.growth (summandRequest T₁.atlas T₂.atlas R) K) →
          TailLabelGrowth (summandRequest T₁.atlas T₂.atlas R) (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A L₂
            (T₂.growth (summandRequest T₁.atlas T₂.atlas R) K) →
          need R K ≤ R.minimumSideWeight →
          (sumLeafDemand T₁ T₂ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p π R).transitions,
              TailTransitionOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) A E Ls t H K') := by
  obtain ⟨need, raised, _, -, transitions⟩ := sumTransitions_backstep T₁ T₂
  exact ⟨need, raised, transitions⟩

end

end Hilbert16.OwningSymbols
