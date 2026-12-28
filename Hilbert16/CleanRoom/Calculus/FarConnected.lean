import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
/-! # The far region is connected

In logarithmic coordinates the conditions on one free scale, for given later scales, describe a nonempty
interval once the level is large: a scale below a leading child has room between the gap to the next scale
and the cap. Adding the scales one by one from the last to the first keeps the region connected.
Source: `02-flags.tex:51–71,305–322,467–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

/-- An open set over a connected base in the other coordinates is connected when its fibres in one coordinate
are nonempty intervals. -/
theorem isPreconnected_of_fibres {k : ℕ} {R B : Set (Fin k → ℝ)} (s : Fin k) (opened : IsOpen R) (sub : R ⊆ B)
    (base : IsPreconnected B) (moves : ∀ L ∈ B, ∀ t, Function.update L s t ∈ B)
    (hit : ∀ L ∈ B, ∃ t, Function.update L s t ∈ R)
    (segment : ∀ (L : Fin k → ℝ) t₁ t₂, Function.update L s t₁ ∈ R → Function.update L s t₂ ∈ R →
      ∀ t ∈ uIcc t₁ t₂, Function.update L s t ∈ R) : IsPreconnected R := by
  have continuousAt_ (t : ℝ) : Continuous fun L : Fin k → ℝ => Function.update L s t :=
    continuous_id.update s continuous_const
  have line (L : Fin k → ℝ) : Continuous fun t : ℝ => Function.update L s t := continuous_const.update s continuous_id
  intro U V openU openV cover hitU hitV
  let shadow (W : Set (Fin k → ℝ)) : Set (Fin k → ℝ) := {L | ∃ t, Function.update L s t ∈ R ∩ W}
  have shadowOpen {W : Set (Fin k → ℝ)} (hW : IsOpen W) : IsOpen (shadow W) := by
    have : shadow W = ⋃ t : ℝ, (fun L => Function.update L s t) ⁻¹' (R ∩ W) := by
      ext L
      simp only [shadow, mem_setOf_eq, mem_iUnion, mem_preimage]
    rw [this]
    exact isOpen_iUnion fun t => (opened.inter hW).preimage (continuousAt_ t)
  have lift {W : Set (Fin k → ℝ)} (h : (R ∩ W).Nonempty) : (B ∩ shadow W).Nonempty := by
    obtain ⟨L, inR, inW⟩ := h
    exact ⟨L, sub inR, L s, by rw [Function.update_eq_self]; exact ⟨inR, inW⟩⟩
  obtain ⟨L, _, ⟨t₁, r₁, u₁⟩, t₂, r₂, v₂⟩ := base (shadow U) (shadow V) (shadowOpen openU) (shadowOpen openV)
    (fun L hL => by
      obtain ⟨t, ht⟩ := hit L hL
      rcases cover ht with h | h
      · exact Or.inl ⟨t, ht, h⟩
      · exact Or.inr ⟨t, ht, h⟩) (lift hitU) (lift hitV)
  have connected : IsPreconnected ((fun t => Function.update L s t) '' uIcc t₁ t₂) :=
    isPreconnected_uIcc.image _ (line L).continuousOn
  have within : (fun t => Function.update L s t) '' uIcc t₁ t₂ ⊆ R := by
    rintro _ ⟨t, ht, rfl⟩
    exact segment L t₁ t₂ r₁ r₂ t ht
  obtain ⟨x, hx, hU, hV⟩ := connected U V openU openV (within.trans cover)
    ⟨_, ⟨t₁, left_mem_uIcc, rfl⟩, u₁⟩ ⟨_, ⟨t₂, right_mem_uIcc, rfl⟩, v₂⟩
  exact ⟨x, within hx, hU, hV⟩

variable {m k : ℕ} {F : FlagSignature m k}

/-- The conditions on one free logarithm in terms of the later ones. The cap keeps room for the gaps of
the free nodes above it. -/
private structure Level (F : FlagSignature m k) (T : ℝ) (i : Fin k) (L : Fin k → ℝ) : Prop where
  large : T < L i
  gap : ∀ r, (F.freeNode r).val = (F.freeNode i).val + 1 → T < L i - L r
  tower : ∀ (t : Fin k) (h : (F.freeNode i).val + 1 < m), succNode (F.freeNode i) h ∉ range F.freeNode →
    descendant (F := F) (succNode (F.freeNode i) h) (chainLength (F := F) (succNode (F.freeNode i) h)) =
      F.freeNode t → ((Real.exp^[chainLength (F := F) (succNode (F.freeNode i) h) - 1]) (Real.exp (L t) ^ 2)) ^ 2 < L i
  cap : ∀ (d : Fin m) (e c : Fin k), (F.freeNode e).val = d.val + 1 → LeadingChild F d (F.freeNode c) →
    e ≤ i → i < c → T * (L i - L c) + ((F.freeNode i).val - (F.freeNode e).val : ℝ) * T ^ 2 < Real.exp (L c)

private theorem terminal_after {i t : Fin k} (h : (F.freeNode i).val + 1 < m)
    (last : descendant (F := F) (succNode (F.freeNode i) h) (chainLength (F := F) (succNode (F.freeNode i) h)) =
      F.freeNode t) : i < t := by
  have := descendant_ge (F := F) (succNode (F.freeNode i) h) (chainLength (F := F) (succNode (F.freeNode i) h))
  rw [last] at this
  exact F.freeNode.lt_iff_lt.mp ((succNode_lt _ h).trans_le this)

private theorem next_after {i r : Fin k} (h : (F.freeNode r).val = (F.freeNode i).val + 1) : i < r :=
  F.freeNode.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))

/-- The conditions of a level read its own coordinate and the later ones. -/
private theorem Level.congr {T : ℝ} {i : Fin k} {L L' : Fin k → ℝ} (same : ∀ j, i ≤ j → L j = L' j)
    (h : Level F T i L) : Level F T i L' := by
  refine ⟨by rw [← same i le_rfl]; exact h.large, fun r next => ?_, fun t lt dep last => ?_, fun d e c a b ei ic => ?_⟩
  · rw [← same i le_rfl, ← same r (next_after next).le]
    exact h.gap r next
  · rw [← same i le_rfl, ← same t (terminal_after lt last).le]
    exact h.tower t lt dep last
  · rw [← same i le_rfl, ← same c ic.le]
    exact h.cap d e c a b ei ic

private theorem isOpen_level (F : FlagSignature m k) (T : ℝ) (i : Fin k) : IsOpen {L | Level F T i L} := by
  have eq : {L : Fin k → ℝ | Level F T i L} = {L | T < L i} ∩
      ((⋂ r : Fin k, {L | (F.freeNode r).val = (F.freeNode i).val + 1 → T < L i - L r}) ∩
      ((⋂ t : Fin k, {L | ∀ h : (F.freeNode i).val + 1 < m, succNode (F.freeNode i) h ∉ range F.freeNode →
        descendant (F := F) (succNode (F.freeNode i) h) (chainLength (F := F) (succNode (F.freeNode i) h)) =
          F.freeNode t →
            ((Real.exp^[chainLength (F := F) (succNode (F.freeNode i) h) - 1]) (Real.exp (L t) ^ 2)) ^ 2 < L i}) ∩
      ⋂ d : Fin m, ⋂ e : Fin k, ⋂ c : Fin k, {L | (F.freeNode e).val = d.val + 1 → LeadingChild F d (F.freeNode c) →
        e ≤ i → i < c → T * (L i - L c) + ((F.freeNode i).val - (F.freeNode e).val : ℝ) * T ^ 2 < Real.exp (L c)})) := by
    ext L
    simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
    exact ⟨fun h => ⟨h.large, h.gap, h.tower, h.cap⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  have imp {p : Prop} {s : Set (Fin k → ℝ)} (hs : IsOpen s) : IsOpen {L | p → L ∈ s} := by
    by_cases h : p
    · have same : {L | p → L ∈ s} = s := by
        ext L
        exact ⟨fun a => a h, fun a _ => a⟩
      rw [same]
      exact hs
    · simp only [h, false_imp_iff, setOf_true]
      exact isOpen_univ
  rw [eq]
  refine (isOpen_lt continuous_const (continuous_apply i)).inter ((isOpen_iInter_of_finite fun r => imp ?_).inter
    ((isOpen_iInter_of_finite fun t => ?_).inter (isOpen_iInter_of_finite fun d => isOpen_iInter_of_finite fun e =>
      isOpen_iInter_of_finite fun c => imp (imp (imp (imp ?_))))))
  · exact isOpen_lt continuous_const ((continuous_apply i).sub (continuous_apply r))
  · by_cases h : (F.freeNode i).val + 1 < m
    · simp only [h, forall_true_left]
      refine imp (imp ?_)
      refine isOpen_lt (Continuous.pow ?_ 2) (continuous_apply i)
      exact (Real.continuous_exp.iterate _).comp ((Real.continuous_exp.comp (continuous_apply t)).pow 2)
    · simp only [h, IsEmpty.forall_iff, setOf_true]
      exact isOpen_univ
  · exact isOpen_lt ((continuous_const.mul ((continuous_apply i).sub (continuous_apply c))).add continuous_const)
      (Real.continuous_exp.comp (continuous_apply c))

/-- The next scale has room above the later ones. -/
private theorem level_hit {S : FlagSequence F} (sat : Saturated S) {T : ℝ} (nonneg : 0 ≤ T)
    (big : (m : ℝ) * T ^ 2 < Real.exp T) (i : Fin k) {L : Fin k → ℝ} (later : ∀ j, i < j → Level F T j L) :
    ∃ t, Level F T i (Function.update L i t) := by
  classical
  have at_ (t : ℝ) : Function.update L i t i = t := Function.update_self i t L
  have off (t : ℝ) {j : Fin k} (h : i < j) : Function.update L i t j = L j := Function.update_of_ne h.ne' t L
  by_cases capped : ∃ (d : Fin m) (e c : Fin k), (F.freeNode e).val = d.val + 1 ∧ LeadingChild F d (F.freeNode c) ∧
      e ≤ i ∧ i < c
  · -- the next node is free
    obtain ⟨d₀, e₀, c₀, first, lead, ei, ic⟩ := capped
    have nodes : (F.freeNode e₀).val ≤ (F.freeNode i).val := Fin.le_def.mp (F.freeNode.le_iff_le.mpr ei)
    have inner : (F.freeNode i).val < (F.freeNode c₀).val := Fin.lt_def.mp (F.freeNode.lt_iff_lt.mpr ic)
    have lt : (F.freeNode i).val + 1 < m := by have := (F.freeNode c₀).isLt; omega
    obtain ⟨r, hr⟩ := free_of_between_leading sat lead.1 first (mem_range_self e₀) lead
      (e := succNode (F.freeNode i) lt) (Fin.lt_def.mpr (by change d₀.val < (F.freeNode i).val + 1; omega))
      (Fin.le_def.mpr (by change (F.freeNode i).val + 1 ≤ _; omega))
    have next : (F.freeNode r).val = (F.freeNode i).val + 1 := by rw [hr]; rfl
    have ir := next_after next
    have caps (d : Fin m) (e c : Fin k) : ∀ᶠ t in 𝓝[>] (L r + T), (F.freeNode e).val = d.val + 1 →
        LeadingChild F d (F.freeNode c) → e ≤ i → i < c →
          T * (t - L c) + ((F.freeNode i).val - (F.freeNode e).val : ℝ) * T ^ 2 < Real.exp (L c) := by
      by_cases h : (F.freeNode e).val = d.val + 1 ∧ LeadingChild F d (F.freeNode c) ∧ e ≤ i ∧ i < c
      · obtain ⟨a, b, ei', ic'⟩ := h
        have edge : T * (L r + T - L c) + ((F.freeNode i).val - (F.freeNode e).val : ℝ) * T ^ 2 < Real.exp (L c) := by
          have nodeR : ((F.freeNode r).val : ℝ) = (F.freeNode i).val + 1 := by exact_mod_cast next
          rcases eq_or_ne r c with same | ne
          · subst same
            have low := (later r ic').large
            have count : ((F.freeNode i).val - (F.freeNode e).val + 1 : ℝ) ≤ m := by
              have h₁ : (F.freeNode i).val + 1 ≤ m := lt.le
              have h₂ : ((F.freeNode i).val : ℝ) + 1 ≤ m := by exact_mod_cast h₁
              have h₃ : (0 : ℝ) ≤ (F.freeNode e).val := Nat.cast_nonneg _
              linarith
            calc T * (L r + T - L r) + ((F.freeNode i).val - (F.freeNode e).val : ℝ) * T ^ 2 =
                  ((F.freeNode i).val - (F.freeNode e).val + 1 : ℝ) * T ^ 2 := by ring
              _ ≤ m * T ^ 2 := mul_le_mul_of_nonneg_right count (sq_nonneg T)
              _ < Real.exp T := big
              _ < Real.exp (L r) := Real.exp_lt_exp.mpr low
          · have rc : r < c := by
              refine lt_of_le_of_ne ?_ ne
              have h₁ := Fin.lt_def.mp (F.freeNode.lt_iff_lt.mpr ic')
              exact F.freeNode.le_iff_le.mp (Fin.le_def.mpr (by omega))
            have h := (later r ir).cap d e c a b (ei'.trans ir.le) rc
            rw [nodeR] at h
            linarith
        have continuous : Continuous fun t : ℝ => T * (t - L c) + ((F.freeNode i).val - (F.freeNode e).val : ℝ) * T ^ 2 := by
          fun_prop
        have near : ∀ᶠ t in 𝓝 (L r + T),
            T * (t - L c) + ((F.freeNode i).val - (F.freeNode e).val : ℝ) * T ^ 2 < Real.exp (L c) :=
          continuous.continuousAt.eventually (gt_mem_nhds edge)
        exact (near.filter_mono nhdsWithin_le_nhds).mono fun _ ht _ _ _ _ => ht
      · exact Eventually.of_forall fun _ a b c' d' => absurd ⟨a, b, c', d'⟩ h
    obtain ⟨t, all, above⟩ := ((eventually_all.mpr fun d => eventually_all.mpr fun e => eventually_all.mpr fun c =>
      caps d e c).and self_mem_nhdsWithin).exists
    have above' : L r + T < t := above
    refine ⟨t, ⟨by rw [at_]; linarith [(later r ir).large], fun r' next' => ?_, fun _ h dep => ?_,
      fun d e c a b ei' ic' => by rw [at_, off t ic']; exact all d e c a b ei' ic'⟩⟩
    · have : r' = r := F.freeNode.injective (Fin.ext (by omega))
      subst this
      rw [at_, off t ir]
      linarith
    · exact absurd ⟨r, hr⟩ dep
  · push Not at capped
    have low : ∀ᶠ t : ℝ in atTop, T < t := eventually_gt_atTop T
    have gaps : ∀ᶠ t : ℝ in atTop, ∀ r, T < t - L r := eventually_all.mpr fun r =>
      (eventually_gt_atTop (T + L r)).mono fun t ht => by linarith
    have towers : ∀ᶠ t : ℝ in atTop, ∀ (j : Fin k) (h : (F.freeNode i).val + 1 < m),
        ((Real.exp^[chainLength (F := F) (succNode (F.freeNode i) h) - 1]) (Real.exp (L j) ^ 2)) ^ 2 < t := by
      refine eventually_all.mpr fun j => ?_
      by_cases h : (F.freeNode i).val + 1 < m
      · filter_upwards [eventually_gt_atTop
          (((Real.exp^[chainLength (F := F) (succNode (F.freeNode i) h) - 1]) (Real.exp (L j) ^ 2)) ^ 2)] with t ht _
        exact ht
      · exact Eventually.of_forall fun _ h' => absurd h' h
    obtain ⟨t, h₁, h₂, h₃⟩ := (low.and (gaps.and towers)).exists
    refine ⟨t, ⟨by rw [at_]; exact h₁, fun r next => by rw [at_, off t (next_after next)]; exact h₂ r,
      fun j h dep last => by rw [at_, off t (terminal_after h last)]; exact h₃ j h,
      fun d e c a b ei ic => absurd ic (not_lt.mpr (capped d e c a b ei))⟩⟩

/-- The conditions of one level are convex in its own coordinate. -/
private theorem level_segment {T : ℝ} (nonneg : 0 ≤ T) (i : Fin k) (L : Fin k → ℝ) {t₁ t₂ : ℝ}
    (h₁ : Level F T i (Function.update L i t₁)) (h₂ : Level F T i (Function.update L i t₂)) {t : ℝ}
    (ht : t ∈ uIcc t₁ t₂) : Level F T i (Function.update L i t) := by
  have at_ (t : ℝ) : Function.update L i t i = t := Function.update_self i t L
  have off (t : ℝ) {j : Fin k} (h : i < j) : Function.update L i t j = L j := Function.update_of_ne h.ne' t L
  have low : min t₁ t₂ ≤ t := ht.1
  have high : t ≤ max t₁ t₂ := ht.2
  have lower {x : ℝ} (a : x < t₁) (b : x < t₂) : x < t := (lt_min a b).trans_le low
  refine ⟨?_, fun r next => ?_, fun j h dep last => ?_, fun d e c a b ei ic => ?_⟩
  · have a := h₁.large
    have b := h₂.large
    rw [at_] at a b ⊢
    exact lower a b
  · have a := h₁.gap r next
    have b := h₂.gap r next
    rw [at_, off _ (next_after next)] at a b ⊢
    have := lower (x := T + L r) (by linarith) (by linarith)
    linarith
  · have a := h₁.tower j h dep last
    have b := h₂.tower j h dep last
    rw [at_, off _ (terminal_after h last)] at a b ⊢
    exact lower a b
  · have a' := h₁.cap d e c a b ei ic
    have b' := h₂.cap d e c a b ei ic
    rw [at_, off _ ic] at a' b' ⊢
    rcases le_total t₁ t₂ with h | h
    · rw [max_eq_right h] at high
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right high (L c)) nonneg
      linarith
    · rw [max_eq_left h] at high
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right high (L c)) nonneg
      linarith

private theorem isPreconnected_levels {S : FlagSequence F} (sat : Saturated S) {T : ℝ} (nonneg : 0 ≤ T)
    (big : (m : ℝ) * T ^ 2 < Real.exp T) : ∀ n s, s + n = k →
      IsPreconnected {L : Fin k → ℝ | ∀ i : Fin k, s ≤ i.val → Level F T i L} := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have : {L : Fin k → ℝ | ∀ i : Fin k, s ≤ i.val → Level F T i L} = univ :=
      eq_univ_of_forall fun L i hi => absurd i.isLt (by omega)
    rw [this]
    exact isPreconnected_univ
  | succ n ih =>
    intro s hs
    let i : Fin k := ⟨s, by omega⟩
    have stay (L : Fin k → ℝ) (t : ℝ) {j : Fin k} (ij : i < j) (h : Level F T j L) :
        Level F T j (Function.update L i t) :=
      h.congr fun l jl => (Function.update_of_ne (ij.trans_le jl).ne' t L).symm
    have back (L : Fin k → ℝ) (t : ℝ) {j : Fin k} (ij : i < j) (h : Level F T j (Function.update L i t)) :
        Level F T j L :=
      h.congr fun l jl => Function.update_of_ne (ij.trans_le jl).ne' t L
    refine isPreconnected_of_fibres i ?_ (fun L (hL : ∀ j : Fin k, s ≤ j.val → Level F T j L) (j : Fin k)
      (hj : s + 1 ≤ j.val) => hL j (by omega)) (ih (s + 1) (by omega))
      (fun L hL t j hj => stay L t (Fin.lt_def.mpr hj) (hL j hj)) (fun L hL => ?_) (fun L t₁ t₂ h₁ h₂ t ht j hj => ?_)
    · have : {L : Fin k → ℝ | ∀ j : Fin k, s ≤ j.val → Level F T j L} =
          ⋂ j : Fin k, {L | s ≤ j.val → Level F T j L} := by
        ext L
        simp only [mem_setOf_eq, mem_iInter]
      rw [this]
      refine isOpen_iInter_of_finite fun j => ?_
      by_cases h : s ≤ j.val
      · simpa only [h, true_imp_iff] using isOpen_level F T j
      · simp only [h, false_imp_iff, setOf_true]
        exact isOpen_univ
    · obtain ⟨t, ht⟩ := level_hit sat nonneg big i (L := L) fun j hj => hL j (Fin.lt_def.mp hj)
      refine ⟨t, fun j hj => ?_⟩
      rcases eq_or_ne j i with rfl | ne
      · exact ht
      · have ij : i < j := lt_of_le_of_ne (Fin.le_def.mpr hj) ne.symm
        exact stay L t ij (hL j (Fin.lt_def.mp ij))
    · rcases eq_or_ne j i with rfl | ne
      · exact level_segment nonneg _ L (h₁ _ hj) (h₂ _ hj) ht
      · have ij : i < j := lt_of_le_of_ne (Fin.le_def.mpr hj) ne.symm
        exact stay L t ij (back L t₁ ij (h₁ j hj))

/-- The far regions of large levels are connected. Source: `02-flags.tex:51–71,305–322,467–493`. -/
theorem isPreconnected_farFree {S : FlagSequence F} (sat : Saturated S) :
    ∀ᶠ T in atTop, IsPreconnected (farFree F T) := by
  have grows : ∀ᶠ T : ℝ in atTop, (m : ℝ) * T ^ 2 < Real.exp T := by
    filter_upwards [(Real.tendsto_exp_div_pow_atTop 2).eventually_gt_atTop (m : ℝ), eventually_gt_atTop 0] with T h positive
    exact (lt_div_iff₀ (pow_pos positive 2)).mp h
  filter_upwards [grows, eventually_gt_atTop (0 : ℝ)] with T big positive
  have levels := isPreconnected_levels sat positive.le big k 0 (by omega)
  have eq : farFree F T = (fun L : Fin k → ℝ => (fun l => Real.exp (L l) : Space k)) ''
      {L : Fin k → ℝ | ∀ i : Fin k, 0 ≤ i.val → Level F T i L} := by
    ext p
    constructor
    · intro hp
      refine ⟨fun l => Real.log (p l), fun i _ => ⟨hp.2.1 i, hp.2.2.1 i, fun t h dep last => ?_,
        fun d e c first lead ei ic => ?_⟩, funext fun l => Real.exp_log (hp.1 l)⟩
      · have tower := hp.2.2.2.1 i t h dep last
        unfold towerX at tower
        rw [Real.exp_log (hp.1 t)]
        linarith
      · -- the gaps above the node add up
        have add : ∀ j (i : Fin k), (F.freeNode i).val = (F.freeNode e).val + j → i < c →
            Real.log (p i) + j * T ≤ Real.log (p e) := by
          intro j
          induction j with
          | zero =>
            intro i hi _
            have : i = e := F.freeNode.injective (Fin.ext (by omega))
            rw [this]
            simp
          | succ j ih =>
            intro i hi ic
            have below := Fin.lt_def.mp (F.freeNode.lt_iff_lt.mpr ic)
            obtain ⟨r, hr⟩ := free_of_between_leading sat lead.1 first (mem_range_self e) lead
              (e := ⟨(F.freeNode e).val + j, by have := (F.freeNode i).isLt; omega⟩)
              (Fin.lt_def.mpr (by change d.val < (F.freeNode e).val + j; omega))
              (Fin.le_def.mpr (by change (F.freeNode e).val + j ≤ _; omega))
            have place : (F.freeNode r).val = (F.freeNode e).val + j := by rw [hr]
            have rc : r < c := F.freeNode.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
            have h₁ := ih r place rc
            have h₂ := hp.2.2.1 r i (by omega)
            push_cast
            linarith
        have ec : e < c := ei.trans_lt ic
        have nodes : (F.freeNode e).val ≤ (F.freeNode i).val := Fin.le_def.mp (F.freeNode.le_iff_le.mpr ei)
        have total := add ((F.freeNode i).val - (F.freeNode e).val) i (by omega) ic
        rw [Nat.cast_sub nodes] at total
        have cap := hp.2.2.2.2 d e c first lead (F.freeNode.lt_iff_lt.mpr ec)
        have scaled := mul_le_mul_of_nonneg_left total positive.le
        rw [Real.exp_log (hp.1 c)]
        linarith
    · rintro ⟨L, hL, rfl⟩
      have level (i : Fin k) := hL i (Nat.zero_le _)
      refine ⟨fun l => Real.exp_pos _, fun l => ?_, fun l r next => ?_, fun l t h dep last => ?_,
        fun d l c first lead lt => ?_⟩
      · rw [Real.log_exp]; exact (level l).large
      · rw [Real.log_exp, Real.log_exp]; exact (level l).gap r next
      · unfold towerX
        rw [Real.log_exp]
        linarith [(level l).tower t h dep last]
      · rw [Real.log_exp, Real.log_exp]
        have h := (level l).cap d l c first lead le_rfl (F.freeNode.lt_iff_lt.mp lt)
        rwa [sub_self, zero_mul, add_zero] at h
  rw [eq]
  exact levels.image _ (continuous_pi fun l => Real.continuous_exp.comp (continuous_apply l)).continuousOn

#print axioms isPreconnected_of_fibres
#print axioms isPreconnected_farFree

end Hilbert16.CleanRoom
