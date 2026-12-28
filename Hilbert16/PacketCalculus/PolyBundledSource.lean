import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyRawSourceTransport
import Hilbert16.PacketCalculus.PolySources
/-!
# Fixed polynomial source data and base provenance

The source functions, exponential estimates and retained precision are fixed
before numerical loss cuts. Their conditional transport uses the same base
sources and an independent proof of cost largeness for every mechanism.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem PreparedBoundsOutput.origin
    {Q_core : PacketCore Tag F n b}
    {R₁ R₂ : PacketRequest m n k b} {ι : Type}
    {A₁ : ControlledPacketTests F b R₁ ι} {E₁ : ∀ i, PacketEvaluation C (A₁.test i)}
    {A₂ : ControlledPacketTests F b R₂ ι} {E₂ : ∀ i, PacketEvaluation Q_core (A₂.test i)}
    {B₁ : DifferentiatedPacketBounds A₁ E₁} {B₂ : DifferentiatedPacketBounds A₂ E₂}
    (hout : PreparedBoundsOutput B₁ B₂)
    (idx' : PacketSourceIndex B₂.toUniformPacketBounds) :
    ∃ s_b : PacketSourceIndex B₁.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = idx'.term.mechanism.joinIndex ∧
      s_b.member = idx'.member ∧ s_b.sign = idx'.sign ∧ s_b.band = idx'.band ∧
      idx'.active ⊆ s_b.active ∧
      (idx'.term.mechanism.joinIndex = none →
        ∀ z ∈ idx'.active, idx'.term.cost z = s_b.term.cost z) ∧
      (∀ j', idx'.term.mechanism.joinIndex = some j' →
        B₁.joinReserve * (s_b.term.precision * s_b.term.costLower) ≤
          B₂.joinReserve * (idx'.term.precision * idx'.term.costLower)) := by
  cases hj : idx'.term.mechanism.joinIndex with
  | none =>
    obtain ⟨s_b, hs, hm, hsg, hb, hact, hcost⟩ := hout.sources idx' hj
    exact ⟨s_b, hs, hm, hsg, hb, hact, fun _ => hcost, (fun _ h => by cases h)⟩
  | some j' =>
    obtain ⟨s_b, hs, hm, hsg, hb, hact, hres⟩ := hout.joins idx' j' hj
    refine ⟨s_b, hs, hm, hsg, hb, hact, (fun h => by cases h), fun j'' hj'' => ?_⟩
    cases hj''
    exact hres

private structure AlignedBaseOrigin
    {Q₁ : PacketCore Tag F n b}
    {R₁ Q : PacketRequest m n k b} (h₁ : (R₁.overlay Q).Refines Q)
    {ι : Type} {A_base : ControlledPacketTests F b Q ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    (B_base : DifferentiatedPacketBounds A_base E_base)
    {E₁ : ∀ i, PacketEvaluation Q₁ ((A_base.test i).weaken h₁)}
    (B₁ : DifferentiatedPacketBounds (A_base.weaken h₁ rfl) E₁)
    (idx₁ : PacketSourceIndex B₁.toUniformPacketBounds) where
  atom_b : PacketAtom C
  req_b : RequestedSourceObject Q idx₁.sign idx₁.band atom_b
  word_b : List (ComplexDerivativeSlot (n + k))
  wreq_b : word_b ∈ Q.derivatives
  dir_b : DefectDirection (n + k)
  q_b : Fin (B_base.sources idx₁.member idx₁.sign idx₁.band atom_b req_b word_b wreq_b dir_b).count
  joinIndex_eq :
    (⟨idx₁.member, idx₁.sign, idx₁.band, atom_b, req_b, word_b, wreq_b, dir_b, q_b⟩ :
      PacketSourceIndex B_base.toUniformPacketBounds).term.mechanism.joinIndex =
      idx₁.term.mechanism.joinIndex
  active_sub :
    idx₁.active ⊆
      (⟨idx₁.member, idx₁.sign, idx₁.band, atom_b, req_b, word_b, wreq_b, dir_b, q_b⟩ :
        PacketSourceIndex B_base.toUniformPacketBounds).active
  cost_eq :
    idx₁.term.mechanism.joinIndex = none →
      ∀ z ∈ idx₁.active, idx₁.term.cost z =
        (⟨idx₁.member, idx₁.sign, idx₁.band, atom_b, req_b, word_b, wreq_b, dir_b, q_b⟩ :
          PacketSourceIndex B_base.toUniformPacketBounds).term.cost z
  reserve_le :
    ∀ j', idx₁.term.mechanism.joinIndex = some j' →
      B_base.joinReserve *
        ((⟨idx₁.member, idx₁.sign, idx₁.band, atom_b, req_b, word_b, wreq_b, dir_b, q_b⟩ :
          PacketSourceIndex B_base.toUniformPacketBounds).term.precision *
         (⟨idx₁.member, idx₁.sign, idx₁.band, atom_b, req_b, word_b, wreq_b, dir_b, q_b⟩ :
          PacketSourceIndex B_base.toUniformPacketBounds).term.costLower) ≤
        B₁.joinReserve * (idx₁.term.precision * idx₁.term.costLower)

private theorem PreparedBoundsOutput.nonempty_alignedBaseOrigin
    {Q₁ : PacketCore Tag F n b}
    {R₁ Q : PacketRequest m n k b} (h₁ : (R₁.overlay Q).Refines Q)
    {ι : Type} {A_base : ControlledPacketTests F b Q ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    {B_base : DifferentiatedPacketBounds A_base E_base}
    {E₁ : ∀ i, PacketEvaluation Q₁ ((A_base.test i).weaken h₁)}
    {B₁ : DifferentiatedPacketBounds (A_base.weaken h₁ rfl) E₁}
    (hout₁ : PreparedBoundsOutput B_base B₁)
    (idx₁ : PacketSourceIndex B₁.toUniformPacketBounds) :
    Nonempty (AlignedBaseOrigin h₁ B_base B₁ idx₁) := by
  obtain ⟨⟨i_b, sign_b, j_b, atom_b, req_b, word_b, wreq_b, dir_b, q_b⟩,
    hjoin, hm, hsg, hb, hact, hcost, hres⟩ := PreparedBoundsOutput.origin hout₁ idx₁
  dsimp only at hm hsg hb
  subst hm; subst hsg; subst hb
  exact ⟨⟨atom_b, req_b, word_b, wreq_b, dir_b, q_b, hjoin, hact, hcost, hres⟩⟩


/-- Fixed source data with their cutoff and join provenance. Numerical
transport is conditional on certificates for the same fixed base sources;
cost largeness of the output source is a separate premise.
Source: 04-calculus.tex:305–310,407–452. -/
structure BundledPolySource
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (i : ι) (sign : Bool) (j : Fin m) (H : RateThreshold m)
    (rawSourcePrecision prefactorBound joinReserve : ℝ) where
  source : PacketSource (polyEvalOfBase A evalMap p h_src (E_base i)) sign j H
  precision_le : rawSourcePrecision ≤ source.precision
  costLower_le : rawSourcePrecision ≤ source.costLower
  prefactor_le : source.prefactor ≤ prefactorBound
  /-- Conditional numerical transport for these fixed source data. -/
  losses_of_base : ∀ epsilon lossConstant : ℝ, ∀ cut : RateThreshold m,
    (∀ (s_b : PacketSourceIndex B_base.toUniformPacketBounds)
      (hready : ∀ u, H.Ready (A_base.test s_b.member).path u →
        B_base.threshold.Ready (A_base.test s_b.member).path u),
      PolyTermLossesOn A evalMap p h_src A_base E_base s_b.member Q.refines_refl s_b.atom
        (polyOutSourceOfBase A evalMap p h_src (E_base s_b.member) hready s_b.term)
        epsilon lossConstant B_base.joinWeight joinReserve cut) →
    ∀ atom : PacketAtom (polyOrdinaryTerminalCore A p),
    (∀ z ∈ ((A_base.test i).weaken (polyOverlay_refines_right A evalMap p h_src)).sourceRegion
      H sign j atom, cut.Ready (A_base.test i).path z.re →
      source.value z ≠ 0 → 1 ≤ epsilon * source.cost z) →
    PolyTermLosses A evalMap p h_src A_base E_base i atom source
      epsilon lossConstant B_base.joinWeight joinReserve cut
  base_cutoff : source.mechanism.joinIndex = none →
    ∃ s_b : PacketSourceIndex B_base.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = none ∧ s_b.member = i ∧ s_b.sign = sign ∧ s_b.band = j ∧
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        H.Ready (A_base.test i).path z.re →
        source.value z ≠ 0 →
        z ∈ s_b.active ∧ source.cost z = s_b.term.cost z
  base_join : ∀ j' : Fin m, source.mechanism.joinIndex = some j' →
    ∃ s_b : PacketSourceIndex B_base.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = some j' ∧ s_b.member = i ∧ s_b.sign = sign ∧ s_b.band = j ∧
      B_base.joinReserve * (s_b.term.precision * s_b.term.costLower) ≤
        joinReserve * (source.precision * source.costLower) ∧
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        H.Ready (A_base.test i).path z.re →
        source.value z ≠ 0 → z ∈ s_b.active


private theorem norm_le_exp_of_logPlusNorm_le {z : ℂ} {B : ℝ} (h : logPlusNorm z ≤ B) :
    ‖z‖ ≤ Real.exp B := by
  calc ‖z‖ ≤ Real.exp (logPlusNorm z) := by
        rw [logPlusNorm, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
        exact le_max_right _ _
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem SourceMechanism.baseline_eq_of_joinIndex_eq_ne_none
    {W₁ W₂ : PacketRequest m n k b} {T₁ : PacketTest F n b W₁} {T₂ : PacketTest F n b W₂}
    (hpath : T₁.path = T₂.path)
    {C₁ C₂ : PacketCore Tag F n b} {j : Fin m} (m₁ : SourceMechanism C₁ j) (m₂ : SourceMechanism C₂ j)
    (hnone : m₁.joinIndex ≠ none)
    (heq : m₁.joinIndex = m₂.joinIndex) (sign : Bool) (z : ℂ) :
    m₁.baseline sign T₁ z = m₂.baseline sign T₂ z := by
  cases m₁ with
  | cutoff _ _ _ _ _ _ _ =>
    exfalso; exact hnone rfl
  | join j₁ _ =>
    cases m₂ with
    | cutoff _ _ _ _ _ _ _ =>
      cases heq
    | join j₂ _ =>
      injection heq with hj12
      subst hj12
      dsimp only [SourceMechanism.baseline]
      rw [hpath]

open Classical in
private def mkBundledPolySourceAux
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    {Q₁ : PacketCore Tag F n b} {R₁ : PacketRequest m n k b} (h₁ : (R₁.overlay Q).Refines Q)
    {E₁ : ∀ i, PacketEvaluation Q₁ ((A_base.test i).weaken h₁)}
    {B₁ : DifferentiatedPacketBounds (A_base.weaken h₁ rfl) E₁}
    {i : ι} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (hready_base : ∀ i' u, H.Ready (A_base.test i').path u →
      B_base.threshold.Ready (A_base.test i').path u)
    (atom₁ : PacketAtom Q₁) (req₁ : RequestedSourceObject (R₁.overlay Q) sign j atom₁)
    (word₁ : List (ComplexDerivativeSlot (n + k))) (wreq₁ : word₁ ∈ (R₁.overlay Q).derivatives)
    (dir₁ : DefectDirection (n + k))
    (q₁ : Fin (B₁.sources i sign j atom₁ req₁ word₁ wreq₁ dir₁).count)
    (orig : AlignedBaseOrigin h₁ B_base B₁
      ⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩)
    (coef : ℂ → ℂ)
    (lam p_min c_mult C_max joinReserve : ℝ)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hp_pos : 0 < p_min) (hp_B_base : p_min ≤ B_base.sourcePrecision)
    (hp_B₁ : p_min ≤ B₁.sourcePrecision)
    (hC_B₁ : B₁.constant ≤ C_max)
    (hres_base : B_base.joinReserve ≤ joinReserve)
    (hres_B₁ : B₁.joinReserve ≤ joinReserve * lam)
    (hcoef_est : ∀ z ∈ (⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
        PacketSourceIndex B₁.toUniformPacketBounds).active,
      H.Ready (A_base.test i).path z.re →
      logPlusNorm (coef z) ≤
        (1 - lam) * ((⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
          PacketSourceIndex B₁.toUniformPacketBounds).term.precision) *
          ((⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
            PacketSourceIndex B₁.toUniformPacketBounds).term.cost z) + c_mult) :
    { bundle : BundledPolySource A evalMap p h_src A_base E_base B_base i sign j H
        (lam * p_min) (C_max * Real.exp c_mult) joinReserve //
      ∀ z, bundle.source.value z ≠ 0 →
        z ∈ (⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
          PacketSourceIndex B₁.toUniformPacketBounds).active ∧
        bundle.source.cost z =
          (⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
            PacketSourceIndex B₁.toUniformPacketBounds).term.cost z } :=
  let idx₁ : PacketSourceIndex B₁.toUniformPacketBounds :=
    ⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩
  let s_b : PacketSourceIndex B_base.toUniformPacketBounds :=
    ⟨i, sign, j, orig.atom_b, orig.req_b, orig.word_b, orig.wreq_b, orig.dir_b, orig.q_b⟩
  let D_room := ((A_base.test i).weaken h₁).sourceRegion B₁.threshold sign j atom₁
  let val : ℂ → ℂ := fun z =>
    if z ∈ D_room
    then coef z * idx₁.term.value z else 0
  have hval_act : ∀ {z}, val z ≠ 0 → z ∈ idx₁.active := by
    intro z hv
    dsimp only [val] at hv
    split_ifs at hv with hcond
    · exact ⟨hcond, right_ne_zero_of_mul hv⟩
    · exact False.elim (hv rfl)
  let cost : ℂ → ℝ := fun z =>
    if s_b.term.mechanism.joinIndex = none then s_b.term.cost z else idx₁.term.cost z
  let costLower : ℝ :=
    if s_b.term.mechanism.joinIndex = none then s_b.term.costLower else idx₁.term.costLower
  have hcost_of_none : s_b.term.mechanism.joinIndex = none → ∀ z, cost z = s_b.term.cost z := by
    intro hnone z
    simp only [cost, hnone, ↓reduceIte]
  have hcost_on_act : ∀ {z}, z ∈ idx₁.active → cost z = idx₁.term.cost z := by
    intro z hz
    dsimp only [cost]
    split_ifs with hnone
    · exact (orig.cost_eq (orig.joinIndex_eq.symm.trans hnone) z hz).symm
    · rfl
  let src : PacketSource (polyEvalOfBase A evalMap p h_src (E_base i)) sign j H :=
    { mechanism := polyOutMechanism A evalMap p s_b.term.mechanism
      value := val
      support := by
        rw [polyOutMechanism_region A evalMap p h_src (E_base i) sign s_b.term.mechanism]
        intro z hz
        exact s_b.term.support (orig.active_sub (hval_act hz)).2
      cost := cost
      costLower := costLower
      costLower_positive := by
        dsimp only [costLower]
        split_ifs
        · exact s_b.term.costLower_positive
        · exact idx₁.term.costLower_positive
      cost_comparison := fun z hz hr hv => by
        have hz_in : z ∈ idx₁.active := hval_act hv
        have hz_b : z ∈ s_b.active := orig.active_sub hz_in
        rw [polyOutMechanism_baseline A evalMap p h_src sign s_b.term.mechanism]
        dsimp only [costLower, cost]
        split_ifs with hnone
        · exact s_b.term.cost_comparison z (PacketSourceIndex.mem_room_of_mem_active hz_b)
            hz_b.1.1.2.2 hz_b.2
        · rw [SourceMechanism.baseline_eq_of_joinIndex_eq_ne_none rfl
              s_b.term.mechanism idx₁.term.mechanism hnone orig.joinIndex_eq sign z]
          exact idx₁.term.cost_comparison z hz hz_in.1.1.2.2 hz_in.2
      cost_positive := fun z hz _ hv => by
        have hz_in : z ∈ idx₁.active := hval_act hv
        rw [hcost_on_act hz_in]
        exact idx₁.term.cost_positive z hz hz_in.1.1.2.2 hz_in.2
      prefactor := idx₁.term.prefactor * Real.exp c_mult
      prefactor_positive := mul_pos idx₁.term.prefactor_positive (Real.exp_pos c_mult)
      precision := lam * idx₁.term.precision
      precision_positive := mul_pos hlam_pos idx₁.term.precision_positive
      estimate := fun z hz hr => by
        by_cases hv : val z = 0
        · rw [hv, norm_zero]
          exact mul_nonneg (mul_pos idx₁.term.prefactor_positive (Real.exp_pos c_mult)).le
            (Real.exp_pos _).le
        · have hz_in : z ∈ idx₁.active := hval_act hv
          have hcond : z ∈ D_room := hz_in.1
          have hval_eq : val z = coef z * idx₁.term.value z := by
            simp only [val, hcond, ↓reduceIte]
          rw [hval_eq, norm_mul, hcost_on_act hz_in]
          have hc_log := hcoef_est z hz_in hr
          have hc_norm : ‖coef z‖ ≤
              Real.exp c_mult *
                Real.exp (((1 - lam) * idx₁.term.precision) * idx₁.term.cost z) := by
            have h := norm_le_exp_of_logPlusNorm_le hc_log
            have hexp :
                Real.exp ((1 - lam) * idx₁.term.precision * idx₁.term.cost z + c_mult) =
                Real.exp c_mult *
                  Real.exp (((1 - lam) * idx₁.term.precision) * idx₁.term.cost z) := by
              rw [← Real.exp_add]
              ring_nf
            exact h.trans_eq hexp
          have hin_norm := idx₁.term.estimate z hz hz_in.1.1.2.2
          have hprod := mul_le_mul hc_norm hin_norm (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          refine hprod.trans_eq ?_
          calc (Real.exp c_mult *
                  Real.exp (((1 - lam) * idx₁.term.precision) * idx₁.term.cost z)) *
                (idx₁.term.prefactor * Real.exp (-idx₁.term.precision * idx₁.term.cost z))
            _ = (idx₁.term.prefactor * Real.exp c_mult) *
                (Real.exp (((1 - lam) * idx₁.term.precision) * idx₁.term.cost z) *
                  Real.exp (-idx₁.term.precision * idx₁.term.cost z)) := by ring
            _ = (idx₁.term.prefactor * Real.exp c_mult) *
                Real.exp ((((1 - lam) * idx₁.term.precision) * idx₁.term.cost z) +
                  (-idx₁.term.precision * idx₁.term.cost z)) := by rw [← Real.exp_add]
            _ = (idx₁.term.prefactor * Real.exp c_mult) *
                Real.exp (-(lam * idx₁.term.precision) * idx₁.term.cost z) := by
              congr 2; ring }
  have hroom : ∀ j', src.mechanism.joinIndex = some j' →
      B_base.joinWeight * (A_base.test i).geometry.constant *
          (A_base.test i).geometry.epsilon j' ≤
        joinReserve * (src.precision * src.costLower) := by
    intro j' hj'
    have hj_b : s_b.term.mechanism.joinIndex = some j' :=
      (polyOutMechanism_joinIndex A evalMap p s_b.term.mechanism).symm.trans hj'
    have hj_in : idx₁.term.mechanism.joinIndex = some j' := orig.joinIndex_eq.symm.trans hj_b
    have hcl : costLower = idx₁.term.costLower := by
      simp only [costLower, hj_b, reduceCtorEq, ↓reduceIte]
    change B_base.joinWeight * (A_base.test i).geometry.constant *
        (A_base.test i).geometry.epsilon j' ≤
      joinReserve * ((lam * idx₁.term.precision) * costLower)
    rw [hcl]
    have h1 := B_base.join_precision_room s_b j' hj_b
    have h2 := orig.reserve_le j' hj_in
    have h3 : B₁.joinReserve * (idx₁.term.precision * idx₁.term.costLower) ≤
        (joinReserve * lam) * (idx₁.term.precision * idx₁.term.costLower) :=
      mul_le_mul_of_nonneg_right hres_B₁
        (mul_pos idx₁.term.precision_positive idx₁.term.costLower_positive).le
    linarith
  ⟨{
    source := src
    precision_le :=
      mul_le_mul_of_nonneg_left
        (hp_B₁.trans (B₁.source_precision i sign j atom₁ req₁ word₁ wreq₁ dir₁ q₁))
        hlam_pos.le
    costLower_le := by
      change lam * p_min ≤ costLower
      dsimp only [costLower]
      have hlam1 : lam * p_min ≤ p_min := by nlinarith
      split_ifs
      · exact hlam1.trans (hp_B_base.trans
          (B_base.source_cost_lower i sign j orig.atom_b orig.req_b
            orig.word_b orig.wreq_b orig.dir_b orig.q_b))
      · exact hlam1.trans (hp_B₁.trans
          (B₁.source_cost_lower i sign j atom₁ req₁ word₁ wreq₁ dir₁ q₁))
    prefactor_le :=
      mul_le_mul_of_nonneg_right
        ((B₁.source_prefactor i sign j atom₁ req₁ word₁ wreq₁ dir₁ q₁).trans hC_B₁)
        (Real.exp_pos c_mult).le
    losses_of_base := fun epsilon lossConstant cut hbase atom hlarge =>
      PolyTermLosses.of_dominates_numerical A evalMap p h_src A_base E_base
        (hbase s_b (hready_base i))
        rfl
        (fun z _ _ hv => ⟨(orig.active_sub (hval_act hv)).1.2, (orig.active_sub (hval_act hv)).2⟩)
        (fun hn z _ _ _ => by
          have hj_b : s_b.term.mechanism.joinIndex = none :=
            (polyOutMechanism_joinIndex A evalMap p s_b.term.mechanism).symm.trans hn
          exact hcost_of_none hj_b z)
        hlarge hroom
    base_cutoff := fun hn => by
      have hj_b : s_b.term.mechanism.joinIndex = none :=
        (polyOutMechanism_joinIndex A evalMap p s_b.term.mechanism).symm.trans hn
      exact ⟨s_b, hj_b, rfl, rfl, rfl, fun z _ _ hv =>
        ⟨orig.active_sub (hval_act hv), hcost_of_none hj_b z⟩⟩
    base_join := fun j' hj' => by
      have hj_b : s_b.term.mechanism.joinIndex = some j' :=
        (polyOutMechanism_joinIndex A evalMap p s_b.term.mechanism).symm.trans hj'
      have hj_in : idx₁.term.mechanism.joinIndex = some j' := orig.joinIndex_eq.symm.trans hj_b
      have hcl : costLower = idx₁.term.costLower := by
        simp only [costLower, hj_b, reduceCtorEq, ↓reduceIte]
      refine ⟨s_b, hj_b, rfl, rfl, rfl, ?_, fun z _ _ hv => orig.active_sub (hval_act hv)⟩
      change B_base.joinReserve * (s_b.term.precision * s_b.term.costLower) ≤
        joinReserve * ((lam * idx₁.term.precision) * costLower)
      rw [hcl]
      have h2 := orig.reserve_le j' hj_in
      have h3 : B₁.joinReserve * (idx₁.term.precision * idx₁.term.costLower) ≤
          (joinReserve * lam) * (idx₁.term.precision * idx₁.term.costLower) :=
        mul_le_mul_of_nonneg_right hres_B₁
          (mul_pos idx₁.term.precision_positive idx₁.term.costLower_positive).le
      linarith },
    fun z hv => ⟨hval_act hv, hcost_on_act (hval_act hv)⟩⟩

/-- Multiply an input source by a fixed chain-rule coefficient, retaining
its fixed exponential estimate and a controlled fraction of its precision.
Source: 04-calculus.tex:305–310,407–452. -/
def mkBundledPolySource
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    {Q₁ : PacketCore Tag F n b} {R₁ : PacketRequest m n k b} (h₁ : (R₁.overlay Q).Refines Q)
    {E₁ : ∀ i, PacketEvaluation Q₁ ((A_base.test i).weaken h₁)}
    {B₁ : DifferentiatedPacketBounds (A_base.weaken h₁ rfl) E₁}
    (hout₁ : PreparedBoundsOutput B_base B₁)
    {i : ι} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (hready_base : ∀ i' u, H.Ready (A_base.test i').path u →
      B_base.threshold.Ready (A_base.test i').path u)
    (atom₁ : PacketAtom Q₁) (req₁ : RequestedSourceObject (R₁.overlay Q) sign j atom₁)
    (word₁ : List (ComplexDerivativeSlot (n + k))) (wreq₁ : word₁ ∈ (R₁.overlay Q).derivatives)
    (dir₁ : DefectDirection (n + k))
    (q₁ : Fin (B₁.sources i sign j atom₁ req₁ word₁ wreq₁ dir₁).count)
    (coef : ℂ → ℂ)
    (lam p_min c_mult C_max joinReserve : ℝ)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hp_pos : 0 < p_min) (hp_B_base : p_min ≤ B_base.sourcePrecision)
    (hp_B₁ : p_min ≤ B₁.sourcePrecision)
    (hC_B₁ : B₁.constant ≤ C_max)
    (hres_base : B_base.joinReserve ≤ joinReserve)
    (hres_B₁ : B₁.joinReserve ≤ joinReserve * lam)
    (hcoef_est : ∀ z ∈ (⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
        PacketSourceIndex B₁.toUniformPacketBounds).active,
      H.Ready (A_base.test i).path z.re →
      logPlusNorm (coef z) ≤
        (1 - lam) * ((⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
          PacketSourceIndex B₁.toUniformPacketBounds).term.precision) *
          ((⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
            PacketSourceIndex B₁.toUniformPacketBounds).term.cost z) + c_mult) :
    BundledPolySource A evalMap p h_src A_base E_base B_base i sign j H
      (lam * p_min) (C_max * Real.exp c_mult) joinReserve :=
  (mkBundledPolySourceAux A evalMap p h_src A_base E_base B_base h₁ hready_base
    atom₁ req₁ word₁ wreq₁ dir₁ q₁
    (Classical.choice (PreparedBoundsOutput.nonempty_alignedBaseOrigin h₁ hout₁
      ⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩))
    coef lam p_min c_mult C_max joinReserve
    hlam_pos hlam_lt hp_pos hp_B_base hp_B₁ hC_B₁ hres_base hres_B₁ hcoef_est).val

/-- On the admitted input occurrence the fixed source has its coefficient
multiplied by the original input value (04-calculus.tex:407–452). -/
theorem mkBundledPolySource_value
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    {Q₁ : PacketCore Tag F n b} {R₁ : PacketRequest m n k b} (h₁ : (R₁.overlay Q).Refines Q)
    {E₁ : ∀ i, PacketEvaluation Q₁ ((A_base.test i).weaken h₁)}
    {B₁ : DifferentiatedPacketBounds (A_base.weaken h₁ rfl) E₁}
    (hout₁ : PreparedBoundsOutput B_base B₁)
    {i : ι} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (hready_base : ∀ i' u, H.Ready (A_base.test i').path u →
      B_base.threshold.Ready (A_base.test i').path u)
    (atom₁ : PacketAtom Q₁) (req₁ : RequestedSourceObject (R₁.overlay Q) sign j atom₁)
    (word₁ : List (ComplexDerivativeSlot (n + k))) (wreq₁ : word₁ ∈ (R₁.overlay Q).derivatives)
    (dir₁ : DefectDirection (n + k))
    (q₁ : Fin (B₁.sources i sign j atom₁ req₁ word₁ wreq₁ dir₁).count)
    (coef : ℂ → ℂ)
    (lam p_min c_mult C_max joinReserve : ℝ)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hp_pos : 0 < p_min) (hp_B_base : p_min ≤ B_base.sourcePrecision)
    (hp_B₁ : p_min ≤ B₁.sourcePrecision)
    (hC_B₁ : B₁.constant ≤ C_max)
    (hres_base : B_base.joinReserve ≤ joinReserve)
    (hres_B₁ : B₁.joinReserve ≤ joinReserve * lam)
    (hcoef_est : ∀ z ∈ (⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
        PacketSourceIndex B₁.toUniformPacketBounds).active,
      H.Ready (A_base.test i).path z.re →
      logPlusNorm (coef z) ≤
        (1 - lam) * ((⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
          PacketSourceIndex B₁.toUniformPacketBounds).term.precision) *
          ((⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
            PacketSourceIndex B₁.toUniformPacketBounds).term.cost z) + c_mult)
    {z : ℂ} (hz : z ∈ ((A_base.test i).weaken h₁).sourceRegion B₁.threshold sign j atom₁) :
    (mkBundledPolySource A evalMap p h_src A_base E_base B_base h₁ hout₁ hready_base
      atom₁ req₁ word₁ wreq₁ dir₁ q₁ coef lam p_min c_mult C_max joinReserve
      hlam_pos hlam_lt hp_pos hp_B_base hp_B₁ hC_B₁ hres_base hres_B₁ hcoef_est).source.value z =
      coef z * ((B₁.sources i sign j atom₁ req₁ word₁ wreq₁ dir₁).source q₁).value z := by
  dsimp only [mkBundledPolySource, mkBundledPolySourceAux]
  simp only [hz, ↓reduceIte]
  <;> rfl

/-- Every active value of the fixed constructed source comes from the
same original input source, with its full cost, including the join case.
Source: 04-calculus.tex:407–452. -/
theorem mkBundledPolySource_origin
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    {Q₁ : PacketCore Tag F n b} {R₁ : PacketRequest m n k b} (h₁ : (R₁.overlay Q).Refines Q)
    {E₁ : ∀ i, PacketEvaluation Q₁ ((A_base.test i).weaken h₁)}
    {B₁ : DifferentiatedPacketBounds (A_base.weaken h₁ rfl) E₁}
    (hout₁ : PreparedBoundsOutput B_base B₁)
    {i : ι} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (hready_base : ∀ i' u, H.Ready (A_base.test i').path u →
      B_base.threshold.Ready (A_base.test i').path u)
    (atom₁ : PacketAtom Q₁) (req₁ : RequestedSourceObject (R₁.overlay Q) sign j atom₁)
    (word₁ : List (ComplexDerivativeSlot (n + k))) (wreq₁ : word₁ ∈ (R₁.overlay Q).derivatives)
    (dir₁ : DefectDirection (n + k))
    (q₁ : Fin (B₁.sources i sign j atom₁ req₁ word₁ wreq₁ dir₁).count)
    (coef : ℂ → ℂ)
    (lam p_min c_mult C_max joinReserve : ℝ)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hp_pos : 0 < p_min) (hp_B_base : p_min ≤ B_base.sourcePrecision)
    (hp_B₁ : p_min ≤ B₁.sourcePrecision)
    (hC_B₁ : B₁.constant ≤ C_max)
    (hres_base : B_base.joinReserve ≤ joinReserve)
    (hres_B₁ : B₁.joinReserve ≤ joinReserve * lam)
    (hcoef_est : ∀ z ∈ (⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
        PacketSourceIndex B₁.toUniformPacketBounds).active,
      H.Ready (A_base.test i).path z.re →
      logPlusNorm (coef z) ≤
        (1 - lam) * ((⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
          PacketSourceIndex B₁.toUniformPacketBounds).term.precision) *
          ((⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
            PacketSourceIndex B₁.toUniformPacketBounds).term.cost z) + c_mult)
    {z : ℂ} (hv : (mkBundledPolySource A evalMap p h_src A_base E_base B_base h₁ hout₁ hready_base
      atom₁ req₁ word₁ wreq₁ dir₁ q₁ coef lam p_min c_mult C_max joinReserve
      hlam_pos hlam_lt hp_pos hp_B_base hp_B₁ hC_B₁ hres_base hres_B₁ hcoef_est).source.value z ≠ 0) :
    z ∈ (⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
        PacketSourceIndex B₁.toUniformPacketBounds).active ∧
      (mkBundledPolySource A evalMap p h_src A_base E_base B_base h₁ hout₁ hready_base
      atom₁ req₁ word₁ wreq₁ dir₁ q₁ coef lam p_min c_mult C_max joinReserve
      hlam_pos hlam_lt hp_pos hp_B_base hp_B₁ hC_B₁ hres_base hres_B₁ hcoef_est).source.cost z =
        (⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩ :
          PacketSourceIndex B₁.toUniformPacketBounds).term.cost z :=
  (mkBundledPolySourceAux A evalMap p h_src A_base E_base B_base h₁ hready_base
    atom₁ req₁ word₁ wreq₁ dir₁ q₁
    (Classical.choice (PreparedBoundsOutput.nonempty_alignedBaseOrigin h₁ hout₁
      ⟨i, sign, j, atom₁, req₁, word₁, wreq₁, dir₁, q₁⟩))
    coef lam p_min c_mult C_max joinReserve
    hlam_pos hlam_lt hp_pos hp_B_base hp_B₁ hC_B₁ hres_base hres_B₁ hcoef_est).property z hv

end Hilbert16.PacketCalculus
