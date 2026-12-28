import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChildUpgradeTransport.Identities
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AdjacentLaterScales
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.EnteringExceptionalCollar
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinSourceDecay
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.OldJoinAbsorption
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.OldPieceGrowth
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathReadiness
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SuccessorOldJoinIdentity
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.TerminalIsolation.Thresholds
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.Pending.UniformOldJoinErrors
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The old-join errors at a displayed precision

The old-join decay on the actual successor family (as `leaf_successor_old_join_decay`) and the uniform old-join
errors of a prefix family (as `exists_uniform_old_join_errors`), at the precision `min σ ρ / 4`: `σ` the source
precision of the coupling of the prefix family and `ρ` the join precision of the bounds of the successor family.
Source: `03-separation.tex:270–294,1065–1116,1335–1407`. -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

section Successor

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction
open Hilbert16.PackageProofs.FirstLeafTargetFamilies
open scoped Topology BigOperators

/-- The same actual pieces have one decay constant, precision and allowed
threshold on all old collars, with no member-dependent loss. -/
theorem leaf_successor_old_join_decay_explicit
    {R R' : PacketRequest m n k b} {p : Fin m} {ell : Space m} {a : ℝ}
    (hp : p.val + 1 < m)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (shift : ℝ) (successor : S.Successor shift S')
    (kept : ExpressionsKept S.family S'.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (raw : ∀ sign j, j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩) ∈ R'.labels)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
        (((S'.family.test q).geometry.room sign j).domain ∩
          (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) :
    ∃ (K c : ℝ) (H : RateThreshold m), 0 < K ∧ 0 < c ∧ c = min G.sourcePrecision S'.bounds.joinPrecision / 4 ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign (j : Fin m) (hj : j < p) z,
        z ∈ ((S'.family.test q).geometry.room sign j).collar →
        H.Ready (S'.family.test q).path z.re →
        ‖(piece q sign j hj.le).jet [] z -
          (piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
            (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost j z.re) := by
  let β := min G.sourcePrecision S'.bounds.joinPrecision
  have hβ : 0 < β := lt_min G.sourcePrecision_positive S'.bounds.joinPrecision_positive
  have hβP : β ≤ G.sourcePrecision := min_le_left _ _
  have hβcur : β ≤ S'.bounds.joinPrecision := min_le_right _ _
  let Cpiece := G.bounds.constant + ∑ l, |ell l|
  let Mpiece := 2 * Cpiece + G.bounds.constant
  let total := Mpiece + 2 * |a| + 1
  have hconstant := G.bounds.constant_positive
  have hsum : 0 ≤ ∑ l, |ell l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hCpiece : 0 ≤ Cpiece := by dsimp [Cpiece]; positivity
  have htotal : 0 < total := by dsimp [total, Mpiece]; positivity
  let η := β / (128 * total)
  have hη : 0 < η := div_pos hβ (mul_pos (by norm_num) htotal)
  have hpay : total * η = β / 128 := by dsimp [η]; field_simp
  have hbudget : (Mpiece + 2 * |a|) * η ≤ β / 4 := by
    have hle : Mpiece + 2 * |a| ≤ total := by dsimp [total]; linarith
    have h := mul_le_mul_of_nonneg_right hle hη.le
    rw [hpay] at h
    linarith
  have hsmall : |a| * η ≤ β / 4 := by
    have hle : |a| ≤ total := by dsimp [total, Mpiece]; nlinarith [abs_nonneg a]
    have h := mul_le_mul_of_nonneg_right hle hη.le
    rw [hpay] at h
    linarith
  obtain ⟨HI, hHI, identity⟩ := leaf_successor_old_join_identity hp S S' G Q shift successor kept clock offset anchor raw piece
  obtain ⟨HC, hHC, current⟩ := leaf_adjacent_later_scale_bound S'.family S'.bounds (by omega) hη
  obtain ⟨HP, hHP, parent⟩ := leaf_adjacent_later_scale_bound S.family G.bounds (by omega) hη
  obtain ⟨HE, hHE, exceptional⟩ := leaf_entering_exceptional_on_collar S.family hη
  let H : RateThreshold m := ⟨HI.comparisons ++ (G.bounds.threshold.comparisons ++
    (HC.comparisons ++ (HP.comparisons ++ HE.comparisons)))⟩
  have transfer (T : RateThreshold m) (hT : familyGate S.family T) : familyGate S'.family T := by
    intro e he
    obtain ⟨t, ht, het⟩ := hT e he
    obtain ⟨s, hs, hts⟩ := kept t ht
    exact ⟨s, hs, het.trans hts⟩
  have hH : familyGate S'.family H := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHI e he
    rcases List.mem_append.mp he with he | he
    · exact transfer G.bounds.threshold G.bounds.threshold_expressions e he
    rcases List.mem_append.mp he with he | he
    · exact hHC e he
    rcases List.mem_append.mp he with he | he
    · exact transfer HP hHP e he
    · exact transfer HE hHE e he
  let K := G.commonBound + |a| * S'.bounds.constant + 1
  have hK : 0 < K := by
    dsimp [K]
    have h := G.commonBound_positive
    have hc := S'.bounds.constant_positive
    positivity
  refine ⟨K, β / 4, H, hK, by positivity, rfl, hH, ?_⟩
  intro q sign j hj z hz hr
  have hrI : HI.Ready (S'.family.test q).path z.re := fun e he => hr e (List.mem_append_left _ he)
  have hrRest := fun e he => hr e (List.mem_append_right HI.comparisons he)
  have hrB' : G.bounds.threshold.Ready (S'.family.test q).path z.re :=
    fun e he => hrRest e (List.mem_append_left _ he)
  have hrC : HC.Ready (S'.family.test q).path z.re :=
    fun e he => hrRest e (List.mem_append_right _ (List.mem_append_left _ he))
  have hrP' : HP.Ready (S'.family.test q).path z.re :=
    fun e he => hrRest e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
  have hrE' : HE.Ready (S'.family.test q).path z.re :=
    fun e he => hrRest e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
  have hrB := (leaf_same_path_ready (successor q).1 G.bounds.threshold z.re).mpr hrB'
  have hrP := (leaf_same_path_ready (successor q).1 HP z.re).mpr hrP'
  have hrE := (leaf_same_path_ready (successor q).1 HE z.re).mpr hrE'
  let jnext : Fin m := ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
  have hjnext : jnext ≤ p := Nat.succ_le_of_lt hj
  obtain ⟨hw, hzParent, hid⟩ := identity q sign j jnext hj hjnext rfl z hz hrI
  have hcost := Hilbert16.PackageProofs.ChildUpgradeTransport.samePacketPath_joinCost_eq
    (S.family.test q) (S'.family.test q) (successor q).1 j z.re
  let J := (S'.family.test q).path.joinCost j z.re
  have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
    ((S'.family.test q).geometry.rates_positive sign j z.re hz.1.1).le
  obtain ⟨herror, hcurrent⟩ := current j jnext.isLt q sign z hz hrC
  obtain ⟨hnextNonneg, hnextUpper, hdiff⟩ := hcurrent p hjnext
  obtain ⟨_, hparent⟩ := parent j jnext.isLt q sign z hzParent hrP
  obtain ⟨_, hparentUpper, _⟩ := hparent jnext le_rfl
  have hDent := exceptional j jnext.isLt q z.re hrE sign z hzParent rfl
  rw [hcost] at hparentUpper hDent
  have hInner := collar_inward_next (S.family.test q).geometry jnext.isLt hzParent
  have hgrowth := leaf_coupled_piece_growth_bound G Q q sign jnext hjnext hInner.1 hInner.2.2.le hw
  let upper := ((G.packet q sign).piece jnext hjnext).jet [] z
  have hUpperLog : logPlusNorm upper ≤ Mpiece * η * J := by
    calc
      _ ≤ Cpiece * (((S.family.test q).geometry.determination sign jnext).scale jnext z).re +
          G.bounds.constant * (S.family.test q).path.enteringExceptional jnext := hgrowth
      _ ≤ Cpiece * (2 * η * J) + G.bounds.constant * (η * J) :=
        add_le_add (mul_le_mul_of_nonneg_left hparentUpper hCpiece)
          (mul_le_mul_of_nonneg_left hDent hconstant.le)
      _ = _ := by dsimp [Mpiece]; ring
  have hUpperNorm : ‖upper‖ ≤ Real.exp (Mpiece * η * J) :=
    (leaf_norm_le_exp_logPlusNorm upper).trans (Real.exp_le_exp.mpr hUpperLog)
  have hjoin := (G.packet q sign).join_error j hj z hzParent hw
  rw [hcost] at hjoin
  have hold : ‖((G.packet q sign).piece j hj.le).jet [] z - upper‖ ≤
      G.commonBound * Real.exp (-β * J) := by
    apply hjoin.trans
    apply mul_le_mul (G.join_constant q sign) _ (Real.exp_pos _).le G.commonBound_positive.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hβP.trans (G.join_precision q sign))) hJ
  let Z₁ := ((S'.family.test q).geometry.determination sign j).scale p z
  let Z₂ := ((S'.family.test q).geometry.determination sign jnext).scale p z
  have hphase₁ : |Z₁.re| ≤ η * J :=
    ((S'.family.test q).geometry.later_join_cost sign j p z hj hz).trans
      (mul_le_mul_of_nonneg_right herror hJ)
  have hdiffβ : ‖Z₁ - Z₂‖ ≤ S'.bounds.constant * Real.exp (-β / 2 * J) := by
    apply hdiff.trans
    apply mul_le_mul_of_nonneg_left _ S'.bounds.constant_positive.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hβcur hJ]
  have hbound := leaf_two_background_join_decay
    (((G.packet q sign).piece j hj.le).jet [] z) upper Z₁ Z₂ a Mpiece η β J
    G.commonBound S'.bounds.constant hJ G.commonBound_positive.le S'.bounds.constant_positive.le
    hη.le hβ hbudget hsmall hold hUpperNorm hphase₁ ⟨hnextNonneg, hnextUpper⟩ hdiffβ
  rw [hid]
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  dsimp [K]
  linarith

end Successor

section Uniform

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

/-- With the precision displayed: fix the actual pieces of the successor before the common comparison
threshold. Every later threshold retains the same join estimate.
Source: 03-separation.tex:91–147,270–294,1065–1136,1335–1394. -/
theorem exists_uniform_old_join_errors_explicit {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {shift : ℝ}
    (hrel : P.source.Successor shift S') (hexpr : ExpressionsKept P.source.family S'.family)
    (raw : ∀ sign (j : Fin m), j ≤ (⟨p.val + 1, hp⟩ : Fin m) → (sign, ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩) ∈ R''.labels)
    (piece : ∀ q sign (j : Fin m), j ≤ (⟨p.val + 1, hp⟩ : Fin m) → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j (⟨p.val + 1, hp⟩) (Function.update ell p a))
      (((S'.family.test q).geometry.room sign j).domain ∩
        (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) :
    ∃ H₀ : RateThreshold m, familyGate S'.family H₀ ∧ ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      c = min P.coupling.coupled.sourcePrecision S'.bounds.joinPrecision / 4 ∧
      ∀ H : RateThreshold m, ThresholdAbove S'.family H H₀ →
      ∀ q sign (j : Fin m) (hj : j < p) (z : ℂ),
        z ∈ ((S'.family.test q).geometry.room sign j).collar →
        H.Ready (S'.family.test q).path z.re →
        ‖(piece q sign j (by change j.val ≤ p.val + 1; have := hj; change j.val < p.val at this; omega)).jet
              [] z -
            (piece q sign ⟨j.val + 1, by omega⟩
              (by change j.val + 1 ≤ p.val + 1; have := hj; change j.val < p.val at this; omega)).jet
              [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost j z.re) := by
  obtain ⟨off, anchor⟩ := P.anchor_offset
  have next (j : Fin m) (hj : j ≤ p) : j ≤ (⟨p.val + 1, hp⟩ : Fin m) :=
    Nat.le_succ_of_le hj
  obtain ⟨K, c, H₀, hK, hc, hceq, gate, holds⟩ :=
    leaf_successor_old_join_decay_explicit
      (D := D) (a := a) hp P.source S' P.coupling.coupled P.coupling.control
      shift hrel hexpr P.clock off anchor (fun sign j hj => raw sign j (next j hj))
      (fun q sign j hj => piece q sign j (next j hj))
  exact ⟨H₀, gate, K, c, hK, hc, hceq, fun _ higher q sign j hj z hz ready =>
    holds q sign j hj z hz (higher q z.re ready)⟩

end Uniform

#print axioms leaf_successor_old_join_decay_explicit
#print axioms exists_uniform_old_join_errors_explicit

end Hilbert16.CleanRoom
