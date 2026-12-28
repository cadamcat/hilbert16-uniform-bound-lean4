import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.FreeTailEvaluation
import Hilbert16.OwningSymbols.Pending.FreeTailTransition
import Hilbert16.OwningSymbols.Pending.OpenTailRequestedFloor
import Hilbert16.OwningSymbols.Pending.TailRequestedFloor
import Hilbert16.OwningSymbols.Pending.TailRequestedItemFits
import Hilbert16.OwningSymbols.Pending.TailRequestedMono
import Hilbert16.OwningSymbols.Pending.TailRequestedShape
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FreeOwningDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.TailWindow
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Free-node tails with input-relative source metadata

Source: 04-calculus.tex:101–127,356–363.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem free_bandRoom_domain_isOpen {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hre : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have hheight : Continuous fun z : ℂ => signedHeight sign z :=
    continuous_const.mul Complex.continuous_im
  have hlower : Continuous fun z : ℂ => B.lower z.re := B.continuous_lower.comp hre
  have hupper : Continuous fun z : ℂ => B.upper z.re := B.continuous_upper.comp hre
  have hset : B.domain =
      {z : ℂ | B.start < z.re} ∩
        ({z | B.lower z.re < signedHeight sign z} ∩
          {z | signedHeight sign z < B.upper z.re}) := by
    ext z
    simp [BandRoom.domain]
  rw [hset]
  exact (isOpen_lt continuous_const hre).inter
    ((isOpen_lt hlower hheight).inter (isOpen_lt hheight hupper))

private theorem freeTail_scale_nonneg {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    0 ≤ ((T.geometry.determination sign j).scale j z).re := by
  have href := T.geometry.reference_positive sign j j z.re hz.1
  have hpositive : 0 < T.path.scale j z.re /
      (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact le_of_lt (hpositive.trans_le (T.geometry.retained_buffer sign j j z le_rfl hz))

private theorem freeTail_entering_nonneg {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split
  · unfold FreePath.exceptional
    split
    · simp
    · rename_i x hx
      have hx' : 0 < x := P.uncapped_positive _ x hx
      exact Real.log_nonneg (by linarith)
  · exact le_rfl

private theorem norm_freeSymbolValue_le_one (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) :
    ‖freeSymbolValue slot l‖ ≤ 1 := by
  unfold freeSymbolValue
  rw [norm_neg, Pi.single_apply]
  split_ifs with _ him
  · simp [Complex.norm_I]
  · simp
  · simp

private theorem logPlusNorm_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : logPlusNorm z = 0 := by
  rw [logPlusNorm, max_eq_left hz, Real.log_one]

private theorem freeTail_exponent_zero (j : Fin m) :
    exponentCoordinates m (0 : Retest.FlagExponent m) j = 0 := by
  have hcoord : exponentCoordinates m (0 : Retest.FlagExponent m) = (0 : Space m) := by
    simpa [exponentOfCoordinates_zero] using exponentCoordinates_ofCoordinates m (0 : Space m)
  exact (congr_fun hcoord j).trans (Pi.zero_apply j)

private theorem freeTail_refines_self (i : Fin m) (R : PacketRequest m n k b) :
    (tailRequested i 0 R).Refines (tailRequested i 0 R) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

private theorem freeTail_loose (i : Fin m) (R : PacketRequest m n k b) :
    RequestControlsLoose (tailRequested i 0 R) R where
  retainedJoins := rfl
  derivatives := subset_rfl
  minimumSideWeight := rfl
  maximumJoinEpsilon := rfl
  normalizations := rfl
  jetOrder := le_rfl
  taylorOrder := le_rfl
  backstep := rfl
  angularBufferPowers := rfl
  safeIntervalLength := rfl
  collarWindowConstant := rfl

private theorem freeTail_raise (i : Fin m) (R : PacketRequest m n k b) (W : ℝ) :
    tailRequested i 0 (R.raiseSideWeight W) = (tailRequested i 0 R).raiseSideWeight W := rfl

private theorem freeTail_growthExtension {i : Fin m} {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) :
    (tailRequested i 0 L).GrowthExtension (tailRequested i 0 R) := by
  rcases h.refines with ⟨hlab, hjoin, hder, huse, hside, heps, htr, hnorm, hjet, htay, hback, hsm, hlg⟩
  exact {
    refines := ⟨Finset.union_subset_union hlab subset_rfl, hjoin, hder, huse, hside, heps, htr,
      hnorm, hjet, htay, hback, hsm, hlg⟩
    retainedJoins := h.retainedJoins
    derivatives := h.derivatives
    maximumJoinEpsilon := h.maximumJoinEpsilon
    normalizations := h.normalizations
    jetOrder := h.jetOrder
    taylorOrder := h.taylorOrder
    backstep := h.backstep
    angularBufferPowers := h.angularBufferPowers
    safeIntervalLength := h.safeIntervalLength
    collarWindowConstant := h.collarWindowConstant }

private theorem freeTail_constant_formula {C : PacketCore Tag F n b}
    (g : LiftedFunction Tag (n + k)) (c : ℂ) (hv : ∀ r x, g.value r x = c) :
    LocalPacketFormula C g (PacketFormula.constant c) := by
  refine ⟨?_⟩
  intro r x hx
  refine ⟨g.domain r, fun _ _ => 0, g.domain_open r, hx, subset_rfl, ?_, ?_, ?_⟩
  · intro a ha
    simp [PacketFormula.atoms] at ha
  · intro y _
    simp [PacketFormula.RegularAt]
  · intro y _
    simpa [PacketFormula.eval] using hv r y

private noncomputable def freeTailEval {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep) :
    TailEvalOn (tailRequested i 0 R) V.atlas E :=
  (freeTailEvaluation_exists V (tailRequested i 0 R) E (T.tailRoom_of_backstep back)).choose

private theorem freeTailEval_spec {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep) :
    (∀ sign, (freeTailEval slot l V R W T E back).domain sign ⟨i.castSucc, 0⟩ =
      (T.geometry.room sign i).domain) ∧
    (∀ sign word z, z ∈ (T.geometry.room sign i).domain →
      ((freeTailEval slot l V R W T E back).raw sign ⟨i.castSucc, 0⟩).jet word z =
        (owningDerivativeEvaluation E sign i slot).jet word z) ∧
    (∀ sign (α : PacketLabel m), α ≠ ⟨i.castSucc, 0⟩ →
      (freeTailEval slot l V R W T E back).domain sign α = Set.univ ∧ ∀ word z,
        ((freeTailEval slot l V R W T E back).raw sign α).jet word z =
          if word = [] then (if α.2 = 0 then freeSymbolValue slot l else 0) else 0) :=
  (freeTailEvaluation_exists V (tailRequested i 0 R) E (T.tailRoom_of_backstep back)).choose_spec

private theorem freeTail_root_value {C : PacketCore Tag F n b}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign (F.freeNode l)).domain) :
    (owningDerivativeEvaluation E sign (F.freeNode l) slot).jet word z =
      if word = [] then freeSymbolValue slot l else 0 := by
  classical
  obtain ⟨_U, room, _hU, hzU, _htag, hloc⟩ :=
    (owningDerivativeEvaluation E sign (F.freeNode l) slot).locally_represented z hz
  have hmem := hloc z ⟨hzU, hz⟩
  rw [hmem.2 word]
  unfold owningDerivativeFunction
  cases word with
  | nil =>
    rw [ite_eq_left rfl]
    simpa [complexIndependentJet, freeSymbolValue] using
      free_owningDerivativeValue l room slot (T.input z) hmem.1
  | cons s rest =>
    rw [ite_eq_right (List.cons_ne_nil s rest)]
    exact free_symbol_higher_jet l room slot (s :: rest) (List.cons_ne_nil s rest)
      (T.input z) hmem.1

private theorem freeTail_jet_eq {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep)
    (sign : Bool) (β : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : β = ⟨i.castSucc, 0⟩ → z ∈ (T.geometry.room sign i).domain) :
    ((freeTailEval slot l V R W T E back).raw sign β).jet word z =
      if β = ⟨i.castSucc, 0⟩ then (if word = [] then freeSymbolValue slot l else 0)
      else (if word = [] then (if β.2 = 0 then freeSymbolValue slot l else 0) else 0) := by
  classical
  by_cases hβ : β = ⟨i.castSucc, 0⟩
  · subst hβ
    rw [ite_eq_left rfl]
    have hz' : z ∈ (T.geometry.room sign i).domain := hz rfl
    rw [(freeTailEval_spec slot l V R W T E back).2.1 sign word z hz']
    have hzF : z ∈ (T.geometry.room sign (F.freeNode l)).domain := by simpa [hl] using hz'
    have hjet := freeTail_root_value slot l E sign word hzF
    rw [hl] at hjet
    exact hjet
  · rw [ite_eq_right hβ]
    exact ((freeTailEval_spec slot l V R W T E back).2.2 sign β hβ).2 word z

private theorem freeTail_room_mem_domain {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep)
    (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    z ∈ (freeTailEval slot l V R W T E back).domain sign ⟨j.castSucc, α⟩ := by
  classical
  by_cases hroot : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩
  · obtain ⟨hjf, hα⟩ := Sigma.mk.inj_iff.mp hroot
    have hj : j = i := Fin.castSucc_injective m hjf
    subst hj
    have hα' : α = 0 := eq_of_heq hα
    subst hα'
    rw [(freeTailEval_spec slot l V R W T E back).1 sign]
    exact hz
  · rw [((freeTailEval_spec slot l V R W T E back).2.2 sign _ hroot).1]
    trivial

private theorem freeTail_logPlusNorm_zero {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep)
    (sign : Bool) (β : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (freeTailEval slot l V R W T E back).domain sign β) :
    logPlusNorm (((freeTailEval slot l V R W T E back).raw sign β).jet word z) = 0 := by
  classical
  have hdom : β = ⟨i.castSucc, 0⟩ → z ∈ (T.geometry.room sign i).domain := by
    intro hβ
    rw [hβ] at hz
    rw [(freeTailEval_spec slot l V R W T E back).1 sign] at hz
    exact hz
  have hj := freeTail_jet_eq slot l hl V R W T E back sign β word (z := z) hdom
  rw [hj]
  by_cases hβ : β = ⟨i.castSucc, 0⟩
  · rw [ite_eq_left hβ]
    by_cases hw : word = []
    · rw [ite_eq_left hw]
      exact logPlusNorm_of_norm_le_one (norm_freeSymbolValue_le_one slot l)
    · rw [ite_eq_right hw]
      exact logPlusNorm_of_norm_le_one (by simp)
  · rw [ite_eq_right hβ]
    by_cases hw : word = []
    · rw [ite_eq_left hw]
      by_cases hzero : β.2 = 0
      · rw [ite_eq_left hzero]
        exact logPlusNorm_of_norm_le_one (norm_freeSymbolValue_le_one slot l)
      · rw [ite_eq_right hzero]
        exact logPlusNorm_of_norm_le_one (by simp)
    · rw [ite_eq_right hw]
      exact logPlusNorm_of_norm_le_one (by simp)

private theorem freeTail_bound_scale {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) {z : ℂ}
    (hz : logPlusNorm z = 0) : logPlusNorm z ≤ c * s := by
  rw [hz]
  exact mul_nonneg hc hs

private theorem freeTail_bound_entering {c s e : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (he : 0 ≤ e)
    {z : ℂ} (hz : logPlusNorm z = 0) : logPlusNorm z ≤ c * s + c * e := by
  rw [hz]
  exact add_nonneg (mul_nonneg hc hs) (mul_nonneg hc he)

private theorem freeTail_defect_zero {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    liftedDefect ((freeTailEval slot l V R W T E back).raw sign ⟨j.castSucc, α⟩) word direction z = 0 := by
  classical
  by_cases hroot : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩
  · obtain ⟨hjf, hα⟩ := Sigma.mk.inj_iff.mp hroot
    have hj : j = i := Fin.castSucc_injective m hjf
    subst hj
    have hα' : α = 0 := eq_of_heq hα
    subst hα'
    cases direction with
    | independent idx =>
      have h1 := freeTail_jet_eq slot l hl V R W T E back sign ⟨j.castSucc, 0⟩
        ((idx, true) :: word) (fun _ => hz)
      have h2 := freeTail_jet_eq slot l hl V R W T E back sign ⟨j.castSucc, 0⟩
        ((idx, false) :: word) (fun _ => hz)
      simp only [liftedDefect]
      rw [h1, h2, ite_eq_left rfl, ite_eq_right (List.cons_ne_nil _ _),
        ite_eq_left rfl, ite_eq_right (List.cons_ne_nil _ _)]
      simp
    | path =>
      let c : ℂ := if word = [] then freeSymbolValue slot l else 0
      have hpoint : ∀ w ∈ (T.geometry.room sign j).domain,
          ((freeTailEval slot l V R W T E back).raw sign ⟨j.castSucc, 0⟩).jet word w = c := by
        intro w hw
        have h := freeTail_jet_eq slot l hl V R W T E back sign ⟨j.castSucc, 0⟩ word (fun _ => hw)
        simpa [c, ite_eq_left rfl] using h
      have hopen := free_bandRoom_domain_isOpen (T.geometry.room sign j)
      have heq : ((freeTailEval slot l V R W T E back).raw sign ⟨j.castSucc, 0⟩).jet word =ᶠ[nhds z]
          fun _ => c := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact hpoint w hw
      simp only [liftedDefect]
      rw [Filter.EventuallyEq.fderiv_eq heq, fderiv_const_apply]
      simp
  · cases direction with
    | independent idx =>
      have spec := (freeTailEval_spec slot l V R W T E back).2.2 sign ⟨j.castSucc, α⟩ hroot
      have h1 := spec.2 ((idx, true) :: word) z
      have h2 := spec.2 ((idx, false) :: word) z
      simp [liftedDefect, h1, h2]
    | path =>
      let c : ℂ := if word = [] then
        (if (⟨j.castSucc, α⟩ : PacketLabel m).2 = 0 then freeSymbolValue slot l else 0) else 0
      have heq : ((freeTailEval slot l V R W T E back).raw sign ⟨j.castSucc, α⟩).jet word = fun _ => c := by
        funext w
        have spec := (freeTailEval_spec slot l V R W T E back).2.2 sign ⟨j.castSucc, α⟩ hroot
        simpa [c] using spec.2 word w
      simp only [liftedDefect]
      rw [heq, fderiv_const_apply]
      simp


/-- At the same backstep, forgetting demands preserves the domains of the free symbol tail's
evaluation. Source: 04-calculus.tex:93–109,101–127,356–363. -/
private theorem freeTailEval_weaken {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W W' : PacketRequest m n k b) (h : W.Refines W') (hB : W.backstep = W'.backstep) (T : PacketTest F n b W')
    (E : PacketEvaluation C T) (back : R.backstep ≤ W.backstep) :
    (freeTailEval slot l V R W (T.weaken h) (E.weaken h) back).domain =
      (freeTailEval slot l V R W' T E (back.trans h.2.2.2.2.2.2.2.2.2.2.1)).domain := by
  classical
  funext sign α
  by_cases hroot : α = ⟨i.castSucc, 0⟩
  · subst α
    rw [(freeTailEval_spec slot l V R W (T.weaken h) (E.weaken h) back).1 sign,
      (freeTailEval_spec slot l V R W' T E (back.trans h.2.2.2.2.2.2.2.2.2.2.1)).1 sign, T.weaken_room_of_backstep h hB]
  · rw [((freeTailEval_spec slot l V R W (T.weaken h) (E.weaken h) back).2.2 sign α hroot).1,
      ((freeTailEval_spec slot l V R W' T E (back.trans h.2.2.2.2.2.2.2.2.2.2.1)).2.2 sign α hroot).1]

/-- The selected free-node evaluation contains each demanded point.
A use on the preceding fringe lies in the next room by overlap.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,356–363. -/
private theorem freeTailEval_covers {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep) (sign : Bool) (β : PacketLabel m) (z : ℂ)
    (demand : T.MainDemandAt (tailRequested i 0 R) sign β z) :
    z ∈ (freeTailEval slot l V R W T E back).domain sign β := by
  classical
  by_cases h : β = ⟨i.castSucc, 0⟩
  · subst β
    rw [(freeTailEval_spec slot l V R W T E back).1 sign]
    rcases demand with ⟨j, α, heq, _, hz⟩ | ⟨v, _, _, hs, heq, ho, hz⟩
    · have e : i = j := Fin.castSucc_injective m (congrArg Sigma.fst heq)
      exact e.symm ▸ T.ownerRegion_subset_domain sign j .band hz
    · rw [← hs]
      unfold PacketDomainUse.Owned at ho
      rw [heq] at ho
      rcases ho with hown | ⟨hnext, hr⟩ | ht
      · have e : v.owner = i := Fin.ext hown
        exact e ▸ T.ownerRegion_subset_domain v.sign v.owner v.region hz
      · rw [hr] at hz
        have hi : v.owner.val + 1 = i.val := hnext
        have hlt : v.owner.val + 1 < m := hi.symm ▸ i.isLt
        have e : (⟨v.owner.val + 1, hlt⟩ : Fin m) = i := Fin.ext hi
        exact e ▸ T.geometry.fringe_overlap v.sign v.owner hlt hz
      · have : i.val = m := ht
        omega
  · rw [((freeTailEval_spec slot l V R W T E back).2.2 sign β h).1]
    exact mem_univ _

/-- Full bounds of the constant free-node tail, selected from the actual packet
bounds. Its source list is empty and its common precision is that of
the same input bounds. All numerical estimates and transitions remain
those of the free-node construction.
Source: 04-calculus.tex:101–127,356–363. -/
def freeTailBoundsOf {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i 0 R)
    (W : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (back : R.backstep ≤ W.backstep) :
    OwningSymbols.TailBoundsOn (tailRequested i 0 R) V.atlas A E B
      (fun a => freeTailEval slot l V R W (A.test a) (E a) back) := by
  classical
  have orig (a : ι) := (A.test a).ownerRegion_onTail_subset
    (freeTailEval slot l V R W (A.test a) (E a) back).room
  refine {
    constant := B.constant
    constant_positive := B.constant_positive
    threshold := B.threshold
    threshold_expressions := B.threshold_expressions
    threshold_base := fun _ he => he
    growth := ?_
    side_growth := ?_
    cap_control := by
      intro a j d haj hjd leading free ε hε
      obtain ⟨U, hU⟩ := A.cap_control a j d haj hjd leading free ε hε
      exact ⟨U, fun q u hu hs => hU q u hu ((sub_le_sub_left back _).trans hs)⟩
    coverage := fun a sign β z _ demand =>
      freeTailEval_covers slot l V R W (A.test a) (E a) back sign β z demand
    safe_columns := by
      intro a _ _ sign j α word _ z hz _
      have hmem := freeTail_room_mem_domain slot l V R W (A.test a) (E a) back sign j α (orig a sign j .band hz.1.1).1
      have hlog := freeTail_logPlusNorm_zero slot l hl V R W (A.test a) (E a) back sign
        ⟨j.castSucc, α⟩ word hmem
      exact freeTail_bound_scale B.constant_positive.le
        (freeTail_scale_nonneg (A.test a) sign j (orig a sign j .band hz.1.1).1) hlog
    sourceCount := 0
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := fun a sign j α _hα word _hw direction => {
      count := 0
      cutoff := Fin.elim0
      source := fun q => Fin.elim0 q
      domain := fun z hz =>
        freeTail_room_mem_domain slot l V R W (A.test a) (E a) back sign j α (orig a sign j .band hz.1.1).1
      exact_sum := fun z hz => by
        rw [freeTail_defect_zero slot l hl V R W (A.test a) (E a) back sign j α word direction (orig a sign j .band hz.1.1).1]
        simp
      root_count := fun _ => rfl }
    source_count := fun _ _ _ _ _ _ _ _ => le_rfl
    source_precision := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q
    source_prefactor := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q
    source_cost := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q
    lossFactor := 0
    lossFactor_nonnegative := le_rfl
    lossOffset := 0
    lossOffset_nonnegative := le_rfl
    losses := ?_
    join_losses := ?_
    transitionThreshold := B.threshold
    transitionThreshold_expressions := B.threshold_expressions
    transitionConstant := B.constant
    transition := fun t ht =>
      Classical.choice (freeTailTransition_exists l hl V (tailRequested i 0 R) A E _ t
        (hR.2 t ht).1 B.threshold B.constant_positive.le) }
  · intro a sign j α word _hw z hz
    have hmem := freeTail_room_mem_domain slot l V R W (A.test a) (E a) back sign j α (orig a sign j .band hz.1.1).1
    have hlog := freeTail_logPlusNorm_zero slot l hl V R W (A.test a) (E a) back sign
      ⟨j.castSucc, α⟩ word hmem
    exact freeTail_bound_entering B.constant_positive.le
      (freeTail_scale_nonneg (A.test a) sign j (orig a sign j .band hz.1.1).1)
      (freeTail_entering_nonneg (A.test a).path j) hlog
  · intro a sign j α word _hw z hz _demand
    have hmem := freeTail_room_mem_domain slot l V R W (A.test a) (E a) back sign j α (orig a sign j .fringe hz.1).1
    have hlog := freeTail_logPlusNorm_zero slot l hl V R W (A.test a) (E a) back sign
      ⟨j.castSucc, α⟩ word hmem
    exact freeTail_bound_scale B.constant_positive.le
      (freeTail_scale_nonneg (A.test a) sign j (orig a sign j .fringe hz.1).1) hlog
  · intro eta c _hEta _hc a _sign _j z _U _hz _hloss _hsc sign' α _hα word _hw hzdom
    have hlog := freeTail_logPlusNorm_zero slot l hl V R W (A.test a) (E a) back sign' α word
      (by
        unfold TailEvalOn.lossDomain at hzdom
        split_ifs at hzdom
        · exact hzdom.2
        · exact hzdom)
    rw [hlog]
    simp
  · intro eta c _hEta _hc a _j z _hjoin sign _l α _hlj _hα word _hw _hroom hzdom
    have hlog := freeTail_logPlusNorm_zero slot l hl V R W (A.test a) (E a) back sign
      ⟨_l.castSucc, α⟩ word hzdom
    rw [hlog]
    simp

/-- A free-node symbol atlas gives the symbol tail. Source: 04-calculus.tex:101–127,356–363. -/
def freeSymbolTailOfAtlas (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l)) :
    SymbolTail C D i slot := by
  classical
  let _D : PacketData C := D
  refine {
    atlas := V.atlas
    root_eq := V.root
    prefix_support := ?_
    formula := ?_
    demand := fun R _ => tailRequested i 0 R
    demand_refines := fun R _ => freeTail_refines_self i R
    demand_guarded := fun R _ hG u hu hnone => hG u hu hnone
    demand_loose := fun R _ => freeTail_loose i R
    demand_raiseSideWeight := fun R _ W => freeTail_raise i R W
    demand_transitions := fun L R _ _ => TransitionOrigins.identity L.transitions R.transitions
    demand_growthExtension := fun _ _ _ _ h => freeTail_growthExtension h
    demand_mono := fun _ _ _ _ h => tailRequested_mono i 0 h
    demand_itemFits := ⟨ItemDomainLists.empty, fun _ _ _ _ h => tailRequested_itemFits C i 0 h⟩
    demand_floor := (tailRequested_open_floor C C.labelDomains_open i 0).elim fun Lst h =>
      ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := fun R _ W hW T E => freeTailEval slot l V R W T E hW.2.2.2.2.2.2.2.2.2.2.1
    evaluate_weaken := fun R _ W W' hW _ h hB T E => freeTailEval_weaken slot l V R W W' h hB T E hW.2.2.2.2.2.2.2.2.2.2.1
    demand_sameShape := fun _ _ _ _ h => tailRequested_sameShape i 0 h
    growth_sameShape := fun _ _ _ _ => rfl
    growth := fun _ _ => 0
    growth_raiseSideWeight := fun _ _ _ => rfl
    growthOfBase := ?_
    sideNeed := fun _ _ => 0
    sideNeed_raiseSideWeight := fun _ _ _ => rfl
    bounds := fun R hR _ W hW _ A E B _ _ _ =>
      ⟨freeTailBoundsOf slot l hl V R hR W A E B hW.2.2.2.2.2.2.2.2.2.2.1⟩
    nonneg := ?_
    zero_reachable := fun sign j _ => by rw [V.children sign j 0]; exact Set.mem_singleton 0
    keeps := fun _ _ => ⟨rfl, rfl⟩ }
  · intro sign ν hν j hj
    have hz : ν = 0 := V.array_support sign ν hν
    rw [hz, freeTail_exponent_zero]
    rfl
  · intro sign α _
    classical
    by_cases hα : α = ⟨i.castSucc, 0⟩
    · subst hα
      exact ⟨owningSymbolFormula C sign i slot,
        (V.root sign).symm ▸ owningDerivative_local_formula C sign i slot⟩
    · refine ⟨PacketFormula.constant (if α.2 = 0 then freeSymbolValue slot l else 0), ?_⟩
      exact freeTail_constant_formula (V.atlas.raw sign α) _
        (V.other_value sign α hα)
  · intro R _hR W _hW ι A E L _hL K _hLR _hK
    have back : R.backstep ≤ W.backstep := _hW.2.2.2.2.2.2.2.2.2.2.1
    have orig (a : ι) := (A.test a).ownerRegion_onTail_subset
      (freeTailEval slot l V R W (A.test a) (E a) back).room
    refine ⟨{ comparisons := [] }, ?_, ?_, ?_⟩
    · intro e he
      cases he
    · intro a sign j α word _hw z hz
      have hmem := freeTail_room_mem_domain slot l V R W (A.test a) (E a) back sign j α (orig a sign j .band hz.1.1).1
      have hlog := freeTail_logPlusNorm_zero slot l hl V R W (A.test a) (E a) back sign
        ⟨j.castSucc, α⟩ word hmem
      rw [hlog]
      simp
    · intro a sign j α word _hw z hz _demand
      have hmem := freeTail_room_mem_domain slot l V R W (A.test a) (E a) back sign j α (orig a sign j .fringe hz.1).1
      have hlog := freeTail_logPlusNorm_zero slot l hl V R W (A.test a) (E a) back sign
        ⟨j.castSucc, α⟩ word hmem
      rw [hlog]
      simp
  · intro sign ν hν
    have hz : ν = 0 := V.array_support sign ν hν
    rw [hz, freeTail_exponent_zero]


end Hilbert16.IndependentDerivatives
