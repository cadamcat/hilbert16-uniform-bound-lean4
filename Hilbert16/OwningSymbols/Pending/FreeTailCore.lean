import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.FreeTail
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
import Hilbert16.Retest.PrefixSupport
/-!
# Tails of free-node symbols

Source: 04-calculus.tex:101–127,356–363.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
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

private theorem freeTail_prefix {i : Fin m} {R : PacketRequest m n k b}
    (hR : PrefixTailRequest i 0 R) : PrefixTailRequest i 0 (tailRequested i 0 R) := by
  classical
  refine ⟨?_, fun t ht => hR.2 t ht⟩
  intro sign α hα
  have hmem : sign = true ∧ α = ⟨i.castSucc, 0⟩ ∨ sign = false ∧ α = ⟨i.castSucc, 0⟩ ∨
      (sign, α) ∈ R.labels := by
    simpa [tailRequested, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using hα
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hmem
  · simp [Fin.val_castSucc]
  · simp [Fin.val_castSucc]
  · exact hR.1 sign α hmem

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
theorem freeTailEval_weaken {C : PacketCore Tag F n b} {i : Fin m}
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

/-- A free-node symbol atlas gives the symbol tail. Source: 04-calculus.tex:101–127,356–363. -/
theorem symbolTail_free_of_atlas (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l)) :
    Nonempty (SymbolTail C D i slot) :=
  ⟨Hilbert16.IndependentDerivatives.freeSymbolTailOfAtlas C D i slot l hl V⟩

end Hilbert16.OwningSymbols
